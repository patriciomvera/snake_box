import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s38532 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 6493992579054663139336) (lf 90117)) (node (lf 1368103) (lf 900803493190074392) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153092) (lf 1026920779055136822) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 69826438324303) (lf 1103463281961631756) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7379382255801213173892) (lf 94567328989228) (lf 8191020978444014092300) (lf 7379382255801213173892)) (node (lf 1433647) (lf 1116976278525526040) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 1026930672914726976) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956054201) (lf 1130496975293464602) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1812111379) (lf 126452897726522) (lf 828753601236353050) (lf 1812111379)) (node (lf 136351858475160) (lf 9150593961442522431532) (lf 136351858475160) (lf 136351858475160)) (node (lf 104576584825608357357961290) (lf 9150620998433449492552) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293455) (lf 1103490771497566246) (lf 3293455) (lf 3293455))) (node (node (lf 14832328845) (lf 1035944471588290644) (lf 909828291207708714) (lf 14832328845)) (node (lf 125907840311429) (lf 1026943867054456884) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 8486529217773582450784) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 1103500669518282826) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597573) (lf 3506559) (lf 7010528434717234380808) (lf 1597573)) (node (lf 401447) (lf 981868287690752024) (lf 401447) (lf 401447)) (node (lf 7449731143) (lf 918844280247222330) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 1130512367516958732) (lf 974947) (lf 974947))) (node (node (lf 81000834017446539126980612) (lf 123154631229492) (lf 7453232280287582666764) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 94562295431212) (lf 12819226795) (lf 12819226795)) (node (lf 16577716423) (lf 1035944469373550656) (lf 16577716423) (lf 16577716423)) (node (lf 2105595) (lf 138000118136864) (lf 2105595) (lf 2105595))) (node (node (lf 117108257235091) (lf 112159514787904) (lf 855775192826560544) (lf 117108257235091)) (node (lf 69823350956087) (lf 100062672109620) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241869901) (lf 8412724216084984234060) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 1103500667370799146) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 119856096428122) (lf 8191246189211708604484) (lf 6375596059)) (node (lf 13893181639) (lf 900819985864540214) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 1117019159479009382) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 7305541231908302716936) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630585349) (lf 918817895927611416) (lf 1071957875511640072) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 8265042148516679974936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679561) (lf 112158642372666) (lf 1679561) (lf 1679561)) (node (lf 2023635) (lf 1103478675661520916) (lf 2023635) (lf 2023635))) (node (node (lf 647199) (lf 100059450884107) (lf 747678904554356756) (lf 647199)) (node (lf 1466419) (lf 1116987273641459756) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 1117019159478976576) (lf 66526963769369) (lf 66526963769369)) (node (lf 14093884496544365527102) (lf 134706147213344) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 48929945346069) (lf 8456241163) (lf 828759099465662500) (lf 48929945346069)) (node (lf 5033730115) (lf 126450682822708) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701903) (lf 8412697198885266473044) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326251) (lf 138001461477438) (lf 3326251) (lf 3326251))) (node (node (lf 1335331) (lf 1035953267681312868) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 1035927976698970166) (lf 13490512069) (lf 13490512069)) (node (lf 1108016365720617126) (lf 137997836271624) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539291) (lf 747672307484508168) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221798021) (lf 94567328546860) (lf 8191264170624869285896) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 954846692342661144) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728707) (lf 123152416636986) (lf 1728707) (lf 1728707)) (node (lf 2007253) (lf 138000520839190) (lf 2007253) (lf 2007253))) (node (node (lf 7600842271574581133446) (lf 9060220986) (lf 118753161642006) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 9150503889449974857772) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136903762026697) (lf 954873080621727816) (lf 136903762026697) (lf 136903762026697)) (node (lf 3547567) (lf 1130514568150859812) (lf 3547567) (lf 3547567))) (node (node (lf 972878684850651272) (lf 1117002668079775816) (lf 882806693175001126) (lf 972878684850651272)) (node (lf 55531042086981) (lf 112157300195380) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315872) (lf 1117009263874359380) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522871) (lf 1103500668712976446) (lf 3522871) (lf 3522871))) (node (node (lf 8338730055520019054755) (lf 136348770959466) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 8265096208204882935862) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076801067) (lf 134702523547656) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391851) (lf 7453178234893030866952) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548871) (lf 3219847) (lf 8781388844198808289288) (lf 548871)) (node (lf 88859811120685952352403462) (lf 1008889885857579032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832738507) (lf 100064014712886) (lf 14832738507) (lf 14832738507)) (node (lf 16040911055) (lf 1130488178260787212) (lf 16040911055) (lf 16040911055))) (node (node (lf 1138699) (lf 100064618266676) (lf 6125012663782550487052) (lf 1138699)) (node (lf 7449485359) (lf 94561892728876) (lf 7449485359) (lf 7449485359)) (node (lf 121510330671253) (lf 109959619084352) (lf 121510330671253) (lf 121510330671253)) (node (lf 1121531563521802424) (lf 1130507970409906202) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013707411) (lf 9060565050) (lf 8191102050933888303130) (lf 12013707411)) (node (lf 34638576115739) (lf 9150611975841031946284) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245066955) (lf 1117002667207360584) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 1103500667102363686) (lf 3227925) (lf 3227925))) (node (node (lf 120956615032972) (lf 1117009263874179083) (lf 882809992917844030) (lf 120956615032972)) (node (lf 8412634141899923931268) (lf 123153758814260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778806309) (lf 1035951066711900256) (lf 6778806309) (lf 6778806309)) (node (lf 3162439) (lf 1103512765085892696) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 774702707851493400) (lf 8191120055436793167880) (lf 1597575)) (node (lf 303113) (lf 83569997725720) (lf 303113) (lf 303113)) (node (lf 1827023) (lf 1026930672914726970) (lf 1827023) (lf 1827023)) (node (lf 1007667) (lf 1130525561656688652) (lf 1007667) (lf 1007667))) (node (node (lf 11610988677) (lf 126452897726516) (lf 8191120057635816423436) (lf 11610988677)) (node (lf 16040583343) (lf 1008900880973905964) (lf 16040583343) (lf 16040583343)) (node (lf 135254427451590) (lf 1008926169741606976) (lf 135254427451590) (lf 135254427451590)) (node (lf 2105565) (lf 134702925594656) (lf 2105565) (lf 2105565))) (node (node (lf 117108257235077) (lf 119856096297024) (lf 118759604551712) (lf 117108257235077)) (node (lf 105015575691422) (lf 116553870164020) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101305051) (lf 1008918475173527628) (lf 15101305051) (lf 15101305051)) (node (lf 3211553) (lf 134702523875376) (lf 3211553) (lf 3211553))) (node (node (lf 12819095707) (lf 119856096591962) (lf 12819095707) (lf 12819095707)) (node (lf 8486430125394151096454) (lf 1008906378532044854) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 137997837049864) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 5682263782215928414216) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 1008889888475185176) (lf 8191210127429340741640) (lf 2483200005)) (node (lf 95668988559498) (lf 9150485864056349065240) (lf 95668988559498) (lf 95668988559498)) (node (lf 1843401) (lf 1035944469373550650) (lf 1843401) (lf 1843401)) (node (lf 2056371) (lf 1130507970007253012) (lf 2056371) (lf 2056371))) (node (node (lf 1302673) (lf 900819990092513334) (lf 7010510426915794632724) (lf 1302673)) (node (lf 3959873587) (lf 8043681230626878980140) (lf 3959873587) (lf 3959873587)) (node (lf 14564368585) (lf 136347898544192) (lf 14564368585) (lf 14564368585)) (node (lf 3187075) (lf 1103475378200330276) (lf 3187075) (lf 3187075))) (node (node (lf 18143619751945) (lf 981894678989979720) (lf 855785095276511268) (lf 18143619751945)) (node (lf 14161584323) (lf 954873077803057204) (lf 14161584323) (lf 14161584323)) (node (lf 105785658228184424664121374) (lf 981901275455766612) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457325) (lf 134703731900490) (lf 3457325) (lf 3457325))) (node (node (lf 3422871587) (lf 125352782102539) (lf 3422871587) (lf 3422871587)) (node (lf 119310502125705) (lf 7822320307239519846454) (lf 119310502125705) (lf 119310502125705)) (node (lf 843877) (lf 134699301470216) (lf 843877) (lf 843877)) (node (lf 3375457) (lf 882780298318888968) (lf 3375457) (lf 3375457)))) (node (node (node (lf 319495) (lf 94562295316491) (lf 5682263784414951669772) (lf 319495)) (node (lf 97318390292645) (lf 981868288764755992) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 125351439925306) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 134703328296982) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473613) (lf 109955995090955) (lf 999890383049900054) (lf 3288473613)) (node (lf 105015777091751) (lf 8412670155297269645356) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622395033) (lf 9150566955237920948296) (lf 123709622395033) (lf 123709622395033)) (node (lf 3227913) (lf 1130534359360454692) (lf 3227913) (lf 3227913))) (node (node (lf 50031738707987) (lf 981896878281670732) (lf 999900283486847014) (lf 50031738707987)) (node (lf 117111478853827) (lf 1008922871206674484) (lf 117111478853827) (lf 117111478853827)) (node (lf 17248821471) (lf 9150593986731289870426) (lf 17248821471) (lf 17248821471)) (node (lf 3473723) (lf 1103490773510832196) (lf 3473723) (lf 3473723))) (node (node (lf 3557138469) (lf 136348502573176) (lf 3557138469) (lf 3557138469)) (node (lf 99740291233317385788735498) (lf 9150539923744552026166) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261609002) (lf 1103489669972656136) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3244399) (lf 765686706262507528) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 286739) (lf 3441021) (lf 7010510420318724866056) (lf 286739)) (node (lf 1035923583015338118) (lf 1116976278525083672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758931085) (lf 116553870213178) (lf 13758931085) (lf 13758931085)) (node (lf 17248936113) (lf 1130493675819008012) (lf 17248936113) (lf 17248936113))) (node (node (lf 614411) (lf 4295393291) (lf 8191048000041778364428) (lf 614411)) (node (lf 4228243495) (lf 954857684640104492) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 1026932871938015296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007723) (lf 1130522264061280282) (lf 1007723) (lf 1007723))) (node (node (lf 945853788618653843) (lf 136347495383051) (lf 999900282681540634) (lf 945853788618653843)) (node (lf 11585104751532957843482) (lf 1035922480751755308) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956933029675210) (lf 8486457149184428113996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227927) (lf 1130534359494672422) (lf 3227927) (lf 3227927))) (node (node (lf 120958896734348) (lf 1008926169741606919) (lf 1071961177267748926) (lf 120958896734348)) (node (lf 1630279) (lf 125352782102580) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 123153758896224) (lf 7315693605) (lf 7315693605)) (node (lf 3293511) (lf 630578716099051528) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 83572212269080) (lf 7305703361494888349704) (lf 1335443)) (node (lf 25841543503907) (lf 981868287690801176) (lf 25841543503907) (lf 25841543503907)) (node (lf 16040714443) (lf 109959619084346) (lf 16040714443) (lf 16040714443)) (node (lf 111830139851395718072385586) (lf 1130488178797658132) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 139275) (lf 136348502523956) (lf 7453340366678639755276) (lf 139275)) (node (lf 4362477615) (lf 1116987273641410604) (lf 4362477615) (lf 4362477615)) (node (lf 53332287332425) (lf 1026943867054456896) (lf 53332287332425) (lf 53332287332425)) (node (lf 1810621) (lf 134703462531104) (lf 1810621) (lf 1810621))) (node (node (lf 10256524826167014998022) (lf 125353654517824) (lf 999906875724562464) (lf 10256524826167014998022)) (node (lf 105015575691422) (lf 136347495383092) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101305045) (lf 1026932873683042380) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 1103490772168654896) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293663) (lf 1035951068658057312) (lf 53330676293663) (lf 53330676293663)) (node (lf 40136939708425) (lf 1116992771199549494) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941383) (lf 138000521404464) (lf 135805726941383) (lf 135805726941383)) (node (lf 3178841) (lf 7231790284410349322248) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10000343173) (lf 1026904287253135384) (lf 7969876220142187741192) (lf 10000343173)) (node (lf 59926672416811) (lf 8412634115505134338072) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728595) (lf 1008926169741606970) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 1130525562193559572) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433739) (lf 1026920777309929483) (lf 891813891221798932) (lf 1433739)) (node (lf 1387172460461703204) (lf 900814490588217388) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711950553) (lf 9150503904843137646664) (lf 16711950553) (lf 16711950553)) (node (lf 3252619) (lf 134702523777060) (lf 3252619) (lf 3252619))) (node (node (lf 10330573015638421438472) (lf 1026930675263766600) (lf 8781623046772594769956) (lf 10330573015638421438472)) (node (lf 15235342531) (lf 1035937872303685684) (lf 15235342531) (lf 15235342531)) (node (lf 14967070927) (lf 1008922873220038740) (lf 14967070927) (lf 14967070927)) (node (lf 3391797) (lf 134705074077790) (lf 3391797) (lf 3391797))) (node (node (lf 11476967587) (lf 1117019160485757030) (lf 11476967587) (lf 11476967587)) (node (lf 14564270217) (lf 8486403093894271664182) (lf 14564270217) (lf 14564270217)) (node (lf 8121000009) (lf 1130493675550572552) (lf 8121000009) (lf 8121000009)) (node (lf 3514795) (lf 999873890375352328) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 954857684640038923) (lf 6272559594774731063308) (lf 1630343)) (node (lf 103915728511141) (lf 8486511163792654336024) (lf 103915728511141) (lf 103915728511141)) (node (lf 51133264076821) (lf 1117019159478976570) (lf 51133264076821) (lf 51133264076821)) (node (lf 2040055) (lf 134704670638102) (lf 2040055) (lf 2040055))) (node (node (lf 9731940489) (lf 116553870163979) (lf 122058139484182) (lf 9731940489)) (node (lf 1107989974287311026) (lf 8265123224305089069100) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1794139) (lf 1008916274808094792) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 1130500274633703462) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897410068490) (lf 1117004865827602443) (lf 8191210143922015158310) (lf 85232590957989897410068490)) (node (lf 125908377182403) (lf 1117009263874179124) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 9150612001129799385178) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 1130522266879852612) (lf 3309887) (lf 3309887))) (node (node (lf 125905692565667) (lf 7379472332187444281368) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982156300426) (lf 981884781439172662) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315742797) (lf 1103492968507588616) (lf 7315742797) (lf 7315742797)) (node (lf 3482023) (lf 882780298318970888) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 7969741112153366380552) (lf 1106053)) (node (lf 3288653861) (lf 9150404799263056248856) (lf 3288653861) (lf 3288653861)) (node (lf 5302214727) (lf 126450682822714) (lf 5302214727) (lf 5302214727)) (node (lf 974965) (lf 1130500272888872972) (lf 974965) (lf 974965))) (node (node (lf 1663115) (lf 109960491499572) (lf 7010501415318493364236) (lf 1663115)) (node (lf 11879702695) (lf 1116987273641361452) (lf 11879702695) (lf 11879702695)) (node (lf 14967054535) (lf 112158642372672) (lf 14967054535) (lf 14967054535)) (node (lf 1007725) (lf 137999715434528) (lf 1007725) (lf 1007725))) (node (node (lf 46732801122309) (lf 9329164346) (lf 792723697592205344) (lf 46732801122309)) (node (lf 35738356244535) (lf 900819985864507444) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956382669815962) (lf 8265123241897275113548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408153) (lf 1130507971483648042) (lf 3408153) (lf 3408153))) (node (node (lf 4228128799) (lf 1035947770123173978) (lf 1071965575314260038) (lf 4228128799)) (node (lf 12027736542807803314182) (lf 136347495776308) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 134155788370116) (lf 1035953267077333092) (lf 134155788370116) (lf 134155788370116)) (node (lf 3244363) (lf 6272523563778688778248) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1089541) (lf 83572212318232) (lf 891813890416492552) (lf 1089541)) (node (lf 58827831894059) (lf 83571339952152) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101190349) (lf 1026932871938015290) (lf 15101190349) (lf 15101190349)) (node (lf 2007251) (lf 1130493676355878932) (lf 2007251) (lf 2007251))) (node (node (lf 647185) (lf 8456142859) (lf 101165002047508) (lf 647185)) (node (lf 11215908654132681342992) (lf 981879282807078956) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972287513) (lf 1035953265466703936) (lf 48933972287513) (lf 48933972287513)) (node (lf 69826438225983) (lf 134704670638112) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256632915856606773254) (lf 136348502523968) (lf 7305658340891777351716) (lf 10256632915856606773254)) (node (lf 175926223028256) (lf 116553870213172) (lf 175926223028256) (lf 175926223028256)) (node (lf 1810645) (lf 1117004865827848268) (lf 1810645) (lf 1810645)) (node (lf 3162411) (lf 1130522265537675312) (lf 3162411) (lf 3162411))) (node (node (lf 10625612834976808763408) (lf 1117015860944044043) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5973286981) (lf 954863182198341686) (lf 5973286981) (lf 5973286981)) (node (lf 1108016365720846534) (lf 1130480481410842632) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359067) (lf 8191020976244990836744) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074117765) (lf 1116976279532273688) (lf 7969885227341442498568) (lf 11074117765)) (node (lf 26941055082509) (lf 8265096191712208519192) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 1117012562409111610) (lf 14698586323) (lf 14698586323)) (node (lf 958549) (lf 134701180551190) (lf 958549) (lf 958549))) (node (node (lf 1695879) (lf 1116992772475125814) (lf 855768595756695574) (lf 1695879)) (node (lf 1499191) (lf 8265060173910305767468) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 8412670170690432434248) (lf 16711884953) (lf 16711884953)) (node (lf 3318163) (lf 1130511269615927332) (lf 3318163) (lf 3318163))) (node (node (lf 119309428007049) (lf 1035937874786959432) (lf 8191120071929467584550) (lf 119309428007049)) (node (lf 46734412128323) (lf 954875276826345524) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332690051105) (lf 1026937271729553492) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522869) (lf 1130511271360757822) (lf 3522869) (lf 3522869))) (node (node (lf 12013854883) (lf 126452293746699) (lf 12013854883) (lf 12013854883)) (node (lf 58829174317131) (lf 8043699250522946633782) (lf 58829174317131) (lf 58829174317131)) (node (lf 61030211084363) (lf 1103475376321282056) (lf 61030211084363) (lf 61030211084363)) (node (lf 3457381) (lf 6493947543058389352456) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79791760533807327459983364) (lf 1008900883859898412) (lf 7231790286609372577804) (lf 79791760533807327459983364)) (node (lf 792728653582860428) (lf 1026904285038542872) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974708232082422267924) (lf 136347898544186) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023607) (lf 137999044313114) (lf 2023607) (lf 2023607))) (node (node (lf 1187977) (lf 119856096297018) (lf 999906875724562454) (lf 1187977)) (node (lf 136901614297241) (lf 9150566939844758159404) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232909905995) (lf 1026930673317609544) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162383) (lf 138001058676774) (lf 3162383) (lf 3162383))) (node (node (lf 981871590588432522) (lf 981901273039798283) (lf 8781559997477323096102) (lf 981871590588432522)) (node (lf 117111478853765) (lf 1035947767908483124) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913024067) (lf 1035947769519194202) (lf 6913024067) (lf 6913024067)) (node (lf 3440961) (lf 1103500669249847366) (lf 3440961) (lf 3440961))) (node (node (lf 1026915284114751620) (lf 774702707247513624) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551710789) (lf 8486511180285328752694) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315497005) (lf 1103503963624030216) (lf 7315497005) (lf 7315497005)) (node (lf 3252619) (lf 999873890375434248) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 828752500516749320) (lf 155653)) (node (lf 3691372583) (lf 918817891967991832) (lf 3691372583) (lf 3691372583)) (node (lf 100344827939107644646129676) (lf 1035927976967716918) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503516619794991923246) (lf 1130484879725854732) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 900799099506311300) (lf 1116987273641295883) (lf 8781316788803793485836) (lf 900799099506311300)) (node (lf 3288719403) (lf 83571340296216) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237829) (lf 1035937872303685696) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153058410315284696) (lf 1130500273828397082) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1812127763) (lf 126450682773515) (lf 7010510430214329516058) (lf 1812127763)) (node (lf 136351858475160) (lf 1008900882987483180) (lf 136351858475160) (lf 136351858475160)) (node (lf 104576584825608357357961242) (lf 1035937873914544200) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326223) (lf 1130512369261789222) (lf 3326223) (lf 3326223))) (node (node (lf 12684796045) (lf 1035944469373550603) (lf 7453340383171314171946) (lf 12684796045)) (node (lf 125908377182341) (lf 1035951066443415604) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 1026943867457142880) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 1130522267282505802) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138823) (lf 3539327) (lf 7305676339897124077576) (lf 1138823)) (node (lf 319497) (lf 1008889885857628184) (lf 319497) (lf 319497)) (node (lf 7449862223) (lf 954873077803057210) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 909804098395127820) (lf 974931) (lf 974931))) (node (node (lf 9887797121270329483274) (lf 125353386082356) (lf 828755799320117260) (lf 9887797121270329483274)) (node (lf 16040452267) (lf 900814488306401324) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568621060294) (lf 116555346772032) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2056413) (lf 138000520839200) (lf 2056413) (lf 2056413))) (node (node (lf 14295408787) (lf 116557292929088) (lf 891803990382395424) (lf 14295408787)) (node (lf 69823216705591) (lf 1116992771199516724) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321749) (lf 8486511192379956658252) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 1130522265135022122) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 1117012563684425818) (lf 8781560015069509140550) (lf 4228112407)) (node (lf 15503794375) (lf 918834384642457654) (lf 15503794375) (lf 15503794375)) (node (lf 7449927751) (lf 126452293779558) (lf 7449927751) (lf 7449927751)) (node (lf 3490125) (lf 7453115184498247565320) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409392645) (lf 954846692946640920) (lf 7305766411889671651336) (lf 1409392645)) (node (lf 783720904639398026) (lf 8412616101106624823320) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1843405) (lf 981901273039798330) (lf 1843405) (lf 1843405)) (node (lf 2023603) (lf 1130500273425743892) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 100064886734902) (lf 101165002129428) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 94566456229932) (lf 3691421747) (lf 3691421747)) (node (lf 66526426767385) (lf 126452293746752) (lf 66526426767385) (lf 66526426767385)) (node (lf 2105593) (lf 138004682096672) (lf 2105593) (lf 2105593))) (node (node (lf 18143619768329) (lf 918844284475113544) (lf 7010555471708161441828) (lf 18143619768329)) (node (lf 5033746499) (lf 7114063924) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701855) (lf 8486484175180238897236) (lf 69825498701855) (lf 69825498701855)) (node (lf 3375405) (lf 134703329247300) (lf 3375405) (lf 3375405))) (node (node (lf 2617548835) (lf 1035953265466703883) (lf 2617548835) (lf 2617548835)) (node (lf 110514274869385) (lf 100062672191542) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870067985174806694) (lf 1103466580228128776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 765686706262425608) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1105927) (lf 819749693805658123) (lf 8191327221019652587528) (lf 1105927)) (node (lf 11068532859376786292772) (lf 8265123213309972791320) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728659) (lf 1117015860944044090) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 16443179030) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 4295442443) (lf 792723697592205334) (lf 1187857)) (node (lf 11437512784544503578646) (lf 918828890439909420) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311307448473) (lf 8412697192288196706376) (lf 119311307448473) (lf 119311307448473)) (node (lf 3383707) (lf 1103500666968145956) (lf 3383707) (lf 3383707))) (node (node (lf 118759605084296) (lf 109960223506504) (lf 891813892429758502) (lf 118759605084296)) (node (lf 97926090784102505085681668) (lf 1117004865827602484) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401323098144) (lf 116556689129556) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3359035) (lf 1130522266477199422) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 9060728938) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 8412670160794827784246) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 138001058430984) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 8191047997842755108872) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 155659) (lf 3375485) (lf 6272640657369000624136) (lf 155659)) (node (lf 127005875298467) (lf 1026904284635496472) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980237) (lf 1116992771602710582) (lf 13758980237) (lf 13758980237)) (node (lf 16040911023) (lf 134699569905676) (lf 16040911023) (lf 16040911023))) (node (node (lf 106507) (lf 100059182432267) (lf 6272586616372495335436) (lf 106507)) (node (lf 3154468903) (lf 94562295382060) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406084) (lf 954875276826345536) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153058410180837560) (lf 1130511268944838682) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14161191059) (lf 7114014731) (lf 855785094605422618) (lf 14161191059)) (node (lf 34638576050203) (lf 1026915281496997932) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 8043735291414593568844) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326229) (lf 1130522264866586662) (lf 3326229) (lf 3326229))) (node (node (lf 120958896783508) (lf 1117009265149542484) (lf 891817192172601406) (lf 120958896783508)) (node (lf 8412670170696942895236) (lf 1035953265466703924) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930162520133) (lf 9150621011627589025888) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211591) (lf 1130534362850115672) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 774702701744422923) (lf 828759097586614280) (lf 1204363)) (node (lf 401417) (lf 1116976278525132824) (lf 401417) (lf 401417)) (node (lf 1958095) (lf 1035937872303685690) (lf 1958095) (lf 1958095)) (node (lf 811091) (lf 1130534357749841932) (lf 811091) (lf 811091))) (node (node (lf 13758472325) (lf 126450682724363) (lf 855785093665898508) (lf 13758472325)) (node (lf 8781505959783715651750) (lf 1026915279751823404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135254830153926) (lf 1026940568519524416) (lf 135254830153926) (lf 135254830153926)) (node (lf 2105533) (lf 138001460477984) (lf 2105533) (lf 2105533))) (node (node (lf 14295408773) (lf 123151745286155) (lf 122058139484192) (lf 14295408773)) (node (lf 12819284142) (lf 123151745237044) (lf 12819284142) (lf 12819284142)) (node (lf 14832853205) (lf 8486529206778466173004) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 138001058758704) (lf 3244321) (lf 3244321))) (node (node (lf 14966579355) (lf 1026943869403299936) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 1026920777309962294) (lf 1646665) (lf 1646665)) (node (lf 131407143526599) (lf 16442679328) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473749) (lf 666607513789169672) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630683653) (lf 1008889888743620632) (lf 8781505937789120135176) (lf 4630683653)) (node (lf 1417261) (lf 900803496814116888) (lf 1417261) (lf 1417261)) (node (lf 1646737) (lf 116555346772026) (lf 1646737) (lf 1646737)) (node (lf 1859795) (lf 1103489670777962516) (lf 1859795) (lf 1859795))) (node (node (lf 1433745) (lf 918834388602028086) (lf 7305658332095684329492) (lf 1433745)) (node (lf 12282388643) (lf 8265042159511796252716) (lf 12282388643) (lf 12282388643)) (node (lf 16711885013) (lf 8043699260418551283784) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 1130496975964553252) (lf 3195139) (lf 3195139))) (node (node (lf 48930482233365) (lf 981894679258415176) (lf 1071957877390688292) (lf 48930482233365)) (node (lf 15235326147) (lf 981894675969933364) (lf 15235326147) (lf 15235326147)) (node (lf 12913288357382577569822) (lf 8486511196778003169364) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522861) (lf 138002266783818) (lf 3522861) (lf 3522861))) (node (node (lf 3422904355) (lf 125353654730852) (lf 3422904355) (lf 3422904355)) (node (lf 14564270277) (lf 8043681236124437119030) (lf 14564270277) (lf 14564270277)) (node (lf 8121016393) (lf 74775045341192) (lf 8121016393) (lf 8121016393)) (node (lf 3408225) (lf 891787497707847688) (lf 3408225) (lf 3408225)))) (node (node (node (lf 581639) (lf 94567328645164) (lf 666609712812425228) (lf 581639)) (node (lf 97318390292621) (lf 9150566928849641881624) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132995625029) (lf 1117018059967332410) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523800679) (lf 138001863180310) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731785) (lf 109960491499578) (lf 104465953177622) (lf 2214731785)) (node (lf 135802102669479) (lf 954857686116761644) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930329) (lf 981894678385999944) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260681) (lf 1103475378334548006) (lf 3260681) (lf 3260681))) (node (node (lf 10404224882845061103626) (lf 1008918476045942860) (lf 1071957877524906022) (lf 10404224882845061103626)) (node (lf 125907571876035) (lf 1026937269984591924) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101305049) (lf 1008926171754922074) (lf 15101305049) (lf 15101305049)) (node (lf 3506491) (lf 1130512371275055172) (lf 3506491) (lf 3506491))) (node (node (lf 6778363941) (lf 136348771008632) (lf 6778363941) (lf 6778363941)) (node (lf 120410416455883) (lf 8265123229802647207990) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288176133265261412394) (lf 1130511267736879112) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3285391) (lf 792708304429383688) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548883) (lf 3473789) (lf 7231871349203642138632) (lf 548883)) (node (lf 1035927981061849222) (lf 83571339853848) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832738445) (lf 119852807749690) (lf 14832738445) (lf 14832738445)) (node (lf 1958065) (lf 1103473177566429196) (lf 1958065) (lf 1958065))) (node (node (lf 1155211) (lf 9328656436) (lf 8781343810401557757964) (lf 1155211)) (node (lf 7449468967) (lf 981879282806980652) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834291348) (lf 1035940071326974016) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007707) (lf 1130525562596212762) (lf 1007707) (lf 1007707))) (node (node (lf 1220629) (lf 136348770959418) (lf 7453340374375221149722) (lf 1220629)) (node (lf 11585104749883086422042) (lf 1116987273641803820) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224371956933029675162) (lf 954875278302806092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277079) (lf 1130500274902138922) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 1008926169741606923) (lf 999906881764573252) (lf 1302559)) (node (lf 56630151028807) (lf 126450951569460) (lf 56630151028807) (lf 56630151028807)) (node (lf 6778560549) (lf 1117015861346893920) (lf 6778560549) (lf 6778560549)) (node (lf 3342663) (lf 5682227753418909384712) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 819738704125280280) (lf 7969786148149640167432) (lf 1597587)) (node (lf 32438747504683) (lf 1026904284635594776) (lf 32438747504683) (lf 32438747504683)) (node (lf 14966972615) (lf 954875276826345530) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 134700106776596) (lf 2023669) (lf 2023669))) (node (node (lf 139271) (lf 136347495333899) (lf 8191264172823892541452) (lf 139271)) (node (lf 4362477613) (lf 94566456180780) (lf 4362477613) (lf 4362477613)) (node (lf 66526963769429) (lf 123152416636992) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058959936684220) (lf 138001997414432) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10256632915856673923090) (lf 126452897726528) (lf 972886377069330464) (lf 10256632915856673923090)) (node (lf 105015575691422) (lf 8456192052) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101305037) (lf 1035940071595622476) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 1130512369932877872) (lf 3260711) (lf 3260711))) (node (node (lf 35736342700049) (lf 1035951066443415563) (lf 35736342700049) (lf 35736342700049)) (node (lf 5973286983) (lf 100064014319670) (lf 5973286983) (lf 5973286983)) (node (lf 135805726941351) (lf 138001460928574) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227993) (lf 7305577260705321746440) (lf 3227993) (lf 3227993)))) (node (node (node (lf 11074084997) (lf 1035911486239457304) (lf 8191237149027105013768) (lf 11074084997)) (node (lf 24741897609229) (lf 9150503878454858579992) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 1026940568519524410) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 1130534358286712852) (lf 2007157) (lf 2007157))) (node (node (lf 1695883) (lf 1035927979182309430) (lf 7305766418486741418004) (lf 1695883)) (node (lf 1387172460461703188) (lf 9150485875051465343020) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101272217) (lf 918844283602698312) (lf 15101272217) (lf 15101272217)) (node (lf 3260675) (lf 1103486373316771876) (lf 3260675) (lf 3260675))) (node (node (lf 101715094446217) (lf 1026930672914726923) (lf 828755801064947750) (lf 101715094446217)) (node (lf 14161633475) (lf 109958276907060) (lf 14161633475) (lf 14161633475)) (node (lf 14967070879) (lf 8486529211176512684116) (lf 14967070879) (lf 14967070879)) (node (lf 3424565) (lf 138003608961118) (lf 3424565) (lf 3424565))) (node (node (lf 12013838499) (lf 1117019159478976523) (lf 12013838499) (lf 12013838499)) (node (lf 972888033719779464) (lf 900819988146356278) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 991333) (lf 747672312786239496) (lf 991333) (lf 991333)) (node (lf 3539297) (lf 1071931485487022088) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1122313) (lf 954857688331354156) (lf 6493920523659648335884) (lf 1122313)) (node (lf 97318390243469) (lf 1008889886529028120) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 126452293746746) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 138003205521430) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456909) (lf 116557561364538) (lf 909831583300042774) (lf 11879456909)) (node (lf 1107986675685277862) (lf 8412697176895033917484) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 52233044189259) (lf 9150593976835685220424) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244301) (lf 101166210785318) (lf 3244301) (lf 3244301))) (node (node (lf 10671579283) (lf 1117004867103031372) (lf 7305793449980110340134) (lf 10671579283)) (node (lf 117111747322053) (lf 116556688949300) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040483) (lf 1026940570264436826) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 1130525565414785092) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565637) (lf 8043555118842196099096) (lf 125905692565637) (lf 125905692565637)) (node (lf 981896882577490058) (lf 9150566945342316298294) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315742765) (lf 1130514566271811592) (lf 7315742765) (lf 7315742765)) (node (lf 3359091) (lf 891787497707929608) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 8191102041038283653128) (lf 1138821)) (node (lf 2617548809) (lf 900803493190123544) (lf 2617548809) (lf 2617548809)) (node (lf 6375989323) (lf 7114063930) (lf 6375989323) (lf 6375989323)) (node (lf 958563) (lf 134702523580428) (lf 958563) (lf 958563))) (node (node (lf 1155085) (lf 112159514787892) (lf 6494001588452941152268) (lf 1155085)) (node (lf 12819243183) (lf 94566456131628) (lf 12819243183) (lf 12819243183)) (node (lf 16577716441) (lf 981901273039798336) (lf 16577716441) (lf 16577716441)) (node (lf 958573) (lf 134701314785312) (lf 958573) (lf 958573))) (node (node (lf 10182836929063844724740) (lf 109960223064128) (lf 972867685371379744) (lf 10182836929063844724740)) (node (lf 35738356244527) (lf 954863182198259764) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810525) (lf 8412697194487219961932) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 1130511270018580522) (lf 3424537) (lf 3424537))) (node (node (lf 6375612447) (lf 1035947767908483083) (lf 999910180299456586) (lf 6375612447)) (node (lf 12027736546106405347334) (lf 8456585268) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 134155788370084) (lf 1117018059967381604) (lf 134155788370084) (lf 134155788370084)) (node (lf 3260747) (lf 6493884492663606050824) (lf 3260747) (lf 3260747)))) (node (node (node (lf 872488965) (lf 83571943931928) (lf 909828288926007304) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 7527172385566955733016) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695949) (lf 1035940071326974010) (lf 1695949) (lf 1695949)) (node (lf 2007219) (lf 1103473178103300116) (lf 2007219) (lf 2007219))) (node (node (lf 253963) (lf 9329164340) (lf 891794094777614356) (lf 253963)) (node (lf 11879702701) (lf 1008900880973955116) (lf 11879702701) (lf 11879702701)) (node (lf 66526426865689) (lf 125351439925312) (lf 66526426865689) (lf 66526426865689)) (node (lf 14093884496544902529118) (lf 138003205521440) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1253401) (lf 136347495432203) (lf 8781397866791225835556) (lf 1253401)) (node (lf 175926222913568) (lf 119852807749684) (lf 175926222913568) (lf 175926222913568)) (node (lf 1810637) (lf 112158642618444) (lf 1810637) (lf 1810637)) (node (lf 3195179) (lf 1130525564072607792) (lf 3195179) (lf 3195179))) (node (node (lf 10625756950164884619280) (lf 1117015862219309152) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 48933166948361) (lf 981884780365217846) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720846502) (lf 1103463281693196296) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391835) (lf 693629111150755848) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221601413) (lf 1116976279800709144) (lf 8191246156226359771144) (lf 13221601413)) (node (lf 59926672416805) (lf 8412670144302153367576) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916739) (lf 119855223881786) (lf 14295916739) (lf 14295916739)) (node (lf 958517) (lf 137999715434518) (lf 958517) (lf 958517))) (node (node (lf 1433759) (lf 100064618856502) (lf 999883785980035094) (lf 1433759)) (node (lf 34638307680279) (lf 8412634126500250615852) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709622493385) (lf 8486457146985404858440) (lf 123709622493385) (lf 123709622493385)) (node (lf 3350935) (lf 1103490771363348516) (lf 3350935) (lf 3350935))) (node (node (lf 101165338624136) (lf 109960223342664) (lf 828759099599880230) (lf 101165338624136)) (node (lf 46734412161093) (lf 981896874993221684) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018337) (lf 1035944469642133588) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359031) (lf 1130512370872401982) (lf 3359031) (lf 3359031))) (node (node (lf 15235080355) (lf 126453166358630) (lf 15235080355) (lf 15235080355)) (node (lf 50032947060803) (lf 8486421108292781178934) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030211084331) (lf 1130496974085505032) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506533) (lf 828747002958528520) (lf 3506533) (lf 3506533)))) (node (node (node (lf 84122371432581) (lf 1026915282369413164) (lf 7305577262904345001996) (lf 84122371432581)) (node (lf 846773498580123788) (lf 9150611964845915668504) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 102762974726246480931749908) (lf 954873077803057216) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2039929) (lf 1103472078994309146) (lf 2039929) (lf 2039929))) (node (node (lf 1450129) (lf 123154631229498) (lf 909811792090497050) (lf 1450129)) (node (lf 12416630936) (lf 981879285223211052) (lf 12416630936) (lf 12416630936)) (node (lf 52232909905947) (lf 9150611991234194735176) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 1130507971215212582) (lf 3211535) (lf 3211535))) (node (node (lf 10403094669) (lf 981901276328181844) (lf 828759099868315690) (lf 10403094669)) (node (lf 125907571875973) (lf 119853881704500) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504023779) (lf 1117012562409242714) (lf 15504023779) (lf 15504023779)) (node (lf 3506497) (lf 1130525565549002822) (lf 3506497) (lf 3506497))) (node (node (lf 125355399856260) (lf 819738698689445912) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 1008906379203444790) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1130525561388253192) (lf 1957999) (lf 1957999)) (node (lf 3375481) (lf 1071931485487104008) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 7010501413119470108680) (lf 548869)) (node (lf 6912663591) (lf 954846689523826712) (lf 6912663591) (lf 6912663591)) (node (lf 12249124504285601103884) (lf 1035927978309894198) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13503584176538449985582) (lf 134699569823756) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 900803497552822404) (lf 1116987274916986924) (lf 909804095509020684) (lf 900803497552822404)) (node (lf 3288719399) (lf 1116976278928293912) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237781) (lf 109958276907072) (lf 121510599237781) (lf 121510599237781)) (node (lf 1153058410315284664) (lf 134702523695130) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570224147) (lf 126453166161978) (lf 7305658335394219212826) (lf 5570224147)) (node (lf 16644513944) (lf 8486529189186280128556) (lf 16644513944) (lf 16644513944)) (node (lf 104576584825608357357895706) (lf 1117002666804592712) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178773) (lf 1103492970520854566) (lf 3178773) (lf 3178773))) (node (node (lf 14832279693) (lf 116557561544788) (lf 909828291610361904) (lf 14832279693)) (node (lf 8412670172896167502018) (lf 123152416636980) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1035953273856082082) (lf 9150612004428334268512) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227973) (lf 1130525565817438282) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204359) (lf 83571943604235) (lf 7453250292487068925960) (lf 1204359)) (node (lf 3288637449) (lf 1026904284635545624) (lf 3288637449) (lf 3288637449)) (node (lf 1695947) (lf 981894675969933370) (lf 1695947) (lf 1695947)) (node (lf 974899) (lf 1130514566540247052) (lf 974899) (lf 974899))) (node (node (lf 9887797121270128132100) (lf 125351036878859) (lf 7010528436916257636364) (lf 9887797121270128132100)) (node (lf 12819226791) (lf 918828887084318764) (lf 12819226791) (lf 12819226791)) (node (lf 122060287918278) (lf 1117009263874179136) (lf 122060287918278) (lf 122060287918278)) (node (lf 2056381) (lf 16443179040) (lf 2056381) (lf 2056381))) (node (node (lf 10268876933) (lf 116557561364544) (lf 104465953177632) (lf 10268876933)) (node (lf 96111964126363120197550110) (lf 100064014286900) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321741) (lf 1008918473831350348) (lf 6510321741) (lf 6510321741)) (node (lf 3293467) (lf 1130525563669954602) (lf 3293467) (lf 3293467))) (node (node (lf 6375596055) (lf 119855828156506) (lf 8191327255104513048646) (lf 6375596055)) (node (lf 15503777987) (lf 954863182198292534) (lf 15503777987) (lf 15503777987)) (node (lf 7449927719) (lf 1117019159881777254) (lf 7449927719) (lf 7449927719)) (node (lf 3375445) (lf 7969624018563054534664) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483134469) (lf 981868287690473479) (lf 7453340364479616499720) (lf 2483134469)) (node (lf 95669055742090) (lf 8486403077401597247512) (lf 95669055742090) (lf 95669055742090)) (node (lf 15101173905) (lf 1008922871206674490) (lf 15101173905) (lf 15101173905)) (node (lf 2056419) (lf 134702523645972) (lf 2056419) (lf 2056419))) (node (node (lf 1187979) (lf 100064618348598) (lf 972858889278324756) (lf 1187979)) (node (lf 3959857203) (lf 7527172396562072010796) (lf 3959857203) (lf 3959857203)) (node (lf 12691792317210304249880) (lf 136347495776320) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249018081) (lf 1103473179177041956) (lf 17249018081) (lf 17249018081))) (node (node (lf 48930482233367) (lf 954873077803057159) (lf 7305703376888051138596) (lf 48930482233367)) (node (lf 13356277955) (lf 136347495432244) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451407) (lf 981901274113589332) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391789) (lf 134703463465030) (lf 3391789) (lf 3391789))) (node (node (lf 2885984291) (lf 1117018059967332363) (lf 2885984291) (lf 2885984291)) (node (lf 14564270279) (lf 1116992771199598646) (lf 14564270279) (lf 14564270279)) (node (lf 8121016421) (lf 1130488177992351752) (lf 8121016421) (lf 8121016421)) (node (lf 3318163) (lf 101164196741128) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73735) (lf 94561892663307) (lf 8781623031379431981064) (lf 73735)) (node (lf 11068532857727317475340) (lf 8412697165899917639704) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569923) (lf 123153758814266) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 16845832214) (lf 8523817079) (lf 8523817079))) (node (node (lf 1140957193) (lf 9328656442) (lf 101166210138134) (lf 1140957193)) (node (lf 105015777091763) (lf 8043735273822407524396) (lf 105015777091763) (lf 105015777091763)) (node (lf 136903762026649) (lf 8486484168583169130568) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178761) (lf 1130525563267301412) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 954875280517398604) (lf 909828290939273254) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 112158642372660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321437) (lf 1117009264277127252) (lf 15101321437) (lf 15101321437)) (node (lf 3391803) (lf 1130525565012131902) (lf 3391803) (lf 3391803))) (node (node (lf 3557072931) (lf 8456585227) (lf 3557072931) (lf 3557072931)) (node (lf 99740291179273090748661770) (lf 8486457137089800208438) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 58830516477995) (lf 1103486371437723656) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457387) (lf 738665108095631368) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286731) (lf 3391869) (lf 6494001586253917896712) (lf 286731)) (node (lf 127005875364007) (lf 1035911484024455192) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 109955995140154) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407076245678) (lf 137998104789004) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 221195) (lf 3892740107) (lf 7010456379322219577356) (lf 221195)) (node (lf 4228243499) (lf 900814488306352172) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 981896874993221696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056315) (lf 1130512368456482842) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 9329000506) (lf 891813891624452122) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 1035922479409578028) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245001371) (lf 8265096220299510841420) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 1130525563401519142) (lf 3162391) (lf 3162391))) (node (node (lf 120958896783500) (lf 116557293273172) (lf 909831590682116158) (lf 120958896783500)) (node (lf 8412670172895966150788) (lf 125351439925300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930162520101) (lf 1035951068054077536) (lf 59930162520101) (lf 59930162520101)) (node (lf 3227975) (lf 1130534363252768862) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 774702708119928856) (lf 7010555456314998652936) (lf 1335435)) (node (lf 1333091880531165192) (lf 83571339903000) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 13893198023) (lf 109958276907066) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 134700106694676) (lf 811059) (lf 811059))) (node (node (lf 13758734477) (lf 9060565044) (lf 909828289194442764) (lf 13758734477)) (node (lf 1450033) (lf 1035922479140782124) (lf 1450033) (lf 1450033)) (node (lf 135254830104774) (lf 1117012562409111616) (lf 135254830104774) (lf 135254830104774)) (node (lf 2007261) (lf 134703328296992) (lf 2007261) (lf 2007261))) (node (node (lf 954846693886673028) (lf 123154631229504) (lf 909831583300042784) (lf 954846693886673028)) (node (lf 12819284126) (lf 125351036928052) (lf 12819284126) (lf 12819284126)) (node (lf 14832853197) (lf 1026932872340865100) (lf 14832853197) (lf 14832853197)) (node (lf 3277089) (lf 1130507971886301232) (lf 3277089) (lf 3277089))) (node (node (lf 14966841503) (lf 1026943867054456843) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 1035927976698921014) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526567) (lf 137999850315814) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490133) (lf 6124985639985762959368) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630814725) (lf 1026904286984699928) (lf 7305793433487435923464) (lf 4630814725)) (node (lf 26941055131685) (lf 7822338305145354944536) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843345) (lf 1117009263874179130) (lf 1843345) (lf 1843345)) (node (lf 1859763) (lf 1130514567077117972) (lf 1859763) (lf 1859763))) (node (node (lf 1695889) (lf 954863185621057590) (lf 8191102047635353419796) (lf 1695889)) (node (lf 12282388627) (lf 8412616112101741101100) (lf 12282388627) (lf 12282388627)) (node (lf 14564368537) (lf 8412634141893413404744) (lf 14564368537) (lf 14564368537)) (node (lf 3219847) (lf 1103478676735262756) (lf 3219847) (lf 3219847))) (node (node (lf 48929945329673) (lf 1008916276754251848) (lf 7969849213937586257956) (lf 48929945329673)) (node (lf 13624729795) (lf 1008916274136809524) (lf 13624729795) (lf 13624729795)) (node (lf 15101321435) (lf 1008922871877861460) (lf 15101321435) (lf 15101321435)) (node (lf 3309873) (lf 134704671424600) (lf 3309873) (lf 3309873))) (node (node (lf 6644129827) (lf 126450951569419) (lf 6644129827) (lf 6644129827)) (node (lf 13490495625) (lf 8265042165009354391606) (lf 13490495625) (lf 13490495625)) (node (lf 991335) (lf 137997836353544) (lf 991335) (lf 991335)) (node (lf 3440993) (lf 909801896485765128) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122439) (lf 900814492534374444) (lf 6051198665889813790732) (lf 1122439)) (node (lf 95119232770189) (lf 981868290106933272) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995624981) (lf 125352782102586) (lf 51132995624981) (lf 51132995624981)) (node (lf 8523800631) (lf 138001997414422) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473609) (lf 112155286781963) (lf 111063023042582) (lf 3288473609)) (node (lf 855785096552530086) (lf 9150539918246993887276) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 136903761928345) (lf 8412724213885960978504) (lf 136903761928345) (lf 136903761928345)) (node (lf 3326217) (lf 1130496976098770982) (lf 3326217) (lf 3326217))) (node (node (lf 10404368998033136959498) (lf 1035940073810214988) (lf 7305766428382346068006) (lf 10404368998033136959498)) (node (lf 117111747289283) (lf 1035944469373550644) (lf 117111747289283) (lf 117111747289283)) (node (lf 17248821465) (lf 8486529214475047567450) (lf 17248821465) (lf 17248821465)) (node (lf 3522875) (lf 1130514570298343492) (lf 3522875) (lf 3522875))) (node (node (lf 6778429477) (lf 774702702281457688) (lf 6778429477) (lf 6778429477)) (node (lf 8043708269824413548682) (lf 8412697182392592056374) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288167125515646877738) (lf 1103490769484300296) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3309935) (lf 101164196823048) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548899) (lf 3506557) (lf 7305658325498614562824) (lf 548899)) (node (lf 1035927981531652230) (lf 819738698957897752) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 990904631520952460) (lf 123151745286202) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105521) (lf 1130494775330652172) (lf 2105521) (lf 2105521))) (node (node (lf 1269899) (lf 109960223064116) (lf 765688905285763084) (lf 1269899)) (node (lf 7449600047) (lf 1008900880973856812) (lf 7449600047) (lf 7449600047)) (node (lf 14967054547) (lf 112157300195392) (lf 14967054547) (lf 14967054547)) (node (lf 1007675) (lf 1130534358689366042) (lf 1007675) (lf 1007675))) (node (node (lf 46732801122323) (lf 9060728890) (lf 8191210137324945391642) (lf 46732801122323)) (node (lf 1548461) (lf 94566456573996) (lf 1548461) (lf 1548461)) (node (lf 9224371956933029609626) (lf 9150539935839179931724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293463) (lf 134702523826218) (lf 3293463) (lf 3293463))) (node (node (lf 2214846491) (lf 1008926172627337306) (lf 972886383511928902) (lf 2214846491)) (node (lf 12027628456416746422278) (lf 1117019159478976564) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 107598678076771388835266596) (lf 1035953265735155812) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162443) (lf 630578716770140168) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597603) (lf 83571943882776) (lf 855785093397463048) (lf 1597603)) (node (lf 58826892337187) (lf 83569997774872) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040714439) (lf 981896874993221690) (lf 16040714439) (lf 16040714439)) (node (lf 2056437) (lf 137998641659924) (lf 2056437) (lf 2056437))) (node (node (lf 253969) (lf 136348770959412) (lf 8781559983183671934988) (lf 253969)) (node (lf 35737416605713) (lf 900814488306450476) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287332377) (lf 1117015860944044096) (lf 53332287332377) (lf 53332287332377)) (node (lf 69826975227967) (lf 134703730999328) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10256632912558071889926) (lf 126453166161984) (lf 6494001601647080685604) (lf 10256632912558071889926)) (node (lf 35738356162593) (lf 109955995140148) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843421) (lf 9150621000632472748108) (lf 1843421) (lf 1843421)) (node (lf 3309863) (lf 1130514568956166192) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293657) (lf 123152416636939) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166964745) (lf 900819985864589366) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143297191) (lf 138002266234954) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277145) (lf 7453151213295266594824) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221568645) (lf 1035911484024225803) (lf 8781532959386884407304) (lf 13221568645)) (node (lf 59926403964965) (lf 918817895323631640) (lf 59926403964965) (lf 59926403964965)) (node (lf 5704933443) (lf 1035947767908483130) (lf 5704933443) (lf 5704933443)) (node (lf 991349) (lf 137999044263958) (lf 991349) (lf 991349))) (node (node (lf 1302663) (lf 100064887128118) (lf 7969885233938512265236) (lf 1302663)) (node (lf 11363716796102272647188) (lf 900814491930394668) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16711885001) (lf 8043735289215570313288) (lf 16711885001) (lf 16711885001)) (node (lf 3285391) (lf 1130507971080994852) (lf 3285391) (lf 3285391))) (node (node (lf 119307280490633) (lf 1035937874518523976) (lf 7010528451209908797478) (lf 119307280490633)) (node (lf 15235375299) (lf 1117002666804314164) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926708908190) (lf 1026937270387376212) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473717) (lf 134706147819630) (lf 3473717) (lf 3473717))) (node (node (lf 15235063971) (lf 1117019160754192486) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 9150485880549023481910) (lf 1663051) (lf 1663051)) (node (lf 827465) (lf 1103473177297993736) (lf 827465) (lf 827465)) (node (lf 3391845) (lf 6051225685288554807304) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4899086345) (lf 981879286095626284) (lf 828743704692031500) (lf 4899086345)) (node (lf 103915460010125) (lf 9150593950447406153752) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632900) (lf 136347495776314) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023655) (lf 138003608223766) (lf 2023655) (lf 2023655))) (node (node (lf 1187981) (lf 119855827861562) (lf 999903577189629974) (lf 1187981)) (node (lf 1107989974287311014) (lf 8486484153190006341676) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 52233044189211) (lf 1008916276150272072) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260685) (lf 134702523793446) (lf 3260685) (lf 3260685))) (node (node (lf 14698143899) (lf 112158642372619) (lf 7453376409769309945894) (lf 14698143899)) (node (lf 125907840344261) (lf 1008926169741606964) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181475939) (lf 1035947768177016922) (lf 7181475939) (lf 7181475939)) (node (lf 3375425) (lf 1130534361507938372) (lf 3375425) (lf 3375425))) (node (node (lf 94569074278532) (lf 8412490000317058220056) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982089117834) (lf 981884782781349942) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315693645) (lf 1103500665089097736) (lf 7315693645) (lf 7315693645)) (node (lf 3391859) (lf 909801896485847048) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 8781397851398063046664) (lf 1204357)) (node (lf 319525) (lf 918817891968040984) (lf 319525) (lf 319525)) (node (lf 7449731147) (lf 136347495432250) (lf 7449731147) (lf 7449731147)) (node (lf 958515) (lf 1130507969470382092) (lf 958515) (lf 958515))) (node (node (lf 9887652990688889487364) (lf 116557292929076) (lf 828753600296828940) (lf 9887652990688889487364)) (node (lf 16040468655) (lf 8043600165833586163756) (lf 16040468655) (lf 16040468655)) (node (lf 16577667271) (lf 1008922871206674496) (lf 16577667271) (lf 16577667271)) (node (lf 893021) (lf 137999849668640) (lf 893021) (lf 893021))) (node (node (lf 10182981044251920580612) (lf 109960491499584) (lf 792724797103849504) (lf 10182981044251920580612)) (node (lf 69823350956091) (lf 1008906378532012084) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321755) (lf 9150566957436944203852) (lf 6510321755) (lf 6510321755)) (node (lf 3162395) (lf 1130512369530224682) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 1035947770391609434) (lf 999917876880851032) (lf 2080595991)) (node (lf 12027736546106338197510) (lf 136347898544180) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1099004218327990436) (lf 125352782151780) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293515) (lf 828739306377019400) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409359877) (lf 900803497418096664) (lf 972878683709308936) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 7822320290746845429784) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695945) (lf 112157300195386) (lf 1695945) (lf 1695945)) (node (lf 2056439) (lf 1130494775867523092) (lf 2056439) (lf 2056439))) (node (node (lf 385035) (lf 100059450884103) (lf 972858889278242836) (lf 385035)) (node (lf 11879686289) (lf 1026915279751872556) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769417) (lf 1117018059967332416) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529086) (lf 134705073340448) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18143619768341) (lf 136348770959424) (lf 6494019616045590200356) (lf 18143619768341)) (node (lf 1597507) (lf 123151745286196) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 1117004866230616140) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 1130534360165761072) (lf 3244331) (lf 3244331))) (node (node (lf 10625756967207516225552) (lf 123154363039840) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4899512329) (lf 1008906378532094006) (lf 4899512329) (lf 4899512329)) (node (lf 1071983720075411622) (lf 1130484879457419272) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440987) (lf 74768938352648) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074183301) (lf 83571944439832) (lf 8781541966586139164680) (lf 11074183301)) (node (lf 59926672416781) (lf 8486457120597125791768) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916691) (lf 1026943867054456890) (lf 14295916691) (lf 14295916691)) (node (lf 2040053) (lf 137999849668630) (lf 2040053) (lf 2040053))) (node (node (lf 1695903) (lf 100064014286859) (lf 91262015504406) (lf 1695903)) (node (lf 34638307581975) (lf 8486421102795223040044) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930389) (lf 954873079279550536) (lf 136904298930389) (lf 136904298930389)) (node (lf 3416479) (lf 1130512369127571492) (lf 3416479) (lf 3416479))) (node (node (lf 118757524668552) (lf 109960491778120) (lf 7305703377987562766374) (lf 118757524668552)) (node (lf 55530505183301) (lf 1008918473160097844) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457348696) (lf 9150621005030519259220) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408183) (lf 909831586185822270) (lf 3408183) (lf 3408183))) (node (node (lf 12013887651) (lf 136348502524010) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 9150503894947532996662) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930564976683) (lf 1103478674856214536) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539301) (lf 7010456377123196321800) (lf 3539301) (lf 3539301)))) (node (node (node (lf 110511187370117) (lf 1035922481355735084) (lf 7453151215494289850380) (lf 110511187370117)) (node (lf 846771849111306380) (lf 1026904286380720152) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400518164) (lf 981894675969933376) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583256) (lf 1130493676758532122) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1204243) (lf 125351036928011) (lf 6493992588950267789338) (lf 1204243)) (node (lf 16644513974) (lf 8412724198492798189612) (lf 16644513974) (lf 16644513974)) (node (lf 52232909840411) (lf 1026930674659786824) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 1103489671985922086) (lf 3244303) (lf 3244303))) (node (node (lf 12684845205) (lf 1008922873824018516) (lf 7453277332776530870314) (lf 12684845205)) (node (lf 125908377247941) (lf 1117012562409111604) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 119855224012890) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 1103512763877933126) (lf 3522881) (lf 3522881))) (node (node (lf 1026915284114751620) (lf 83566776451096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132458688525) (lf 9150593966940080570422) (lf 51132458688525) (lf 51132458688525)) (node (lf 69826438324327) (lf 1103512759717183496) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408249) (lf 6125057697579801018376) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 7305649318299359805448) (lf 155655)) (node (lf 30239724199971) (lf 981868287690702872) (lf 30239724199971) (lf 30239724199971)) (node (lf 13758980293) (lf 1116992771199942710) (lf 13758980293) (lf 13758980293)) (node (lf 13503584176538181550126) (lf 137998104707084) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 900803498022609030) (lf 94566456066059) (lf 693631310576697356) (lf 900803498022609030)) (node (lf 4228259887) (lf 819749693805723692) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 1117002666804314176) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445854497302812229816) (lf 138001058578458) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10403094675) (lf 7114014727) (lf 7453232287984164061210) (lf 10403094675)) (node (lf 34638576115755) (lf 1026915280154820652) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584816600607743361050) (lf 109959619362888) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195157) (lf 1130514568285077542) (lf 3195157) (lf 3195157))) (node (node (lf 103364428988556) (lf 1117009264881107028) (lf 972878686393663536) (lf 103364428988556)) (node (lf 7822338331541218279556) (lf 1117015860944044084) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 1026943868799320160) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 1130534361910591562) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335431) (lf 136348770959367) (lf 7969759126551875895304) (lf 1335431)) (node (lf 401445) (lf 1035911484024504344) (lf 401445) (lf 401445)) (node (lf 1695943) (lf 1008916274136809530) (lf 1695943) (lf 1695943)) (node (lf 1007699) (lf 1103500665357533196) (lf 1007699) (lf 1007699))) (node (node (lf 11611021453) (lf 125353654517812) (lf 7453250294686092181516) (lf 11611021453)) (node (lf 16040452263) (lf 954857684640153644) (lf 16040452263) (lf 16040452263)) (node (lf 135254830153938) (lf 116556688949312) (lf 135254830153938) (lf 135254830153938)) (node (lf 2105589) (lf 16845832224) (lf 2105589) (lf 2105589))) (node (node (lf 14295441557) (lf 119852807749643) (lf 111063023042592) (lf 14295441557)) (node (lf 96114251522628260181950494) (lf 109955995090996) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6241820749) (lf 9150593979034708475980) (lf 6241820749) (lf 6241820749)) (node (lf 3178785) (lf 1130534359763107882) (lf 3178785) (lf 3178785))) (node (node (lf 6375858207) (lf 119855223881739) (lf 6375858207) (lf 6375858207)) (node (lf 15503843527) (lf 981884780365168694) (lf 15503843527) (lf 15503843527)) (node (lf 6912794663) (lf 136347898544234) (lf 6912794663) (lf 6912794663)) (node (lf 3391829) (lf 8781280757807751200776) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 981868290710913048) (lf 7969849198544423469064) (lf 4630618117)) (node (lf 94569476931722) (lf 900803495471939608) (lf 94569476931722) (lf 94569476931722)) (node (lf 1679505) (lf 1026937269984591930) (lf 1679505) (lf 1679505)) (node (lf 2056403) (lf 138001058529300) (lf 2056403) (lf 2056403))) (node (node (lf 1187975) (lf 100059853537291) (lf 828753600833699860) (lf 1187975)) (node (lf 3557187619) (lf 7822320301741961707564) (lf 3557187619) (lf 3557187619)) (node (lf 15101272277) (lf 8456585280) (lf 15101272277) (lf 15101272277)) (node (lf 2105569) (lf 1130494776941264932) (lf 2105569) (lf 2105569))) (node (node (lf 48929945346057) (lf 954873081225707592) (lf 7453277329477995986980) (lf 48929945346057)) (node (lf 13624713411) (lf 8456241204) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756454942) (lf 9150566961834990714964) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440941) (lf 138001998348358) (lf 3440941) (lf 3440941))) (node (node (lf 2886000675) (lf 1117018061242564708) (lf 2886000675) (lf 2886000675)) (node (lf 13490512009) (lf 100064014368822) (lf 13490512009) (lf 13490512009)) (node (lf 6913040457) (lf 74774642688008) (lf 6913040457) (lf 6913040457)) (node (lf 3342687) (lf 855758700152012808) (lf 3342687) (lf 3342687)))) (node (node (node (lf 188423) (lf 94567328596012) (lf 666609712141336588) (lf 188423)) (node (lf 11068532859376786243596) (lf 8486484142194890063896) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569875) (lf 1035953265466703930) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 138001460477974) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731789) (lf 109960223064122) (lf 891803990382395414) (lf 2214731789)) (node (lf 101717107957927) (lf 8265096202707324796972) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930377) (lf 981894677043822664) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211529) (lf 1103512761596231716) (lf 3211529) (lf 3211529))) (node (node (lf 50031738740763) (lf 981896874993221643) (lf 972878685722574886) (lf 50031738740763)) (node (lf 97926681115941660810297348) (lf 981901273039798324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321433) (lf 8412724223781565628506) (lf 15101321433) (lf 15101321433)) (node (lf 3440955) (lf 1130534361105285182) (lf 3440955) (lf 3440955))) (node (node (lf 29140078338083) (lf 9329164394) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291233317385855918090) (lf 954863183674900534) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288176133265261609034) (lf 1130507969201946632) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3211631) (lf 747672307484590088) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 548875) (lf 3416479) (lf 828753600028393480) (lf 548875)) (node (lf 819750800901554310) (lf 83569997676568) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832738501) (lf 112155286831162) (lf 14832738501) (lf 14832738501)) (node (lf 2105583) (lf 1103472078054785036) (lf 2105583) (lf 2105583))) (node (node (lf 352267) (lf 9328607284) (lf 7453178237092054122508) (lf 352267)) (node (lf 7449468971) (lf 918828887084269612) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 1008918473160097856) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1040507) (lf 1130514567479771162) (lf 1040507) (lf 1040507))) (node (node (lf 14161240211) (lf 136348502523962) (lf 909828290133966874) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 9150620983040286703660) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 120410684874907) (lf 8412670172889455689804) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 1103512761730449446) (lf 3211543) (lf 3211543))) (node (node (lf 990895282450497676) (lf 116556688949259) (lf 972881985465417790) (lf 990895282450497676)) (node (lf 8412670172896167501956) (lf 1117018059967332404) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7315693637) (lf 1117015860944126048) (lf 7315693637) (lf 7315693637)) (node (lf 3260743) (lf 5460866824533992112136) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 83571943833624) (lf 7231916385199915925512) (lf 1597579)) (node (lf 1400875) (lf 900803493190172696) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 1117002666804314170) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 137998641578004) (lf 679987) (lf 679987))) (node (node (lf 7527046280383705464964) (lf 9329000500) (lf 999900281742016524) (lf 7527046280383705464964)) (node (lf 35737416622125) (lf 94565114003500) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777753) (lf 119855223881792) (lf 1777753) (lf 1777753)) (node (lf 2007229) (lf 138001863180320) (lf 2007229) (lf 2007229))) (node (node (lf 84022336846697872777953286) (lf 125353386082368) (lf 891820483057057824) (lf 84022336846697872777953286)) (node (lf 12819218590) (lf 7114014772) (lf 12819218590) (lf 12819218590)) (node (lf 1810651) (lf 9150611993433217990732) (lf 1810651) (lf 1810651)) (node (lf 3326241) (lf 1103489672657010736) (lf 3326241) (lf 3326241))) (node (node (lf 122058542669978) (lf 1026943869671735392) (lf 122058542669978) (lf 122058542669978)) (node (lf 4899528773) (lf 100062672142390) (lf 4899528773) (lf 4899528773)) (node (lf 127008828350631) (lf 138000118751274) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539285) (lf 828743704423596040) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9463472261) (lf 1026904284635267083) (lf 7453367386077380771848) (lf 9463472261)) (node (lf 26941055131661) (lf 8043699234030272217112) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008919579920498832) (lf 116556688949306) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1728691) (lf 1103500665894404116) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 981884783653765174) (lf 855785094202769428) (lf 1302667)) (node (lf 100067571941522) (lf 8486403088396713525292) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101272265) (lf 918844282260521032) (lf 15101272265) (lf 15101272265)) (node (lf 3227907) (lf 1130500274499485732) (lf 3227907) (lf 3227907))) (node (node (lf 48930482233353) (lf 1008916277022687304) (lf 8191327236412815376420) (lf 48930482233353)) (node (lf 14161600707) (lf 1026930672914726964) (lf 14161600707) (lf 14161600707)) (node (lf 15101321375) (lf 9150593983432754987092) (lf 15101321375) (lf 15101321375)) (node (lf 3375413) (lf 138003206307928) (lf 3375413) (lf 3375413))) (node (node (lf 11208532131) (lf 126453166194790) (lf 11208532131) (lf 11208532131)) (node (lf 119310502109321) (lf 8412616117599299239990) (lf 119310502109321) (lf 119310502109321)) (node (lf 843849) (lf 1103472077786349576) (lf 843849) (lf 843849)) (node (lf 3490145) (lf 972852292208476168) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 900814492802809900) (lf 6124985642184786214924) (lf 1368199)) (node (lf 103915460059277) (lf 8412724187497681911832) (lf 103915460059277) (lf 103915460059277)) (node (lf 51133264076869) (lf 126450951569466) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130791) (lf 138002265882646) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288604689) (lf 112159514787898) (lf 118759604551702) (lf 3288604689)) (node (lf 9076653869361651925158) (lf 954857687458938924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9150593986187708924056) (lf 8486511190180933402696) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3178765) (lf 1103478676869480486) (lf 3178765) (lf 3178765))) (node (node (lf 10404369013426501148682) (lf 112159515033676) (lf 7453340380972290916390) (lf 10404369013426501148682)) (node (lf 125907840311491) (lf 116555346772020) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214564942040) (lf 1026940568922259546) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277119) (lf 1103500669115629636) (lf 3277119) (lf 3277119))) (node (node (lf 55528894341157) (lf 774702702684110872) (lf 55528894341157) (lf 55528894341157)) (node (lf 927853687049044106) (lf 8486484158687564480566) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742821) (lf 1130512367248523272) (lf 7315742821) (lf 7315742821)) (node (lf 3342703) (lf 855758700152094728) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 7453232278088559411208) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 7379517368183718068248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 125351036977210) (lf 1695823) (lf 1695823)) (node (lf 17181819056) (lf 1130496974353940492) (lf 17181819056) (lf 17181819056))) (node (node (lf 1400971) (lf 109955995041803) (lf 6493992581253686394892) (lf 1400971)) (node (lf 11879702699) (lf 94565113954348) (lf 11879702699) (lf 11879702699)) (node (lf 14564352199) (lf 1117004865827602496) (lf 14564352199) (lf 14564352199)) (node (lf 2056411) (lf 134701180551200) (lf 2056411) (lf 2056411))) (node (node (lf 46732801155093) (lf 8456192011) (lf 747687700647411744) (lf 46732801155093)) (node (lf 1564735) (lf 1116987274044571692) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 954875279644983372) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326231) (lf 138001058709546) (lf 3326231) (lf 3326231))) (node (node (lf 2214846487) (lf 1026940571136852058) (lf 999907981276201030) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 126452293746740) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909316706469) (lf 9150621013826612281444) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195211) (lf 6124949611188743929864) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7158066364012550996100) (lf 83566776221707) (lf 882806691161735176) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 1116976278525181976) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 1008918473160097850) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 1103472078591655956) (lf 2007267) (lf 2007267))) (node (node (lf 385041) (lf 9060728884) (lf 81366008119316) (lf 385041)) (node (lf 4362477585) (lf 954857684640202796) (lf 4362477585) (lf 4362477585)) (node (lf 66526426865737) (lf 123153758814272) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826975096895) (lf 138002265882656) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10256632915856673923078) (lf 7114063883) (lf 828753601907441700) (lf 10256632915856673923078)) (node (lf 175926223028272) (lf 112155286831156) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832804045) (lf 1035940072937799756) (lf 14832804045) (lf 14832804045)) (node (lf 3408169) (lf 1103500667773452336) (lf 3408169) (lf 3408169))) (node (node (lf 53330676293649) (lf 1117015861950873696) (lf 53330676293649) (lf 53330676293649)) (node (lf 4899528713) (lf 918834384642506806) (lf 4899528713) (lf 4899528713)) (node (lf 135805189808295) (lf 1103458883646619656) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342681) (lf 7969660047360073564168) (lf 3342681) (lf 3342681)))) (node (node (node (lf 10000375941) (lf 83569997447179) (lf 7453376393276635529224) (lf 10000375941)) (node (lf 59926403964941) (lf 8043735262827291246616) (lf 59926403964941) (lf 59926403964941)) (node (lf 1745107) (lf 119853881704506) (lf 1745107) (lf 1745107)) (node (lf 958565) (lf 16844587030) (lf 958565) (lf 958565))) (node (node (lf 1433735) (lf 1116992772206690358) (lf 8191246162823429537812) (lf 1433735)) (node (lf 1387172460461588500) (lf 7822338316140471222316) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14564270233) (lf 8265096218100487585864) (lf 14564270233) (lf 14564270233)) (node (lf 3293443) (lf 1103489671851704356) (lf 3293443) (lf 3293443))) (node (node (lf 119309428007061) (lf 1035937872303685643) (lf 7453250308979743342630) (lf 119309428007061)) (node (lf 1613893) (lf 109959619084340) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 9150611997831264501844) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 138004682702958) (lf 3506485) (lf 3506485))) (node (node (lf 11476983971) (lf 126452897923174) (lf 11476983971) (lf 11476983971)) (node (lf 50033081294923) (lf 900819989488533558) (lf 50033081294923) (lf 50033081294923)) (node (lf 991305) (lf 1130494775062216712) (lf 991305) (lf 991305)) (node (lf 3424613) (lf 6272586614173472079880) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4899151881) (lf 1008900880973791243) (lf 7010429357724455305228) (lf 4899151881)) (node (lf 846773498580123812) (lf 8486529178191163850776) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 102762974726248130400632852) (lf 8456585274) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 138004682096662) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456905) (lf 119852807700491) (lf 891820483057057814) (lf 11879456905)) (node (lf 1107989974220161190) (lf 981879283881033772) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 51133398212635) (lf 8486529204579442917448) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326221) (lf 101166210834470) (lf 3326221) (lf 3326221))) (node (node (lf 14698111123) (lf 112159515197516) (lf 7969885243834116915238) (lf 14698111123)) (node (lf 125908377215173) (lf 1026940568519524404) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181492323) (lf 9150621008329054142554) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 1130514570432561222) (lf 3408193) (lf 3408193))) (node (node (lf 125355869642914) (lf 9150359763266782461976) (lf 125355869642914) (lf 125355869642914)) (node (lf 1679437) (lf 8412724203990356328502) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 1130522262853320712) (lf 7315693613) (lf 7315693613)) (node (lf 3424627) (lf 972852292208558088) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 6494019600652427411464) (lf 1335429)) (node (lf 3288653833) (lf 954846689523875864) (lf 3288653833) (lf 3288653833)) (node (lf 6375989319) (lf 8456241210) (lf 6375989319) (lf 6375989319)) (node (lf 1007735) (lf 1103489670241091596) (lf 1007735) (lf 1007735))) (node (node (lf 9887797105876965343236) (lf 119856096297012) (lf 7305658327697637818380) (lf 9887797105876965343236)) (node (lf 11745452199) (lf 8412535047308448284716) (lf 11745452199) (lf 11745452199)) (node (lf 14967005383) (lf 1026937269984591936) (lf 14967005383) (lf 14967005383)) (node (lf 1711434936395595868) (lf 134701583253536) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10268876947) (lf 112159246352448) (lf 101166210138144) (lf 10268876947)) (node (lf 35738356211759) (lf 1026920777309929524) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241869909) (lf 981896877409255500) (lf 6241869909) (lf 6241869909)) (node (lf 3195163) (lf 1130514568553513002) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 119853881704459) (lf 1071975470918910040) (lf 4228112411)) (node (lf 127007083520195) (lf 100059853570102) (lf 127007083520195) (lf 127007083520195)) (node (lf 134155788124324) (lf 1117018060370149476) (lf 134155788124324) (lf 134155788124324)) (node (lf 3342667) (lf 7010393326728413020168) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 900803497686532120) (lf 999900281473581064) (lf 2483101701)) (node (lf 90068884532267570048622602) (lf 8043681219631762702360) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15101173961) (lf 1117004865827602490) (lf 15101173961) (lf 15101173961)) (node (lf 2023651) (lf 1130496974890811412) (lf 2023651) (lf 2023651))) (node (node (lf 647179) (lf 100064618299446) (lf 999880487445118996) (lf 647179)) (node (lf 97318457409680) (lf 94565114052652) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287234073) (lf 125352782102592) (lf 53332287234073) (lf 53332287234073)) (node (lf 14093884496544902398014) (lf 138003608223776) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 13745439023113) (lf 9060728896) (lf 828755800930730020) (lf 13745439023113)) (node (lf 4765294659) (lf 125351036977204) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701915) (lf 8265123246295321624660) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309867) (lf 134702926594110) (lf 3309867) (lf 3309867))) (node (node (lf 87046201075363972919787536) (lf 123153758814219) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5973286921) (lf 1026920777310011446) (lf 5973286921) (lf 5973286921)) (node (lf 1108012517094375590) (lf 134699301388296) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490139) (lf 738665108095549448) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221666949) (lf 94561490010123) (lf 7969903241739952013320) (lf 13221666949)) (node (lf 59926403915789) (lf 9150539907251877609496) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794259) (lf 1035951066443415610) (lf 1794259) (lf 1794259)) (node (lf 2007269) (lf 138000118136854) (lf 2007269) (lf 2007269))) (node (node (lf 1695919) (lf 4295442439) (lf 12348293142) (lf 1695919)) (node (lf 65425170161687) (lf 918828889097732140) (lf 65425170161687) (lf 65425170161687)) (node (lf 123709622493337) (lf 9150539933640156676168) (lf 123709622493337) (lf 123709622493337)) (node (lf 3449251) (lf 1103492970386636836) (lf 3449251) (lf 3449251))) (node (node (lf 118759605084308) (lf 1117002667811340360) (lf 855785095410728998) (lf 118759605084308)) (node (lf 55531042054213) (lf 1026932871938015284) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517664) (lf 1035944470984310868) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424567) (lf 1130514569895690302) (lf 3424567) (lf 3424567))) (node (node (lf 15235113123) (lf 136347495776267) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 918834387998048310) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076801099) (lf 1130500272620437512) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359083) (lf 7305604282303086018568) (lf 3359083) (lf 3359083)))) (node (node (node (lf 684626317392527492) (lf 1035922479140667403) (lf 7969660049559096819724) (lf 684626317392527492)) (node (lf 846773498580074636) (lf 9150620972045170425880) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119311307530437) (lf 1008916274136809536) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775325369) (lf 1130494776270176282) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1543675923) (lf 125353654517818) (lf 6272640667264605274138) (lf 1543675923)) (node (lf 136351858475160) (lf 1008900881645305900) (lf 136351858475160) (lf 136351858475160)) (node (lf 50033349713947) (lf 1035937872572366920) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 1130511269750145062) (lf 3260687) (lf 3260687))) (node (node (lf 12684845197) (lf 1008922874092453972) (lf 891813892698193962) (lf 12684845197)) (node (lf 117111747289221) (lf 119855223881780) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 1117012562812010586) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 1130534361642156102) (lf 3547567) (lf 3547567))) (node (node (lf 125355869642884) (lf 83567179104280) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928551710733) (lf 9150611981338590085174) (lf 59928551710733) (lf 59928551710733)) (node (lf 61030076833871) (lf 1130534357481406472) (lf 61030076833871) (lf 61030076833871)) (node (lf 3424633) (lf 6272631650169745866760) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p38532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x178c27e8af6a5774aec72f52c181920cba76cced91ba20ec476e52bb9d423c4c7408f251e3e03bc144808d0206002621184fd00113d5e0eb82488d931b2443a8f56a49b0f041c44e2b8b420e7243ac2e906551b263648ee9043a3c42364d2bb159621d4136827300b23c9c79e808f05061b2406a8193035a06a47c68e771d2a3b0c93d806701de030c9268e2b1e214a1616c832a9c57087c6ff807f027638aa926c06f054a073c926820ea50706740975261854a0bca364cec3257621d41398f3d0d2e4a14077832f01ae037c1528f1100d24b0c6ff92c102760cac16c8f5702b239dc7c59261025e1c3436487270376155c2ad9282a5874aec43a832f054a3c44139821f1e794b0695d8059159601fa95fc06d00fd4aee35286a325764af60d4818ca57721d495992b985360cba95bc8090e3d4ad609d81b8a5671a9413d827f012e0a8495752b184fe4abe0e882488f13201c3c452ad81864aae37e86d10f1a0e5236ac8090df500260b6871f0e461b3436a86fb0f36030c00483e290eb21d47ab52a18e461fac3cd529d8d924a6639381ba9c57040c03392a490eb21d406a80d7065d21d694c88751e7a0cbc06482be90eb07fc7938875049a3ba41278e2b25323b0c94e8dff00ca03bc9428283011e4a840d681a91f1a39dc74a927b02864aa608192a781864a9637e92a38da21c4409852a186660ba494fc21f1e214a7602c86a50d4603c40fa807f0062054c0c5929b8352495294cc0cb03fe3c9c43a829b1e7a0934774824f1c560a9478880db00b207d40189255251e087c6ff929782a601fa948c7130fd61cca947c6a50d46062a943c70d100e1b927bac729158f2024383487590ea2b1c1974875a52221d2563cac7054a0a6c7888f3d043207dc77448758d2e21d494386470c7a03240d681a91f1a39dc74a81031eea4a3a0ffc09703fd4a5620583f0a4c303f40819260a3db02648f652938db21cd2948c6970c8e18f40d681a91f1a3a5427e928f9f0e4a368fe84aca517013c03f5289903a1f8640787e083ff0a8412241f783ee007c0ff52879d864a160cb8e76a50715547c65281900e1be293fc55524fb155c0de4f759d2a49ec04686a50d4613f40b6818d03161c8c02b80af0daa0fdc3cd83e3068210447ba527b8d2e107c20d92799efe47f47c3527781aa035c19952758536185a563cac7065549ce26984a6a4e3054c0c5526f8192032c1995257839e083a928c06d01092b1e322863524a22b1c6ff806d1592495c1e78598958f2b1c350863d0c6a1a14174926d84463c42935c487025949a603782a5039e084292bc08315970324065832e9593191431a805300aa1672563d251095e1a5c34686450c6a0c5c2cd859924ae49a41e591cb15922b545688f870cca0f7435e8ac510320df422186e3158e2b2c3e4851f0a7e1572934c06124d2191431e83b71efe49ac8eb52578c8a18d42cc863d24ae2b4c2e78b0f24d749342dd5257910a1a5c57c8b1306ea0dac92b5269a3aa37fa933c02124cb00d40fa526380aa4752930d2551d29497e0788082a4bb19ac92dc6bd24b32064371880b90161a7a92bcae107e60f747c352558d2e494e04a8178a4a3493432386450c7a18d42cc85bb249f475c254524d85d23d5a925c6470c7a12a2196c4d1094d0cae19680db06554926154860d248f037419747618cc20dcc29b848a8dc31b843b046dd861e1d8c3b286e30dba1d3c3ae82d1043a0b8290fd21f0ec5491633084cb0d0d07660ec81db0ca148f634f923d1019490e3328752a42348443b15241901e1d4291fc2ad066d48f636e923b8f96157291cc8190dc61f242ae52378cf248d632e86c30d0548ce32e82f90d861a1a918c1d5006d48be371877483f301640fc522d8cda1afa915c1b5067148a637187750671489e3ba875b90361d6a912c55d0f4e203c3e552238cc2115c2668539024e12323a9c68f0d7d1b7e3a983390dbe1de2910c819243f206c3a7521d8a721aca90dc2d323df1a7c8f78752a433195433e52178a5a1aca3fbc7f70c611ea640087a8a42b1efc3e8876aa4271e943dcc81b0f71484640d87faa41f1974341520d8dbe1d7c171520b90021d4a904c29f0485481e2ae87ff10021f32902c65f0b31480e336832105c1480600e8033070d47fe03680f700fd47861a691e0a3fb0264216834d07e947ee3388688a3f301c433a83a8a3ef1e3c8fac7eb0e2547ce06980d9006d47c634f87d723df200440841d583a6075432844a58cea1294038842d075147b621783f4a3d719c434151e987a202028f3c43701c1479631f864b094d1a2e32e868aa3c701b407b8082a3c3026421683eca3bf18f425344ab8956190425251dd8ad2159435951db9be613f46fd51d9894e129433a91d6a39702641a391caa3af109c03883c1068a0ea28eac06d01f2474e1e68082a3a310a42aa51cf80da109c1e383a8a39b01b407c83cd0101472e203842507d9472634f8337101a203c3bb51c78a76471618a86b2a387148434983dd0be24706280869f0f7246fe40d880aa37b0a8c12247d5901e1f528ddc6930a4217e48dcc2630d3e1d243f88812a36f14cc35951b58d2614841ee8506a367147428151b18ff646be40d8818a35b192c32085bf0b720a9c10751ab8caa19a433e445d88b6117401b51a98caa19f431282d0a34f1a5416483190619) (ReplayFast.packedGroup 6 0x315c63b8647020e49540d58f650a7e477c630815709a20c02196d34117864d0434682c9065a078c1958db325f62d0a3b1c0950d2e05e435286a30062007408381f504e60642042c0851de11b7640787ba865b4d4c33682c90d1a1b749b0865b061e1d8c3b3876d103620043bf874f0ebe208c16882e103da086c19689dd1b361afc93983011e82378c9378ac900fd0cb6346922d0c6a19142cd853d0d2e18f43238d6f0a7e0cb46c15361a6a61b745cc868d26c248b49b1881ca6c31a5c5bd863d0c8e14f429f832d17091b76336868d0dba4d829b1c80f0eca4cca9b0c6350c8a174c2cd8b8c8dbb195416486dca6a70b245cd865b0d1a0c3c3b1881b0e9e18d43229360a68318d4322868d065636cc9a982c9061e1d8c40d874f26824d865cd82d126bf078c0f6859b1b394d0634682c9061e1d9c400875f2682088490152739b4e1a5c6bd863d0c8e14f429f92731b1d4d7633482e104420cda9adc53d0d2e18f43238a8314d214fc1968a72a6b304f475553578a7a129a9aac2ad0bf6185a9a9c32b1b661a3459082c5061e1d8c40d874f0eea0b441138336a45348a43b1535190021ffa9a7c4cb06094d3698a8190a69739549948e2ea693203c3d353478cb60b14169533d98124cf463b5345955e2c5418e8abea687306c604cc0906320c8c6634c0998120c745e15341a6664cfe19b922fa45e1d8a99ec321175d4cee16282d0a6733d7c20e8f66a66f025412382450062036c92a5335807600f470e817b1c914cce1648323061d206640d881924851c1e38388090dcd4c9e74085e31d1d4b5e15692d700124c9c1108ef8a3b7476c6e252d785520cbc15493270c7a191c06e81ad0c1a4cbc96b532d88560382993c221264e4cb4947832b05d24cc41158dd6a663014498352fd883e106c97e532f8b6a12b2996c2ad010a0aa40d4929b066600c400e82e9260e375c0fa932b844a3b1a994c10725354c9e1568221010a0aa435286a3065e06a40c5812502a6089c1158dd71ba24c960e781f4a643196c990530780da4c1a991ceb7032e39ba990c2c525f54c7e9798e55032a395a98ec23d2637030c36a873aa633201c39c5317855a4bc298ac0f100fd497e210841d082e01b471092e11c4a0f1c027925ea6271a5c78f91fd1e394c463fc8730a61f040c36c530d9cbe38fc6ed930b827e04ba984c219043e3742983c0f900fd4b3639586e98ff21ba2368c6971be647f46f7408580124b343688e5d010a065c74e52cd811202340478e7f1dda06a496646d181de3a72042c0091cba019c36492ff0512030c37e86d10e221e340428e9ca60b0b6436c408580ce4bfc982813b028604f40a28dd71c7a3c2c0368051010a0f241e78f031dfe0cfc2d1839ca60b4bdc981c06702614c060a181b8a5ff1a5c20e842125fb3c1c8fe8f028db3019c36c52f781fa040c97b52fb85a2487c18752f990361d8a97bd29b1cfd388634b809923fa0fc42058e20a5eb03bc0768dcca5e7065c0ce8e78a5e31a8430b52ef9e0e16a47bb52ed90121bc28dfc6310d3e46fc3f95259a4b21afa975c65524b2490a371c6e310321d4a974c8090e754b9e0ca80c3013e4b9637c88070ddd4b8e35286a3009e01440c75295884a4a52970c41d08423dda36dc79301861b6c38152df8dfa030a96ec7f90f194b6e0e08248a5b316a4967529581261a5c94a52d78c9218f4179832aa59f0d0c1ce52cda4aa0a8494bc03104911b3634b841d084207fe79a91fd1e65002600492b303fe1b3494b8f16a5931c4409752978d92002436682a500de023c964832b065e0b640648193035a06a47328ea7252e4b3409d813d00fe014472352c980121b3479552c180a201fa95ec099084a0382366c2a50d4a1a8c17492bd06650026152806f0012073c3668009054a1b2496092c9032606b40d4832b05b24b3a96ad2d101854b2e96580c2a5a71fe438852cf81263d5c95d8f2b259e0164037807f02764a5e1448e651d4e3a1c033810301de04bc94b92d18e221fe437e52cfa5763994966cde300ce0a240768ea71d0e4a5c0a1810325971bfc8fa812ea5930a949608009039e024c03780e104221d36322863d084e16e236cc0c30dfa1b4438881388573030c38082b90db21d32962d2c51d26069472a52c5833a068473a52c38bc639ba95dc08d011e3a02954c05903e9002600492c687cf201c386400980121a9415280931eae01bc36486a30c8a18f40648193035a06a41f3808f051e4aa4107821105d24b14027807f0106062c08f8037073e16e2954c06f1d9e396c73e8e991dca03bc21192a1027604f40a18e391ba2015c03f52a180ce4aa2940c0c325021b9294bce651ea6019c21180c295ef0a9403786cd85d2083a1f3c2a500de083c1748f1680131a9415280931eae09dc36486a30d2e007c018803525364b1c06480dd032606b405783f503160fdc95d80312536070400f86a5054a3d5c13b806f011e0a3c961806700121b347418f3b1e6a040c21184fd0bc60f9c950816c8e471fac39146cd844a09343668f4b252e37ca366c28f011e1a5c20e85e315ee08f439d86cd0df6030c0778e7909fa3afa004cecf1cfa3a647728ee1020603bc00452c7854a0cba962cf2b044a378a961c6a5054a3d5c13b92c306660ba473252c380624a6c01a869701ba06b41fa8e611cb639547378e75049a)) (q (ReplayFast.packedGroup 6 0x38840a184070c2600ec7b58f33077a093c7175395852a3c9a92bc22924ad49ce2f19394a4af495c3c687f90dfa0b640d4819300ca4e2c9ce8ed51d32023c14680eb0185495e16c80db01aa49cc114925701ba033c03280730d2e3b848fe83f51dba0cf41a38ed907294e769af938b1d9549ce9af82d902ca187493985e3271608a4765538b81b6035492b527385b2036c06a8065041e08540e785a1259e49cc1148ee8a4e716d41148edc9cb716841084909a4e606ac73a938b0352399c1118e5d26be397c1468e5701d6064c032808f01861c043e287ed01b603541148e5b039e08442d089090d72181a9cdc0ad04f94e6607592f51d454e5e211927aa72b184c76153938d2e2fd418e8ba6a7233adc8fe8eb2a71f1c4c0c9938d80ca050c09b530183264c022ffc5ff0fd61cb40dc538b8d2e106c20f8e6f23fa39b29c4cf2d05ba39829c3c0c901b61a9413e82be8bff0a2c0e3808f0dfe1ccc06182090b4217fc306927b1f194e16081819d011e0c2c16e816b13c64e0e9698720a55f4cf460d46d5802e030c36a86ca8e7f1f1439f4ecf9d9e3c4c04b92aea7034e0474a535b83a24d6a9c0c30b1e4d4dfe1fa8f348f0b1fe43c2537d83a209ea9bdc2971dd91e4e3b98792a6f3024c1358244a5cb4b94061537783a207d29bac6fb01854dce0758e9ca6e303fc72e536f9e260c2c796535f812e4d929adc09704d2091a35fc13f0d7d3d5e0e78af69ce73aec7394e9382063a1e0a18a729c730c2c0b54e2f80ca039404e807918971ba437949e3820604ba3ffc30b04751e9e26b815c8ec701bc196475183524ae230ec6490c7a0c0439c8e2f0456187417b81a90ec619f61118ef08c3b0c0411489e30e7238bc9ad8f5700e61874115934b03f618d432285990cca195404a868d00de175c3a8867d095e0574083803706d630b46428e9316a51d463fe87ff101e20043a887a70ef238e419b83570d2e0c7462b8b2f185a0b4416b83770c5e044c625815d0a3e12bc23a4e3998364cec5a1474d8c121d32717c2290e72396c743809506020b6403286a50c9218f430e8f571d3204ec075819726be0bdc9b2827d02f638e401e80ff1c5e04ba9afc6a503520cbc150829b04ed3a1e1148739060201cc9af861d1d0e4dbc17481a9065e3b1c14d821f1d9d4dbe324863d05ee4da41158ecea6d31a943518299057e03240799367a4aa041c0c8535f8e720c049a581f526b7192431e8031039e4a6c17b535785660cea9a5c6a50d464cc602e805903214a3e18e83369eaf1ce418080730c3a3d5c74382f917313d5e4f183010c3a1ce40398e8705f21a346628c751d270c747ab4da38c8a18d42cd49e386021ce4039861d1d0e31dc5cd82f91b4e192431e8e9305ee0b1432d89e30d2e35f404a86350c8a4cc416887590efe1ebc2eb85cd0ba6341c6d18d9d0416166c2cc835700c20ddc1b58d63006e114c28f8107251e11d2998cb9b0c6a19149af528f895e05727abc2c526420c3c112933e9d271a3418b82e903524c84197822504360a6c7784e878c9218f40ad932905e13956997860c9c6320743b2c80f0ec938be38688070dca175c03c4a7380ca03ac0cb81b9025e28d6969872a8d7f052472b461d8e720c047179367146a187419b822526d2283a30ec69714d228a454186a30d1a1a843bb87790efa203c400877f0eca1ffc411830f0c3a189435f853d26b614fc5408a730cfa12bc2b74e2f80e6025435286350d2e1924322863d1d7639cc1158e550292050c717934b1c62398272ac0731d7639cc04a86a50c6a1a5c32486450c7a3a8c72b813f1c6a4ca4718c17b020e0bdc0bc829901923d5c15f827d039e01740fd812d090e166239cc3010e723a0c7498e791c62371410f8e871cfe0ba47448e5502864d9a718ce93251e4cc47184e93a51e38c439c8e831d2608ac6e24e9382a63a1a39cd28f1c6218f4323873900da014407b808300fe0554748c3c7095136ce31e864726ad1ce66e287391d263a446d98e549d273a4c032830105b20a6c73c832f26de03ac0c98e55028601e437288070e1a04da749c739251e38c403b8e9105360cbc0d68e931d0e055c9ad83049d234a3c71883010c9218f4744936702ae0bc239cce91077e1ce29b7c03b007e38249b6ce7d25e703cc13982be8e7301949478e3106020b6431a863d0d4208a411186831d0e39f473f805d039e0ba418281f51caa3a2409d824b04e609a49798e791c123a0495d80eb00760a3403c86e5100e1c3439c812f002208f29b5d3510ef14da63468a83145228d418e9320a6cf2a0c514831d14694a3e089928ea6cb075c14f8248a6c739fc10f8e82a6c30ec4745535982b2129a36bc73f002e1f1436b53538532083a9a0c69f0ffa203c40652fb83724b06951872aa4e708ac730526f8c7a191c25651df809e064275dcebb1cae053c6e04ebb828e05146e64e739ce63aec0a18df6a3a718f432384a69b67050c73c4bc384563a0a564c0c901aa4b02484c6131ced1eee1d184ac86030c0499e9342865b0a6492b4301865a0cac7338e891e820c0472487bb26b228a23ddc697121a3d041808e490f7605e400e89090d4a1a8c31a864715923d8c2468c4b08e63d640c8815d01e2474a564cf4109b20bf24eec5d718591eee34b8c5718ee191c0d58f651d5614fc09e91df18c2134c51443018d2e) (q (ReplayFast.packedGroup 6 0x1b247b3830b1d864e4c73b4f538c26072a484c3f51e3d0f8643a8f52839b21d473241cb863e000c0c980dd01b601941158e8303963cb40d680091d46398479d860d1d8e050c08185a11e660edc20f813123ee0e6a0e5c31f0456000c06e80db0d4a1a8c0e586cd1e7a3b1c799841926963cd20e5c31f26be08ac789828d00063a0c1858db12576064c06e80db00ca1a5c34680c30df6202438f873b0f2e242479991fd1e6a00547638f3d0bc631dc62b8241047e0f9435a84f709fe07340e585f9237d0056146830b002600540b883e104812426001831f26be4aec1158f13051a064c03280c30dfa1fe43c680dd019e1a5c1db8909072e0cf41a1937e9213037406d85a10b4624229c9c1431ca14d8636d839a85bf0cf41a3936107290b6e16f82db237d4e468fe8f84a71f0904008816aa593040c3fc92c8a717050c4f152e1a5c23dfc20c8f86a6e71be40615371a52a3d7a9b6c33506162a829a5d29503194cd69c382871e314c0607686131d454bf634b841b083e3d7c97bd1fd1eb54b5696a8293052a3bea96acf1105223d9a960d35b043639f2951c5e318ad0c7e18f82231cb94a3634b841d08424e4293dc24b048949ce2f18f189dcb06b475547f5901e1fd43184e938e6a1f1438a8138863f088c18f8e9c97771a5c9c983190642316a2ffc697177632bc1918c12863f3b94942831f1dca17fc97b8e868bff4a140d6814301d6000c0c980dd01b6019410f8e930c3a086c7418e7d26b617fc7404ee584463b9277fc30b06493b9677d8ee51c2a000c73f81430326036c06780651ca20c2c776824926f207449958ef09dcb000c73f808d063e050c075819301b6033c03281b91ca21cb418587eb1dda1bd41228ed984963952728c103011a3b3a18fc31f1db2000c16c832b05ba3a24081814301d6064c0328e51258206ea728c6a50d46000c0c682d906560b747448103035e050c0c980dd019201942ab81310e1a201c3728e5107563bfc7b184991eb60ec47724eff8756155c06e80c907763b9622784111eb1394635286a30006063416c832b05ba3a240d7853d028603ac0328079007e087c72893889db30c7c16c832b0286000c0c980651cfe3bec046810306323b3e0b58ecba5461c8272ac03b013929ce793935b1dd124263068f3c863f000c35286a3031a0c7c539808d0d4a1a8c001818d00ca050c0c98a7313c6086c10f87110ff21c8408180db121205b40b584fd1ca23b3c79d822f035a4dba728c0db26f24bcc7728ecb035a4e1476a4a738006036c10f821b1ca124260a1819300ca24243f58713026d24260a180eb0dd629cc4844e51a6da3a0a539c6a50d46000c0c69295007e036c770821f14e5242635286a3000606340c580db00ca01cc03c821f043624247708a73a5e63cd2484c05701ba033c34b91fd07e20fd42068ed9015a499218fc6a50d46000c0c6814301d6064c0328e7f011a040c4f187130e221fac3fc86ff0e4205ac0b6831f252a3c1a18fc08d0326192431e84fd1e1a06b417b8efb267a0c6c1ef80c28007064c06e80db019e1a5c0d481ab0446242418f800326e63bec7868e9d273e3bfc77693370492092c01a83f51e0e024453983351de24e3c9bc87eb1c2a1bd404e4a7382864e7c9b981b914e61cb49b887eb1c7a1bd40bd8e35813a3852001c1ab0352037406d80cf0d4a1a5c9af8e510d7e000c20d8423083e49ec989860d0b6a3acc7ad8f770c260fc47109295080e09ec79984411ed60cd412783bd15691afe34b863d0c8e023c048928d1e3d000e9af81ab0352064c03280031e323a840758e350d7e030a71ad35f01ba036c31e8647052a395479346bf92124d7c750814325f9000e48481a90326019493980030d7e050c7558e35051a00ec06186f9100e1bbc04e824b04a64d2c74c4003a4e60c7c48481a9032601949808003266a04bc14692d4a4e701cc07592f501ca49cc751530180e64c049cc81a926024e1c0c9806525fa030a9c3c28d05063cb2980c1ab0352064c06e80db00ca18f4323930124e64bf4061828d051e39547b352fd863e24240c9806525fa1bf271ace0d02f638d2939c1650c3a03ac706929524e63ada980d35f01364c0412593872697073c9a581f4a603039418f89090326019404e86f325fb1fe438881369ca34d7c18f8909035606a40c980c901b601947b28ebf1e4a03ac0a1808f051a4bf406186f90dfa201c3fc86ef0e4e1c44980812f066a000c07f8f3b1ca20afc0bd824b013a38a297ed35f03563c9404789091d7e050c06e80cf0d2e495c7c291fd07ea3dec1a384211ee63e3402083b1252a38a43098e2f049e3cea92bc0dd01b6106420e8f7b1f1a3b1e2da860c863f0c7c0d582d904463c349c582291dc91bc62f18f84863f242411181a90326037406d80cf00ca1a5c92b93731df63a740a192fd273e3bfc77693370492092c01a81d107ea3b1c7838091063e2024378809d1c2a4de41128ef0863f1bec39480c3063e06e277fc22325fa06a477d937302ca18740c98065011e0a3406186fd0ff21e3477f8f070bc63c4411586131de14e7e01d803d1c2a05ec71e539d80ca01041de80789dff088c97e80dd019e019434b91fd07ea3c0c19e8347072a0ec477f52fd8d2e4bf292bc90901ba036c067869726be495c05f841b0846107c93d93130c1a16d47bb8eb307e2) (ReplayFast.packedGroup 6 0x4db2728c697013239441f84ecb8d4a025c122824901c2074475749e380260e5211dc23b13c6035c1548ecb1ec9278e00189e3065e3d924f1c30b1d963c940138023049108ee0b3808d00ca08ec78b8281053a0aa415189e31e324bf479680e50076093c972809c9e2f10ac00186971e2e02641f883f5088e3d1e01480e09e2f184c27e890984563cd211dc4fd0d2e0c2c11d8027004600a406b80d904922422765c0030d4a0c2c79280970546091412481d108563b2a728c44701c108ee27e80030d4a0c2c728823b012e0a8c122824903a23a9c7bb84271d9703843098eaf81ea09fa753c0970546092401a869708620fd2728c30b083e0e4427e808d00ca1a5c21581cd1e3e3a8436b809907e203ac01d83f725ce0c7e143831e839b10ac322863d012e4d9415181cb8b7e1832001c003039603b407281cd1d06382494a8613275938e676386131e65387694a8e2893c73d9470e84fd26e11b5e7928e1709fa0f6e94a8f1e863f184c78941cd839603ac18f81cd10ea3a9a0e6c1cb01d6039470692951d6e0c7c9af8ea1039a3b0c2f186971d561b5c185834118ae3abc1ed841118791b5e0e580eb01ca383494a8eb7063e4d7c75081cd1d86178c0768ea3016e000c95d8eab0616395c08186d71d32073c13992a88daf019401f81c50dae09020e6c1cb01d64c020e5c31f0006037406d8697039a072c74691fd1d8e4eb22a4c30b02e1072e4f181cd00060c7c9af92bb0326037406d80650d2e072c0d692c30a9238e48fe8e511e2e1c7c40486fb01864e4c99c830b18b6315c76586011d853c5e0b6816f02060c2c7334e5181b6037418f81cd035a4b0c001935f2576064c03292791ca2030a772c01507d1152606d80dd063e072c7638e3883970c7c9af81cb1ea6036c06e81cd25861b2414788751e2d072e7a9831f0396073477289e300064d7c95d819300ca030c2a488750d92000c18f935f2576064c03280c30df620243cb89e30d2e4a147a391fd276a004c08183e91cdd4ed67538003063e4d7c95d819300ca030c37e87f90e224ee27a3c1cd1e8d4a1618f935f1e2d152637d88090f2e1c7c95d819301ba032434b816f02da004c2a4830b1eb63d9c8fe83e91ebd152637f87eb0f861bec40487971e323c749898ea11e4a3c9c1f186b907ee15242ab855b1e460f1422746f18d721bc2381c703018539ae73a84fd1cdd278e0e6831f0326037406d869713c606b49618e6b26fe38e48fe8ec726720c2c9c98ecb25094e4e73b841d1cdd3b2e03293929c7306b40e68003063e4d7c95d819300ca3acc7368e390206050c765537fa6be3c747639278a5874b0c146828f1eb63b1c7b352c3a6be3c6478e8ec7272939ae4f181ad039a000c18f935f2576064c06e80db00ca1a5c06186fb10121c7c39d8e3923fa3b1c7288e6b02d600440818241258639da735c9e31ca21bf43fc8711035a064c0b4830b1cd63aaa728c6fd0ff21c4437c88070e4e06b418f935f1ca23c6271cce6d1e3a3d6c0818e38a50b4a347615279a62610747934f1ba72a4ef24f1c1cd0396000c18f935f2576064c032823b1dca06bc78d86c9051e030c37e87f90e2249e473a89e31d7d49e618f935f039a08ec00181af1e361b2414781cb1dca4aec0c9869709fa4a148fe8eb724f239ba942c1cd00060c7c9af92bb03263acc736927982864a8278dc31f000606bc43a81cd01ba036c7638f469dcb1a5c30993971ef6495c9c84e5b8d2e49e211dd31309fa3c920e6c003063e4d7c95d819300ca3d4c9bf81cd1d2a3a049da828f0185073611d8f53063e4d7c34b81cd1cb6315c9d281ad1e323d9c9dd85e31ebd396e0e6823b0326019472d81ad1dca4e4c7334e5ba6fe3d4c001831f26be4aec0c98065035e1b2472d80c3051e3c6c0818e5e839b08ec9bf8f5300060c7c9af92bb0326019494281cd01864efc9d241cd8476000c18f935f2576064c37d88090e3e05b408181cd1ccd4a1611d937f1ea6000c18f935f2576064c0328169250a030c78d93bf835a4ef678c828f1ecd3c6e18f935f0006064c06e80cf00ca1a5c0d786c9051e3a8472f8f2509fa4e8c78f871307ea1fac19e83470f1e0e541d88f1aa50b08ec0c986fd0ff21c4472d81ad1dca39ae9d18e669cb71bf43fc8711063e000c0c98065035e21d47538e5b13c7050c94289e29cb74dfc18f80dd01b6035406786971cea13f473783f51cb60d1c73553bb80060c7c9af92bb26fe064c032823b1ea63d9c78c828f0186037406d80d5019e1a5c1fa8e5b068e3d629dcd3a31cc94ede35c854aa76b4dfc7a9831f0006037406d80d5019e1a5c9d683f51cb60d1c74553b387ee0fc29d8c13f02614e8e0328143026108ee001831f26be4aec9bf819300ca3d4c9ca80c30dfa1fe438886f9100e1c9c11d8e519ca23a8211dcf5327464eb4001831f26be4aec9bf819300ca4e5406186fb10121cec18593b30476092c9d853b39ea60c7c1c880db01aa0704322863d0b7208429d8c1cb275f032406d82bea75b0c7c9af8003275718749d4d3271d290fa62f183e89ca3000c18f935f1d02064c0328e5f0286278c728831903714e561469394a7474a549d153a78a7a4e961c8926e9cb71bf43fc878d067a00d403283b11cb60e5a9d1c00327431a94351818ca7330b64107537f9ea60c7c9af8003032601942108e951e4e)))) (q (q (ReplayFast.packedGroup 6 0xf7c2218c3ca78b0cd460d53c38c8a18f414e860d1c6a16fa7b3c391083224249704015807e0a340cf823b011a019406186fb0dfa20243fc871f0e761c4400a8f67271e3ddc7378103093204c40a38f829ecf005401f828d011a067c03280c30dfa1fe4388823b1ece4f1c9e182a71d8e4f141158f32a78f01947bf8e770932040c09881471f154f1614c82ad1c714f0e11d803f051a02340cf806501861bf43fc871104464eea120c19f011a09027b3c433086e3dfa00ac03f051a02340cf806501861bf43fc878d0df6202439d871f061608ec0018697002a4e3c9de855527823d9c1ca53c1876a159c7c14f678e3e3d9a9dec42904753d9e0468f66a71f0c2c146819f011a178c9c74f67802605aa00ad3bd278600fc146808d033e019406186fd0ff21e3437d88090e761c7c11d80030d2e00549e080df054e3d9c2aa53bda77a4db401f828d011a067c03280c30dfa1fe43c686fb10121cec38f8015076e0e529ded3bd05324f049e1c9091f0d4f0601f828d011a067c03280c30dfa1fe43c686fb10121cec38f823b002a3c5a9dec3910476191431e93bd1f0e10dc9dfc29d03954ef601f828d011a067c03280c30dfa1fe43c686fb10121cec38f823b00061a5c00a84291e2e155414e8f67872a159c791c3b51f153c5e00180650d2e10a42aa8395073a0ed42d0860d0ace3e2a01fc03f1c53059435286a3269500fe11d8003039a38a401f842125c2107493c8071012e4d9497f821f1e6a0a5c71a403f9c520a540cf823b011a019406186fd0ff21e34388803f26be3c7c6da8e879e3a397c08184990262051c7914db5a6be0d0c214800300ca1a5c2aa8395076a3c5a01fce29052a067c11d8e87007e3d9c11d819f052a023403280c30dfa1fe43888db5277701947818e5d0206126409881471e1536d614a806501861bf43fc8711062e36d424c821f276701949c48f391cc2051c09b4f67852a067c9b6808d00ca030c37e87f90f1a000c34b83431caa3bc47b380df0aaa0e541da8f6b8ace3c2a7b3c097049207449954e558686019406186fd0ff21e347b5403f812e0a5c9ad9379048a092c01f4e358866384607d80e0807f023403280c30df2201c3778e11007e086c71a4e118df2201c377808d1caa3842743c295011a067c7b34e298476073418b86490c7a3c9c7c3809726ca3c4471483df05ee39dc99e810305ba3a1c7614e299e4e025c9b28f11062e4b540cf808d048239da539c4290ace155218fcf27012e4d94788821b14e507360cf808d00ca10dc9d9935f054e3b1c78e81cd1c521e343fc86fd063e030a9d9c003086e184c76593ac839b0c9c0e68f1c864f0e4420c8326a5fb0a1c1488ef09ee710dc0cf808d1d963d9e77682411cbd3b2e1518eca9c531a5c00184370aaa01947148343073a0e542d083b50c1a0a8c78bc5671e4538a61c88327839a3c7a120c10305ba1b6211dc23b064e090497e8e1d1eca0f869d983e09c3b3874046819f1c5138760728e1c9c533e34147869723fa3dec210809900ca030c37c88070dde3d9c79d9295084a3c5c7144f678d2e47f47b98f8d1ef61084147806501861bf43fc878d1ece3e347bd842100ca3c342d4839aa5fb0c9c1208f2501324d9478693bb25f93dce34b91fd1ef60ec48e58f72a777000c14b85e084830c9c12080eb1d7d31be2d18c6ea77316a46375379852e4de2120c3271f0a09047b293b907c30f8478653b9864e4ece97e8ed980064ae2120c23b064e3e3420e808d00ca067c14a80c30df6202438f873b04824d7c79285e306164e3a120c23b064e3e3420e808d033e019414a80c30df6202439d8f0d1db23c942f1830b038e090276cc3271e1a08ec7c6841d011a067c032829501863b6497ec21f1e753dae2d4839c9db3025c37c88070dde0c9c046829726f2091476c8e289e2f093c78b4f6780063d1e14c85e09e2f4ecc27a4db5843e3cca303c2d90665178604c8697084a03ec7a383f4864f1a5c19391fd24dd176e3648f6689f710941fa44f580760282193c4fd1e2e0c9c7af82a505364db2193c4fd0c0e3c7c78b828104763e1c6da84f509f64e5c0d0808d00ca1a3418586b918ee176c2f08f6b05323cd407680c30dfe1fac3b7832705b639aa7b5c23b09fa3e1c35c86071e3e0c2c7838f6b05ba39aa7b5c3170c9218f417b8bb28c0f08ec9cb808d03423c5c140806509fa0a5c79a80ed01a24d947838f8705423d7c35c85a501861c043e287ed0c0d3c5e11d84fd1f0e4e5c0d0808d0006019478b8f1f051e4bf49548f5f06660b649dc80c30dfa1fe43888f6aa5533c7c18586b91232245407080fb25514bf611d84fd1f0e3c5c78f828f272e0684046806525fa030c9dcc0eb1d6d4dc62138f770e9a168c63952fd847613f478b8f1f0342000c03286fd0ff21c4497e8f5f06660b647b552fd8e021f143f68f87051e4e5c35c84271eee3e1c2d186069e2f13f478b4f6b9cd64e2c75b4f17812e4d941248f0703a2086c7704e51813210c434b8e50847708ec309822b1e7508ee78b80df01a213f411d869726e247f41f884070886110497e83b7077a3daa9dac0ed01ca38629d6cf13043e3bb29b8c2a7053a4db679a9301843e3c1a97ecc310a7e309a728c3f500523942484c61312113b2e04b8249004e3b2a954cf351e3e1a9407a8eb7250b389413d8f53849e) (q (ReplayFast.packedGroup 6 0x1a5c7968ef11e7a3cec35c85a91af11cc60468065010a4e1c06186fd0ff21e3437d88090e3e08bc00a936f13c50c7e79685491e79021600a80030d2e0ab4042806f26be0a6418f84170e624dfc71c89a50bb603ec07089a90c0226824d2d397002a000c34b89a506160f5c47c8e348e630a641c885e10c264b8218fd3d5010a0a649af806f02ca000c35286a3063e2bd419982d90e6203ec9eb4731811a01941f083f1051e030c37e87f90e22109c3984af5863e021414c935f00de0ab400a808d000601946128e392586030c37e87f90e2208ec57a8c551ae908ee2ed80fb0bc208ec0704c558d2e31526bac6971e4e3c6435c80fb13520382612c42908560f841f8870d0a922692386c4271eb5152634b830b0d72316a1f8c42b084e3dfa1f0c4271e390c7e0018391063e0fc49d393d107c10fc618f93a708520f8218fc08505324d7c00a808d0006019434b83f10c263c6c06186fb0dfa20243fc87970f1a309418f8549133215547a3870d27820d0c1f48f16863f0234032808526be0a641f886131e36030c037801500061a5c18f8c55861623e470843f1810a4d7c046806507e210ac78d80c318aa10a47b24c558df620243cb842b010a4d7c214899887e3021414c935f002a0234001806508563c6c06186fb10121e5c1f88c259e32176c2f083e91ebd08ee11d8f5e95eb0a649af806f002a000c34b89a5278e3d1c57a830b18ae23e42f18e351eed2bd60328e86934b1a5c7bd8f251f1a47f418592a31f09152637e87f90f1a1bec40487970e3e02149af8015011a000c03289991e8e0e5438680130a91266600a808d1f1a3c9470e83e91f091cc6736938b1d650fa61a183e88e1b1bf43fc878d26be36d478f43f1811a019406186fb10121c7c00a8e21063f1bfc3f587c3002a4edc18f41bf833e06847b240859db200540018697010a03ec1f884170c264ce40df92f687e3021404680651d56065430992d501861bf43fc8e670e224f7211dc697012e49cc4d041bf8bb63bec34b86450c7a0e442d485c3133226746ba8c5501c20a5c78c82bb046e2bd2042c01500061a5c324863d033e021420b81bf0aaa184c2ab823b07ae47f424c82f727262eec1f892ff05ba2fd43008bf087e301cc9e38f8b0e1a3aec761880727c10f5e0b286a50d464d2c970423b8d2e105c0018555002a05941c8842125c202641f885e12396159c21f829707ae4e0461241bf882e1a5c30993971f1a108420e939127bd02160cf808d00ca08ec214861325aa030c37e87f90f1a1c440428f6b277608ec214819f011a019400180150c264b5406186f9100e1c9c34b85550aae01cc324863d0482159c17b8e571ce62eec0df46f1829e06ea042c6970006155403293c70ace3c8c042423b802a000c34b823b0c261bc47868f110d7203ec62d89a513520384185937a8de3067c04680650476184c96a80c30dfe1fac3e180150d2e3d8c8fe8edd0e620c2c62b86f118b51cc603880030e62067c00a93b69ec7005400186970c8a18f42e193df1ec616a44cc8c551af20c2c35c8731a7b23c9211dc42b25aa1cc4213823a8e63067c046806501861bfc3f587c3002a191431e83910b864c7c0cf808d00ca030c37e87f90e62037c06980150d2e3b742d48c551af20c2c19186b91e4a4b6c1044edd833e023403280c30df6202438f80151db94fa63c593e790121e5a9f2c097052e03829f1c09907e1278e4f18170a7bf1a5c7bd8f7f0d72316c4d2830b1e3a4f6614b8097048a4ef615e80e0a63f3c349db8f109ec71bec404871f033e00540468edd863e3886185816e8477005434b8f7b1e063dfc35c8c5b06163c749ad821b1db902161c8839507360cf41a193c325de3e1a00ac003002a021407580ed1d564ae4751408580060214963823a810b05949de85fb1ec64f64710931f010a4f7c10f86cca7c31c9c0df53df811a019406186fd0ff21c4410f8ea31cc24f7608193a2a7b33b647b153d781c2024c0c64f63a77a17ec9eb80150d2e3d6c7b191fd26714ef600a823b0bb64a761548003065d08ee11d8015277a1a5c00185550aae01cc9ec8eab1d760654733810327464a743864f63a5aa4f5c11d8015011a01947ad84991cce3d8c081819d028e4a9a9edc0c30df21bf440387f90dca1e3403c80050729072e1c881caa7b3159c7b141cb8c8a18f40e553d7872208ec00193bd27a14f560b2931ea7a703ec9df53d18d2e15549e7c63d0c8e4f362b384a89ed710841c88697000615540328f6b067a0d0c9e192ef27820e6a9e1c697252b02641fa4f6b88421a5c001855500ca0e541ce83b50b523daa710c28905263bc2706c5fd1875005611d80030c9218f418b801501c603ac07680e51d463dc41858e0d01264a5421493bf1c423adc7598e9d00e24f0c17b8e571d864f2e16e938f8bc62eba94ac01501d60394706809301da3a8c7b8830b01c6000c9de93bf252a4e3a9dfc06f053203829c7c3910c8a18f47b385c31d6e3b0c74e85e327713dc675093791c193d9e322863d277d00fe38f873b271d005601f80149d9f0a9c72843d7876a0ec47b8403f81321a5c11d842f07e2059435286a30816063200ac03f0616067c11d808d00ca00547b383d71eee12647378f830206051c76753c98e221fe4390816a9d8f0a9c76343d7847600fc00a86970006105c2aa830b07ae) (ReplayFast.packedGroup 6 0x1b3637e87f90e2201945dd41ff94e6021418f86cd260207fa366c1cb25aa021427d8713045e2424193841d0d99242699b824b01221a5c04a800302f2041c07e89e300ca030c37c86fd100e1fe437787111212087c9cf809d1c2a09b4995490980ca398472189091de11c4e4d4926c863f072c04280150c3a0c7c9af89e3134a4e5438949a1866a06e2389c3e10d2e02540018179020e03f41c892e1002a187403287130122030c37e87f90e221c7c4d085e317774ec472949a180ca1e669d88e3e8e3f268473b471380ca3c7c7378e4d011e04fc95344f99e6a3c4c2f18f3c863f29cc04281cb25aa13e434b8095000605e408380fd006218f44f183910c8e0c7c9d293cd0aa90c7e06f8249063d13e61c892e1002a3a547478e7f0bc2024400a8e8301da39520e5c01500061a5c21581cb0e2601bc1538ec71d1a02540bc80e1020e13e2389ca73010a10ac27d80950006278c34b8179004a041c38f82a301fa4bf403282231dda397471e8f07011e04fc09887130fd61bfc3cc80c295eb0b7409c47998c9218f417b80150c3a0f7c2ff471f8006038427cc6a50d461e62279c4f909e646fa0e5c42b00061a9435186970e3e02540bc8025020e072c15380e10f3303d40c841cb88561c7c539808513c6072c151879926d929ce0d181991cad278e07580ed1d451e661a1841901224bf434b8095000605e408380fd00ca030c37d86fd10121fe43658711275a1e6472e93b11c791e6634b8095000605e408380fd00ca071c00b803d043e390a38fc085002a2f0a2f0c1991cf113ee00a936287e34e1c99a8f12826b0d0c9564085802a187400186970c26021474485db012a05e401981350bc60f6627d8f5e826b02141ec82971e3102163098003010a04d49af829907e2178209ac085002a000c34b871f026a02648fe83f51d1a00cc0bc41358e3e184c96a8085002a187400180650d2e1e6404a817907e203f4083829724da278c2f18f071cde39340e382dd027e04d438987eb0e66169410449e39e3e397c0d189a98d2e02540018179020e03f400a861d00ca024420e85e31dda38fc72f813f05ba04bc38987eb0dfe030c0758ea08f3300540018e8d07c201c49ec471f810a1a5c00193a50aaa0e449e743f18d4a1a8c34b871e87c300549d54085802a187400180df010a4d7c3cc83e107e11e6606f80d90c264d7c2f0869701a6000c0bc80310422191431e83910b7119f604786d88bc3005430e80031d2a17849934085802a10a406f80d30c3a000c34b808507e219f40bc803104920f861f085e30bc2109c7bb467d884e3a32042c0df0006178400a80850c264b5406f80d30c3a000c34b86490c7a26a40bc82f7006203f40838249063e03ac3cc867d1d851e6631e86450722170c79288f50f3126a600a861d1d2a39fc9609326863f105c00a861d00ca0c7c04780c30dfa1fe438889a90bc63c1c73789091c9926a60328e771ca62424788431f882e037c069806500e60c7c7768e5f01220b7406192d1261926960d18e771cde26862f18e5e92130b7498548f59e4e16a477647999e4e3bb472f86b905ba3012398c2911dd91c7e04a8179004a041c07080f303211c363c486e487b3005400186971d123c6411dc09504750c7e00a80030d2e3a3c78f823ba52e05e2042c1a3034e39d203acf1f26b63b8200ac08501d603b47518ed9010a03b40758ea3011a005404280b907b20c7c39885db00061c7c14c806f04761c342f08f5f07d21e643fc878d0686019403a83948e630f641858003002a0214071871f0d2e23e49df8427085249ba38fc9a104463bea33ec5e31d6d0f6604280ed07b24ed4789809326ca19f21ecc08501ca03ac7b8431f810a03b4071801500061a5c21586130e624ed47968093061623d407082a70cf9073695b878a810b021418f81cd07b21b240048327043e4bfa1ecd29d03990f5e154832e839b0c7c04280150d2e07341ec832707ae0c2c62b8c5b0c023b0c19a8c1287af0c7c1ec8697267247f41eb43d9839a0c7c20b80030e3e01bc76382a71ca20f647ad84191ebd0f6620b80031ca2005434b830b1212315c47c83d901c2111c61a471f934a268438f49a5863e105c0428003134a0a9c71c8e5108323cd24d2c0851e5a268600a89998c9218f43cbc2f70bff2eec2ff41cd863e021400a86970c9218f40e683270d9a108420e9279012e4d941eb928d23fa0bdc7af873b866a17fa366cf27012e4d9494f43278d9a3cf20e6c31f010a000c39d8f19064e4c4c1ea841b039a3c92193ce29064d1cee20b8eca8e633b2c789431f84560c7a0b7c08d02dd1c7e10f8efa863f021418f871f001219f238fc31f010a10ac154871f1c7219f238fc003055210ac30683330c8a18f41c885bf05d23caa18fc085002a02340328f2d033e26a479e829501861bec37e86ff10121fe43f5871f0e761e5c38887c3063e3ccc0ff873126be3b9478947319e5a3cf40cf80151de226949db8f3a863f0214796819f011a01944d48f3d052a030c37e87f90f1a1bec4048797002a000c34b89a126be3c4c398831f076a26645398f3893433cf44d084291ed526a60428f2d033e10ac4d4935f054e38e478983b70e6126a6042842b1e5a067c00a808d0006019497e80c30df6202438f8ecb26de05ba0ffc69703fd269624c93b293430e4431e86450b86))) (q (ReplayFast.packedGroup 6 0xa8c12481d1004e007c322863d0e72032406e860d026622f446f41338b420704013801f25fa067c00186450c7a377c7788e61271201a408182090b7e1cd41e387c501021c5409d81328e731a9404b82a3048a09240e8827f004e1e5c39c88df80064c246eb47978006377c39cc0f126590f861f080dd01b6183406480d500ea1924322863d05ee4e8439c830b0f2e013c45ec5bf0f330f1c04147978006375c6ef8dcd1b820cd416e8b9e8e733c4c1108eec8e631a9413d80031bb61cc46ef43e180ea0f8478f830b000637cc0368f350d2e3adc19a843f01e2013c39c84370aaa1124041413180da04c239cc6971826307c0018df300da1a8c3508f850a7e3054098856e887f3c7c79a86a525090f86215807525fa067c046869707c23bb47788e9d06160cd407788df1836304c1ef84fd01863c3437c8555100e155c39381bc87c301d421592fd0d2e01a41f08555274203d439c830b117a23d40278999087e1e5c48482b70f3124261208e56887f01b419a8c1b07ba303c21f808291eb000c34b8dcd25ea0cd460d8c1307be09046e048bd80ea01a41f092fd08561a5c2aa873906163a8c4cc87970e761e640d993851cc11e6660d83dd0886303a3cbc6490c7a0f7c60d82f726791cee1208e608e731a5c21585550aae4bf47898ea1066a03bc4cc873918360f7c7b94739833e0234324863d037a1cb43f586ff01860f7c17b8c088e63000c6e68f531b71187637f80c287c301a403a92fd033e02349d083e106161bec4cc84fd1d7e0cd40778c1b07be030c37f87eb0ede187477f46fb8c9218f479d86d789fa1e5a1f0c09b0c9218f47898ea10dae0c7e17b873a8263134c2678080810b04040b54075810a033c06d819300ea3a247478e7f012201a4148861303963a549ad9379048a092420e8e7d1c12092c00f804502620f640738e788263000c6e283fb23aa3a2a03ac075010a0c7c06484fa80eb192431e861302623c1c17b8e6f05ba01d47c386450c7a0c2c5d98baf0bfa16ec5d641318d4a1a8c37d80850c9218f417b8613063e032406a813107c11c4e2f192ae8d9b000c35286a31bfe476c6fd85490df6376a03ac21d00e90fd634b8baf174e0f745d1431f810a0c7c0018de70d4a1a8c7a0818b02a62b2218fc63d010a03747b386450b86192418f8f071f0e4bbc366431f810a03747b3863d0d4a1a8c32482f70e261bec31e86450b860c7c1fa8f031dda0c2c2f18c6e8e2718f432285c30d4a1a8c7888e771efe0b742d38bad27021bee9bc818c8d9b0bdc73782dd175a301418e8bc087eb0b741fa830b1cbd0c7e18f86b586164e3a1f0c0031bb60c2c1f04085810a025c14b8249004e1ad4364c0fb084e038235ac085012e0a5c12480270bc249ba184c3090d6a46fa2f0c0fb09e710a407043d9a5ca0282042c08507b2178474443d9833e06747334085a576000c30981cb07b213cc0428de701ee13ee0018de700e204c61e392e301050216324863d05ee021418581311e0e39bc7c38069038e040c16e8bb3175e17f4749820882630c2c324863d05ee021434b84fb0262315c38f85e305ba3c42098c30b07c213ec30e84990d923c4472e8f0b007e019c08188090e1e04c40a28e9c8d9303dc038806905ba39dc9c9803f10121bec0618e57078e039c041804f1c0d187627e8e6b05ba3c3227dc30b117a2ebc38f8103279204e2279c63d0006191c2798de700da03dc7a092e300fe056425444f38c7a184c32285c307b2072c32482f7061613cc7838e6f1f0e4bbc16e8bac89e70f6430981cb0616192431e82f724de0f8421480f700da1a5c31e86470aaa12a426984cf010d0fd616e8e6d1cee1c7c9dc43e18006375c6e093cb1bfd0f6630981cb0c9218f417b80850006376c78c8f1f1dda397c793806d01ee0b7420e831f04820f1c75080e71c2e013c041431f9e4e36bc34b86450c7a1a3478e85c311ea2eb45f78c0518060c2427f84f70d6a177c2ec91be860f1adc18384f283974ea439c4085810a0a341458efa810b1cc478c401581be0cba001c085002a000c9634015802a02640018697063e05e401983f501be0f6200ac08500064b1c00a861d039602141ec82a1055213e436493ad0bc64c021ecc003065e021218fc4fb03973b64042c01500061a5c0e58e89012a05e401983d9002a072c7338e890d2e02540018179020e392409f80fd004a00c404289e30c3a02441118efb26be3c641f885e30bb60a9c16f81ff032e3aaa0ffc06503fe030a16fc41708323b1c7ad41ff80ca1bf43fc8711273204ba0e5c0850006072c18f935f07e23b3c539869723fa026400a80030c7a191c16f81ff1d190b7e34b91fd0132000c31e864703fe00540328e8325763a54076842101861bf43fc878d084a0b7c9e1431f810a072c34b91fd0132000c31e864709f607fe0bc803307ea10bc25641cb802a18740e581ff26be26940e581ff26be0f8434b8095000605e408380fd010a278c00a861d09f24e5418f806500e61b3472d8f771cde393478f813f011e1c4c06193970c023e149468499066a057451c471380ca4a92366c1cb03fe4d7c1f08697012a000c0bc810701fa02144f180150c3a13e49ca806500e6024438f86cd01864b8420d841d07be394c7c6813f09323b0c0ae833514611b3600a861d26be1c7c03286fd0ff21c4436685e30f31) (q (ReplayFast.packedGroup 6 0xa649af806f007e000c6f98dcd1b82376c048819900ce0a343098dff083a178c27f8dfb0d724da4663824b0c0a1fa43f687ef0ff21f143b987110e021d04061823d0366004409744ff812a06ac2f044f78006378a1f0c0031be6376c2f186131bfd01d601f80751ebe000c6f3859901ee01b435286a300fe0f849bc819102a63d021f0c1650c9218f417b83011e32178c30985da85b713dc2ff4075807e192431e82f700ea166407b806d02ca0c0435286a3010601fc16d93790322054c2ff844109fd0b6e01f86490c7a0bdc30983e100ea03dc036859901060594180844105b5166602885de85b70b6c7a543e180ea03dc1f0815302b216642efc6a50d46477a2ccc06d0f2d1526748808285b717fc38f83dd05b60b7477685e31e2113fe7a584f787ba399416d82dd1df10b6e16d8bb6887f1a0c17e43e181ee01b435286a300fe4a2c02881908397019c0348e5c80eb0594180809500061a5c6eb8df31b9a370403482910122066416e86131bfe10742f18ddb266e4d6c9bc82970492092c6e88db90062039c02283d924aa0f740d58bf50d7237ea01fc07526be00fc74781cb07ea3a3420c834307c24d7c95d8e891cf206641fa8e8d00d63a041468e8301de030c37e87f90f1a0a9c037843f039e38ac108443f9d06089c73e43e1807e01d49af861303950b7e1e485b8816700d41c6403f80ea4d7c95d803f01663d7c9788f2d1d5603bc0ca80031bce4d7c1f882a707ea0b7c7ad806b0686030c37e87f90f1a10ac30685a1072e0ebc9318f5881671a8401f807526be000c0598df31d6e10fc30b804f00de0fd427b40b3807e01d403780b301f24b8c3cc8075007e02cc97180f900de0f8227dc1cf03f513de07c83e18c7a191c27d40b3a6be000c34b8ddb1bbe3734398830b07c20cd41fa8c1b182637bc1ee8c0f0882104460683af1bd500fe03a935f00de000c31a86450c7a0a640598613007e379c7af8f190bb6178c27b8f5b0b7208442d1801f039e475476a859b1eb2164c6ca403f8c2602cc03a829926be01bc00186350c8a18f401f8df31e3e3e1c18584f71eee16e410885a3003e073c8ea8ee10b363db42c98c66807f184c0598075053201bc322863d0c8e00fc07b84f70b72084400f84fb810613e61e884a889ef10a407b86a3078e020c00d804f00aa38d420a854f089d0ae61d184a8807f4d7c78d829900de000c31a86451bfe376c20e85e3061600fc40487e7057237bc30185a10422475c0e78deb0b3237442c98c68857310742d18602837f49c494540b3800602cc6f380f709f64e947ad41bd81861bfc3f587c30a8d02ce03a829926be02cc7c28f1f061606f47c386b926e206bc95441bd8c7a191c1fa84ac816706fc03a829926be4aec30993950d9a03dc15f824b09fe13e405984f71f1a3afc79285e306160ae411f81bd05b21cf40d992c91ce913de14c806f0c7a191c27e81af09ee315421384ac89ff106c20e8f8c89f34d7c9ca81bf257613e47c68f250bc60c2c483931b047d13e69af9395037e4aec27e85ff05b206bc27b8549261e39da27bc29926be01bc9d28c251ae90fd621a8ec68263025c8de407580ea04c473f82211d050c2602a91cc826304c403a83091df50c9e151860c863f01b402980828613088479642db87ea0c745ef42b986161c4a099c4ff09ee46fa098c13300ea4bf40cf808d0c9218f409880cf01b60b6c7838f351f0e3adc034833501de0bdc737934305ba2e7c5e3830b0c023c7c93d82b885b704c406d80cf00ea04cc18f853d064e091439c826d05b63a7475182191d310b6e12586490c7a0bdc2ff84f709fe4bf40cf808d0d1a13e419a80ef26860f7c35a85df0bb21b5c6d68e5d05b60c2236bc06905711ad678882191dd113e6324863d05ee17fc27f8ef11b623cf49c48309267a470c27c80ad174513e618e80ad17bd0c262ff84f709fe1a341849342864f192431e82f725fa0c9c27c8e9d1d423b0c72b82dd0d6913e62ff819f011a0cd4077934307be1c7c03380c30dfe1fac3b784f90bc6090477644f9833e3c4479382dd1dfd0c9e27c936f255d0c7e03a831f0df506f634b8c13183613f42f18f8c826301d409992fd033e02340018697026237cc7838f351f0e3adc034833501de06f47c293a1013610a42aa927d0e5a1fac37f925f018506f60018df300da3adc0cf808d0d4a1a8c9cb80c30df2201c39392e3031a06f40dc80f10ab604ec8f48f82826301d409980030d2e0c9c18f93a10dae3734036804f01e210a42aa879900063734078804f0262492a184c5df0bb22e7c1848bc68daf4bf40cf808d0d2e0cd407786d71e224bfc214855524fa1cb43f586ff0186019c72e46d781de0cd40cf808d0d2e01a436b841d01861be44038727085249fa36bc06901de0cd40cf86970852155493e872b0ff21c4473b810315e90c7e03a813327421cec36b831f0e6a3c3236bc6490c7a1b5c75f431f81e2013c18f819f011a03bc03492fd083a030c37e87f90f1a1cd40368799083a01a496c8f7a863f192431e8f8d09fa0c7a39dc0030d2e37fc6e691db1bf60cd435c8cae864f4bf400186971bbe3bc4751832700da1cd479d873b009e03c4214855502621e5e3cc924a8e773864073873a8e73025c35292b104891cd6324863d0dad0f860018dff1bb637342f1830b278904ce03a83e1012e) (ReplayFast.packedGroup 6 0x1bfa17ac67905ed0bb6176864305e91fa601d809c8fcf040c09c41ff80de07fa3f2c1a125410f6604583d88fbf1a3c92c47d981ce4b9a252c4a5094d1f5e04787fe8d7f14f435f43e981220fa2120c29104811f4620d92ce8f9f1a3c97547c7811638ba3e2c65d23d51f0e32e91fa8367065c0d946c980e21b223dfc197274513d604584f48f6f1a5499047b58d2a4cca3d9c00323b51eb602e81f48bdb1a3c916407980ca01e22f5c6910bd517a634885ec8bcf1a442f445958d22179a282c6930a091406349850087cb195c2ca416b811a05aa050c08b0141029604580a4847b023c11e416d811a05b20b8c08d02e10e660358398872f01ac1cb409d811602721cec09107c90e560358394873701ac1ce420980d60e6a034c069041104e60338138826f019c09b412f80ce04ba1f1c09107c5027e045809e8147022c05142d58cb60b52169c65b05a50b5e32d82d688f3196423c447d8cb211f223dc65908f511de32c847685a3196c16846bb8d1e1aea186c6950619141e34985068a071a4c28147a38d2646ca189c69506250c4634a8310861f1a5418744758cb211d235ec68f0d791b0634786c0847f023c11f43078cba0c1a3d0c8010fed1d7e400875e8e37200438d479f90021f5a389c80f0e251d1640787448d9f1fe436747998ff21eca384c7f90e111e5640393728eff201c3ca477d8efe1df23b6c77f0ed91d663bf87588e971dfc3a547978fa21f3a3c6c7d10f7d1e1e3e887ac8f071f443d147738fe21f923b8c7f10f411dbe3f887d88c63206c318474990361f7a3a0c7730f8d1cf63b987b68e771dcc3c347398f8a1fb239ac7eb0f851cc63f587b48e5b1fac39646cb90121b2a38fc8090f051a7e40b869e8e3b205434f4713901a1a7a388c8130d3d1b4e408869e8c631fcc31840178da6005a367c6cf002d1b2e3658016864b0c2c0cf828d06491c0615082488dff040c0339282810b065404246fd81e2013c95f46fb80de4d4a37cc65b26751b5e33892448da3025c90443ed81320fb2057c093015d166e32f859a841f01bc10743ef81320fba1f9c09907e5085e0378216842701bc109421180de084210ac06f0429092604b82488487025c1214245812e0912123c097048d1236330848c8a271a5c28945158d2e145228bc6970a2d144634b8510875301c41d4408180da0202043c06d010d167e32f859e8b3b197c2ce44938cc2124a247c661091d122e330848a89231984248408380da020a342c65d0d091a2632e86888d0f197434345198d2e146203fc3d500fd1b3600186d08d6b19bc91a468d80a6478a341c0031bfd18d60018dfa8bff000c6fb45e5800637ca2efc0031bdd17760018dea8bb7000c6ef45998006376a2a4c0031bad13fe0018dd0887f000c6e643f1800637021f0c0031b890f7e0018de6810b0234042432d8eaa06263f88748830f06243588186860f13548f5430181de268216fc55508be145a16dc7c50ee1072e8b282dd21d901fe01f875100fe06fe195803e80ff01fc31e864905e505e63b9879e8187014c8ff407f807e0a6c19780c901aa1a94351807f037e4e8203fc03f0536000c6eb93a100064bcc10e8dd080eb201c38e403f81863d2c0618f41007e01d406184f702f2166403681650c9218f417883010d4a025435182db26be072c92a80db019206ac107807f039e09dc057819102aa474a0e5c59900da191431e8031020e083c10983df02be032c15382df010505e601f859900da030c0bc80c9010601fc0e5817b0bb5072e35191d5082905e601f859900da030c04a86a50d461a5c0bc810703220f7c0af80f107a2020a061c075007e000c0e5935f07e20c1c7338de71ebe3aac7968067032e0cb404880ef1c9203fc09e80c3035613fc95340c3807e399c75580751e5a03bc7af80910006379c2cc819700ce4d7c1f8806f012a1a94351819101e2020c8ea83c7075610fc7ac8f5b01860d04955430780ea00fc00183071be63cd475b832d01de0cd47378e4d01fe000c6f983df0276019c75b932325f50c1e03a81cb26be00fc183832d07be05641f044ff8836495a21fc06f082e038415383c725c10f8601f807526be0c1c03785990d4a1a8c0c880f10f2d0c1e0018ddf25ea37046e681a3066a0c1c6de80ff027a000c6e0806725f50c1e0018ddb1bbe36a435286970d1a05ec0838db904f649541279345157206ac5618aa10bba17941838dfa839700fc00181cb1bce166419683df02b21a8c32380031bce01b4352863d032203c42a441cb807e192431e82f700ea000c35186350c8e072c6f98f071e6a3adc7378599065a0b7419a83df1c9a05642468f83177211cc8ea8f6c839700fc03a86490c7a0bdc35081cb065a0f7c0ac8635087d0f7e2cc806d0d4a1a8c9a6432d820e054c5649254839717fc0b2830107be024497e81cb0006377c97a8dc11b9a068c19a80c30df2201c39392b505f506ce07f813d025d01d603a803f03663d040018de70b3201bc07b807f0532056427f8db31ec906ce03a935f00de00fc0b286a50c9218f40d982f126d20c04196935304fa0f8400f817b01e64c5404185db87a2057a0d9c07500de00fc0b2863d0c8e06cc1809353003e00c492a80c903560f849ac807e87c301d49af83e0836701d414c81b301ee00fc2cc806f00fe056431e864709fe129a0d9c2d900ea))))) (q (q (q (ReplayFast.packedGroup 6 0xb4a8f5c113031d47a633a82b89c5714c471551e783d2478e8f786f8a3bf03440678099066600fa72dc5230caa12cc38e86d30f0e396a4b7c5f312dd476e1ee8594a3ab0f7428051d388a611da87ac099012a14ac87a51cd8aea08dc1ee85e8a37b11dc8d9c2d3222b1d643d74dbd812600ac00d80951b7a061a87ac4590a2d43b604980950319436e049809704f9436600d802d03e942fe6f1827ca1771dcc3b44f8d8af619427c5c27d1f0f006c01681fa9c7b38f42f34f8590c217cc4574f838d2a3d1a171c66905c5207e906881e85c70b8c90c86e110093dfe162921a9ef7026404a8f7788be145a7b9c66905920b4c3fb82e29ee325ac25989649edb024c04a853503193dae19089189ecf1e8440f4e679cce1b4a7b2ceb308e93d8e14f81d704213d7e9ce9287025d3d6e14c8f3a9eb3016c057425f8cb64904389825f05ad3d4e34785f30bfa49727a3c5f3046e202c97c830c9e7b07740ef86509e77073c1084f39862a3b2a79ac5a904113cce1f792950a5a394a796c0e901de3e52079c0f304d602ba795c66b0d793c9e0298080903320643fd4f238aea0f92386c70d07293c7683f814720cd3c6e17d86869e3301c42554f1780ba04b20b5c19d020605aa789c29b057d3c46976809e9e1b1e5c38e490980962422785c09705420382783d1cb20f91c1e1dd84730e0e01e2781c0ff020641a2383c70702393bfe03392a69df7018401b4ef18b0219dc3284eed85060714126823c9dd310842d183969db310b476c4ee5a17a42fc24c90ba9dc306a415083289dbb148c2ae87cb26920ebc23e4ebb898e133c1c34e6b81e602ba300d20b0ef115162a286010d7538e619191ab23621d4a4e9c53b015a06424e6c7971041270e27589b38a6a15ba4cdc5310d65260e298848a92af19cc481c6c30d090c4e189895713a61b0c75d48aba40a0d5c23a48558916192c90243138626266c4ab89d3130626cc48184af0a3a255c4e98e6b09b222ac42a498392ae274c189899b095e13ac26e88551306147c73588ab822e22aa481c4cb130521fe22c848a86270c4c29786971db90c4e04680910116023c18a887f1156240c16283130ed206243b98e3904ca078c0f789c30b3627342b885e89dbb255c4e98ecf8cba3b3a76cc34d07513b56056827e85ab0b541c7c62d07c90e161c28021071d3b3e36186b29d9703d40574ec780b61034761c347070d3afe907863f0b353aee4ab87c513a53ade161875905a13ace3c3871c9d1714ac22c848c92af255c2e989c29c0f17bc7034e2b88ae131c2464e29863a0c424abce2b12ad27661be849092af38a44ab89d90cca3a2c4d984bd24313aae2f9880b0e9217aa721c679095938a64ec86651c863a2c4d98e2913b2199490c84b313063a8e1bb8ea188ae123a745c4491d153a76161832105c53a2e4ec866512ae3a2c90c4e998e221dcc2f44e938c96166c902806106920e1a745ce29095e12dc4c185311d13115c2464e2b8ffa1d947154e29822622ac4818e291d0f1d9c90593469d071b1c3594e7d8cf20bc273cce6d08ed38a6046808f1c5139de33c84cd094d39d61bb92049ce715fc01b4e6f8a72122a282c53f0a0939b63c38803243139ae04680911bfe114c3de8e678f5211da732c62f062539862f985e89cbf199490c4e5d85420cba72dd35108ee188c90c4e578256124272ac57f0afa00da729c45f0a2538ae046808f1c55394615d93bc9bff147c6ff4e4da6d60ce2724c4c70add390e25792189c7f049c2464e3d8ee61c4271cc5f3139938d634f861f243138be40582c525f20c4a715c9031c5322ac710c2c50625387627092349c0f02440478e069c334d0490c4e158f7a38269a89218889b10a422680e09c0f15d42f44dff88a6141a6fdc091083a1e526fbc01d03e937ce2968516834f01740fd419f833e06746f9419f833e43640d29114833f068c0cf81a721b537ce0d0819f21e937be03387d123ee04e26f5c04300ce039c04e81b31bcf0f9c3774de38cbe07ea6efc5350321376e02083b1072e1c3638680788aa3154422f8510978702745e181ba9baf068c16e812e9ba3117c294854d0a2137361e880869b8b00ec04f45b18b5616c4328434f86a20d3c32841cb839646326e0c427075136f60968db98a7206326dac457091536ce22985009b630cb41314dafa3de0b526d6c0791897312c04f4da98c221aca6cac0f711eb014447a4d75851e4b7a637c2bf18af037c2274c558a6e1aca612cbdf057d306e30a86b298130a6c0d685e0980706b45d747618992115c3b04bf5867e0e525efc31504f92f1e0dd809f17874bb43944bbb8ee210025dbc5270d3d2ebe15491e697471c243794b9f858a0c3257ac6e515930f9c40b4ac3806a07ea539d2410eee0cda51ad30323ea005a518c427089d09d613a86b293c70d141c349a9806a0e224d2c7b7023526862ad81bb133328d4981490988e60472483c795253123d60a992be91bf4c0c9c1816c8c0b1ce430248bd804e07d20fec1d503f9206e32e82fe902f06740819302902b010c04e481386ea4812408d1f107c9203e96987be901b03d420880ae90130d141c54807862a09ea400c6f30fff4b4c98147f98d3e1df419c434b86960d2432847f78eb61d3a3f9c051257d1fc63cb855c8fdf1e0c38e47ed88a60d6c23a47338e6647d409c47eb8286) (ReplayFast.packedGroup 6 0x1bc7d68fb91dba43dc8d289b70b4e4dfe2e889b113574da44d551a580da134c0ae50f7876601b47db856700da4e1c7db4edd80da155c87b87f1234a3b747dc8fb7270e01b47db806f1f5a3ee40388fb3075600a400c84cd09360ebc2d38fb107164bfc9bf538787560364063844f07ee01b4277853713b2115c24884071f6a01b40378fad00e23ecc9c085a71382274276ed1a50aae1fc487b807100da3b7481c905902ae0c128d2c5570fe243dc06c80d500e201bc03684af097a12c48d2898713a212ac86685550cf23a2c46b8edd040a405276ec3b31dba4e249c3538b8bf601c403785a30b7a175c4e853898fe20c1282ac3af20a93b769c390f707561fc406c80c700de01b40ab90632032113c1d785a707ee4144203905f2702274476e89c106fa26029c3c3ab00da43dc81e806f201e00a400c83af0b4e40dc243838b26d24dfe76e8980a643216490c85cb0cc6214c2e89320a6f715ec2cd49c18b9617444e053718c9618fc25451339bf61b9287bd37f26e243dc89951a5897a12c44c3912f8cea433287bc07107561fc41df83bd076e44bc8d2936302ae468487b849b02864bfc9bd51a580e2469433a930aa25f01c48975133a6fe4dc41d58071076e0efc1de9387225f44cc3f8807126c644ba9c3c3bd07561fc4038938926c6055c87b8143270d4e261df807100de45de1119176a70f21649c2c5cb10a54dfe1db937ea707490416b53818686106406c80d50b421554278935907354dfe03890cb80de088c865537b90b217062e8884c8b7b170431f85bca6f314dc7445373876e43429b8c3b726df01c4037822322c5080e045803b013e1bcc37792d30f2a080c097536d8cbe1aca4ecc4570a6e27629b4c67525fd4d9633286baa6c7055c24384eea6b34fa41f15353863a490a9a6d2b702d94d2e1a183e2a543067495047a581aa0094929431b88a611d43d287b925f2140c04281b906360c329a2c7fd24820b429a1c1ed0df12e8e04f8ba30239157e291855ea6831b0c93d501b80da406a99ec51d0fbd4cee372878907294ce608b847c9bb70cfc6ed513980e201bc0369015227208948ae5313a3fe0b424bed313219a25f2989c849107a43342588842a617036406a8071218615523f8c7f1242f19c491a50dd8ce243360388457095125f64be84b9096a25324bec97d097e251a861c45f0951430681e81451f89406e772901b1f5e01b485cc13d1f89406e772806d1fd93b967728143029242e2772d0c3027e437a3f8c7f109aa406c86684cb093601bc90b8ee5029204fc11190dc9dcb1fc426a901b0936132c866813b21d2485c25790c102763b949935217827643a4038806f00da00a400c92171f563eb47d985a7264e0ebc7d8838b25fe24cc0da89b0a42f035c06a807100de01b401392171fce3fcc7de85a701fe0c54121832f1fd23fbc14581c703460b74399c73300d1485e09d807100de01b4014801926164c9c09e81171f823f2c2d383af1f920e2c97f88a8a1d3009400c812ca19b036406a85550936197448186810d2e03640639217089d406e26587f1203604ec0128019025a088c0368fd11ff204f47dc501b827601bc03680250032406c874813f025a43323f8c4d90fe220a4419884910ba12bc41d83210bda208426587972626210a414c0d701aa01bc19782ec8fe3217400c80270cfe1fc40f1883b03f620a497f88530cd61d4c40e924126291fc642e867f0d0212bc3f8883b055a2174038806f0c261704429866b10524ccc3a95335864217b4999c33726571df441147f1907621243f88829863a20d23f8c07100de1fc419b8775235e1d4c360866b0bf6170442947f1856620a418a861704fe17ec05686c11082208429287f093a70c544e95327929a20f40da891a9dcb050c0a483b71dc94c8e29d8386a6434bfc42650018442400298fcfe704423faa98dc2230456447298ac82f0df220d2989c5230ab94c3e29786b2a18301bc03690c104463eaa986d115268d4c2e421897d036a248a984d22508e94c0610f821b22814bfe038806f25fb15ec2df50bf8d5e42fa0f0c64b0c9e078297dc33f075a0e5297bc04f01e20202978d1f307514bbe21a83a8a5d70334065860c8a17142c92952e783b2083a3cec39d0c061ce43ce52e589fa05c23f3c19d0fcd4b8e23083550ca14b8628691e0a5b70a2c03452d9834604e22a8c52d07d6154246fc19d020604f446f52d581e2020a968c43106aa0fba967c7110ee61652964c7490e9d4b1e0b2830ea58717e420052c188ae4ad633c8650a563014492842d586be0b5423c862b0c5e0f948ff82d285ab1eac3d7876f0eb20b52957c6230c4a46f2956c57b24093b0e2cd920500c23b0a202c7110ee21012955c51d0a7e1402954c315015a09ea953c36b06f600da952c5f703d60acc13352a386420ce294fc65b23c54a7680791610762458a94cd15322ca178c8b552978af64a361d185bea5171b4c90582d0a50b024c04a8186a5071c4c3138476a4ff1a44486527d84b2428a8e6c5f1239949ee3388684a4f3026404a92738a5e1452938c0d124df00b4107526d9e1a157a92fc53b089d4976268868aa4b31e5c2b1496f8bf225ba6dcc093012a36e292bc4d7094d4916169922d8eb2201490c48818be22202906c0930036025c01681fb04f9482626d848aa3ff1dbc3aa51fb8586)) (q (ReplayFast.packedGroup 6 0x90a7dac1971f6920960cb8824a02707d42ce4ff1901e44e47f89012a05f14ec20a501380de01b41d79013044240ba80cc0d701aa0cbc01f49998376065c07f89989fe344e41c9880f075603640638ff10ad6497a7f8c06d1fe244c460d83151fe53fc61d78de89f8b01b41d78ff09f4b036406380290032113c26f83868a6740fc2994f9d884210648bc4841a69211d21c9c80f076e0e4c1d9880e8bff044c0c34393840603fc4078113075601b47ce8ff702ba065c2ff83930832214c981905f225e1c3c84f884325da41441ad804b108240e42058fa48bff3e740368203022605747fb806f2032203c2ff82d905ba49dc8234fb5850a20960778efe8bff20940cb806d1bea17fc07f83ab00c63f1496580e71f6a3e927e2c06f00da406414282932066184c8324fb58a664e1a7cec06d040604f47fb42078406044c80d880f00da081c89c9036840f080c03691391f8a01bc8078de109ee203c1d580630a663e747da83f7080e40ec20c83431fda010c04580ff032e40e407386f30dde4b4c3678795040e04ba400c197100240e27dac20302260eac06c80c7005200647da453381b2031c00c8411089e3ce436385330d6544e61db880ea257065c891c0ff260543a60cd81baa1cf0694981509f8052006482cc4072396413674583869f6b113c71583869f4314e4895480f9f42203c038806f0446448a76ec4690239203e40781971f4201c4037822321cd203e7d08edd0446203a7d8c3bd1ed1203e06c80c70756113c7d08071040601bc407909f08220ef48b9480f80e201bc87380ff01b2031c22783f7007a40e440786f29dbb3e841018fb10e563b740a4807100de3ed487380ff0ffd3ed6038806d0bbe086c7da84430a6a1b1c8cd456d8ad615b27dac0710032009c6f18eda9dbb3e8410180eb007a1ca497680711f6a02741258ff3117a3b7489c821b228922f600c88bc9fe7035c06382be9f6b01c40378223213d3ec62ab8fa10406052407581ba9f4301c403685df040600646f68fcb01fe3ec482c8ff3027a065c98192d30e5641342b590e901ce3e847da856ca1d3155c03680711f96065c09e81baa09b01b40388fcb04063fcc0cb80ff027a4c0c38783ab01b2031c22783f725da01b40388fcb1fe603fc03790150226035c031802713a641547d084110816413482b804b068243a41219022a1d3023c0e386caa0ab010c81cc0e7013d3ec681c846900e201b4239904d09623f2c0a0905500da01c47d08ff301ce3ec282ac3ab005200642088386a07301b40388fcb028212bc089815d10863ece29c8e888a6700a400c85310a653ec603680711f96065c07f806f202a035c06a806303761cac96981b31bae0b6419890429d770fec04f45698086039c5d1420380e201b42b482031d7640e47d88fb302ae4d3c8744fb180de01b41d78fb12026055c110902f0c2643a482a84cb271544ae22b8490a0733aec101807100da40dc81c50f180e201bc80fc6750b7d3f6e1428fda8adb15b43594fdb8516407a7dac4431e713aee1de8eba9f5b19d42564ebb80e2080c1db806f044645ca241c5cb0ba2214c956884c840715a410183ab0052006406c80c71d76113a101c4830ad2009400c90f104053ea69a484788407080c7ed83b700da0fdc20f806f00c63eb42038fb50686169c3e8878b27ce0f8c27884fd0f4a3ea287cc31526d9432e03890538c9618fc2564fdb89063f6c2b450278a7e21727edd0f900da01c48658fb2890701c4036936f0756409c241806d04060edc7d7806d005200641c3840720760fdc81f834300da01bc807841f09ee018c2d387d10f164f9c1f184fd1fb605f460d82212055409e036856900e2121c9b98fae89070eac01480190ad2120c9914fb98c9e190c2564569840614f478c42038ad20edc101856900e201bc8bb83bf0ad13b76156821f227114ce29983868ad33b747dc82031e320eac038806f00da00a400c90530ad20ecc1dc8fcb202a3fcc8268145070e44ac30985bd20ba1694813512b80da01c40379015044244aa813c12710a515a6038806d20b24e1c03691930aca15a41d58df523363e9401480190712464c2b2856923420c5406b80c7204e0afc895502780de01b480c807120b2169c06b8027234a093c1219026a34b4da443e51a180da37d4359519b80323ce4359519788ae260a895c07100da44aa8c9c071249544ae81883b32065416e03691310bb5414e2218edca07f00a400c86610cbe0e2a101cedd1f7201c403682030ace40fc82d8157075e44ac829513181b201bc0368029278601fe03f85e4a15f147c8e942039dba3ee410184c7076201c42b390af232d080e76e8fb90ace080a888d22d268d080e1019131222244ae24390e8a223055c89550f9890e42ba101c071004a006410191a1232e43c624381570259080e87c83ab0ad615b42638203232642be0ab90e8840703ac001806f00c600a400c838b070e197c1fb8407082243a4359815702fa44448b490f1233642bc081819d040543e60128019027649ac2b390f9028644c276ecedd234940de1d79036a70f0ebc828537f8a6e36d29b7d36f2071435e1d580d9018e113a86ac7fd269211f27dccfb91dba01b40388fb321ae0efc86a8567234b1fc44db85cb26fd3ee61db8fb8840710641014fb99f721fc487bc67109a21b149074fb980da) (q (ReplayFast.packedGroup 6 0x2c827e0d2190ffa49049a48fc0a4bb18bc23b524b8af648b2759ceb308f548b633785b8a427482c16b5209a7061ff28e9c453255546962318650a337114c8cd8dfea34312bc255519ba42611d28c9c4631c8545de2318110a2e701840fd51399b1e14fc6bd5131852a0f6286ec02103f5435e259847ca13f009c06b82489c43388490f86f89033206490c505f863a31aa73cc6651cf1416e3d7875923f5393672691aaa0a3482c169503b8caa19645b8503983c60b5a74cc6911d3140de18e87b6912b018c44a5019896212cc67d4ff5896212cc6824ff188fa445416b494780c6251a7f5cc5f0bfa31927e2ce310d793efe34885ef1f7d3f0623b862f05a538be34a8e2e9f7f15d474c4fb58d1e3e9e3328e189f4b0bf47a64fa3896212cc5aa4f358d1e1a445cd4f23896612d4508479d883a1e7271cc66d1c712f0e0738bc29343066c4d046f181d61bc26f7c1a51bdd20062f788008eff024c3bf497d895e25f2753c1a125c93a5633092c09d1f108479a45058a3a14123ebc28d0fad0fa620c83e88fa301ac3e847c780761f1a746c5312411120e0d584829d0317bc7914e7f864217b20d9c067036513d607284f49ba7023434b80911d1e47f4746808f1d024d7c73f8ea71d2a191431e8dd281b3009c06b8249004a035492a92bb00da0fc41f0810300e2177c014869701b24a542f2841920b601bc2a48285033a00fc97a93050665142e0d5850a9f43132c86e4f9d8d8a4972440c5f911013e6634a927e9f2b013c96a4f2d899236d2788c08d011e3882786c437054603826e9c5a90b860c4a6e5c68f0e21371e3478693134d2ebe32d86950e212e8e0f7826493b3073c10749c189ae12aa4c0c29904292406018801d03f51c369ed8001001e1c3245ec1cf042521f632685be9093193c1794399867e0e62420c437106b06b42aa480f838e4b6a400c3611e451f6633b857b0b711e9633c82f28a17043c285477f80da03c45d7474188b2144a368c65106961b3e2c180368ac3075c3684533821e143c9294483885e14342aa447f8a6a0c5474142c78cea16e2137c2990421081e16191be8407212403884b310b212ac29e87f080c7203c1038063076e01b41d98fce80c7203c1db82c707560364063844f040609bc0318113072714ec0c8426f840e203c03683f1075614cc1d78fc880c7203c1d782c700da081c1f8880f04060eac06c80d7018e01bc0318027076e3f047de826f1f92113c29983f7080e3e447e6804308320d0c81c86ef0efe0f8c27887a51f761f6414582491f850b1e40783b700da081c1f88dbf0ada0c54036820700de3f0445e821d1f7d09be06b806d004e023c0458fc304de3e42103d139040e080c40782c7027a3f12163c207058e0e4c10183ab08fe158427787f1090614f4865456182263e822a3c5390921120e8788853240a171c426447f858e0e4c23f84d110b111fe163820709050c6e28f845308e9081e1d582c70726081c407820302260364063806f00da151c18d813f0ac2132c23f8fe70b4e27444e0837d1c56113a23fc13f075615842658029003211fc1c492ff0cee0bfa23fc3ab027e158423f811300e201b41fb86751c5612b420393811fe91586014801907164da4037806d0ac2169c7f345619302045c454431b87260c6c265820707260c6c33f854706ae0b1c25780711086134442487f10a4614f4256845108ea4d243e5856286370b1c1d580290032216418d838b0ac24bfc9c24561858e2164014801907560c6c1c58801072612bc90c87fd248218fc367859a86370b1c2a38393095e080c07f807108fe0c6c42493210ffa200c3b287970ac2158c29e81a521ce1474256870f0cf24adc419885d02da17063da88348a8f0b1c1c9820302260eac09e85470aae1d042778859108227642e048418a8e155c86b47418a8e155c101813d07560d5c1638393095e081c0388029003219fc3f8853d0ab2132c86584ad0716210c2cd845108ea1ebc3ac86cf83c64c522a3c203027a0b1c1c9884909a2080c09e82c710920eac0cb8357072612bc07f880f0052006442c831b0716210c98187170e8220043679219083e151c3fe851f08a62102400c6630cce4bfc42946cf858e0e4c101813d10b212bc407807100de48643fd91af10ba1aec2fd85bd0b46214a18dc31b0405176635d91b124310c6e0898e2a858f203c101839322723fc481b83ab0052006416384cd07150b1e7ca9019075640fc1ab813b095e01c4037806d1f4a0fdc207837d0636184c2218c1b0b7a0b1c4008dcb1b8e3fd47fd84190686169c149898113621e7429185d9073b3c342b142c780de01c42de83f70086022c07f806d00c6374c7f390171f3a40740cb80e720720d0c2d18bc717461bcc37783150a461b3c3bf879510fa22a448082c7073a0a547c1431b8086022c25780ff00de01b40318f111fce403480b819701ce40e420c8343178e2e8c37986ef0dea148c38492d30d9e01d43bf87950e5a046c87382c707c60a0c18d4f118086026c03688011fd63fd4796841906863c443c585a70735200602180ff10013e5680c813b01fe0eac037806d0a663e8c7ca8f97012210647cc8fb51f353e661a1841907563e941fb806d00de14cc7cb80d7004e184c2d38fa705261e742f182491f3140de1d583931fe2101c7d250338c7218cc256426f84de) (ReplayFast.packedGroup 6 0x15c09654bd822e3fc2973c2a725cd52ee902806103e952e690c91b10d7952de25f8cdea96b037422754b389722d32a58c1b513e552be32a8fb4a70314749c08500a7bb06d49ee869ea95b1b0c18354ab885e4f8aa54c4610ca1529e563878a8a071ee4281526d836a49b2a52c35b0962489418d47bd8f7a1ea418d54a38c5e50faa50c05b031d527e2978ecea93b0d6c318549ba54e4812932c061056b49941c342af856a0abc30e549985664cd2a4bc1cf0b7d525629d8ece96b314942918b58a9271a3c3488da6a507148c2ae87cb26924a0aa48c713103a1b02a47c45f0ca1523621783eea90b15eca42528d8cea4a32a45c2c729130a9c107548789764fc2a42c3a3058d520e2fd853d26c934660da833a9a173464685545588a60f743d5c4b106b611d420087710f5539b63348e6d0635481e9039218952f2a5c2fc85f115d52a5e68985f315ad2a3e5479455152d1e8e22987a2a9032b542e58b10a8ff114c8da4d3f803e00d41c34d0d86b6340a685cd0d0a4a14746854d0d9a1a148469f4f658cbe3d926bec6911af938d671a875905a218a43128e18a8fb51f42f885f315b151f669285f915fd51de2e69476a8f734342f88d4ca8df51bca2e5479896612dc25d8a40a8ef175c66d54758afe07d2a39c05d031d51c629d802101560e0472b546f896a12e4679546d9aa212f4670546b97fa12c45ea5469858619a417054678a46147c6b4545fa8be3272a32c51f0be650f2a31c2b3066d51865aa85cf17293e8e7d18b55170e12c45b84fa3a8c23e8c25e8b48a8c32d3425b8b68a8bf12f463d4be197c212dc5e64ca98a46147c654545d94ea29242588a5e907b018c41e50d78a46435a8cdc51f2335516e33286690cce3012a2cc09b0809515e5cd853f16f551562fc8b6096b7149428e8b5aa437196c90d4e35900a38d272bce570829514e14b82429eeb04747ba81baa8a3202c3dc91b4a89f1d64292869ea89b0df4a25c34707dd4b0e33292449a771fbc9614b15962a17c42f98ae2962b2c542fc8d3aa893470c6695447898212f4a22d2231495510e32d85251f695106a2085f10be62b82a20cb130bf234e2271c539024e138c2495333a6661af2a1fc1e905a150c629c8457286140e60899038a42705942834747a4261d1a6bec68f0d2635f2a1ec69327ed50ee38994398eee0ceaa1bc57b0b3950d612c82d6a5b70d1c1f9505188ae4b6a30fd0510c3e18a4922543389961ad296dc4cb25b550c6265848aa85f1b0c30585bd285b0a6430b542ba856148428e8d26a85735a42928d1ca8532fcc65683211afd509e33b85830ca150965ae852116e9508e03b8150a0a31954828541fa83e14742928d1ea843195470c541f9a5214846b54c8d991a323c2908ca8991b14742928c8ca753044c8fd5051a7521b4c3129050a83b19943338d36a7c34f84740541b8cea1b429f7c5ef27dd50662668a7aa82f018402e8490960f196c583541586424722a09c2b323914a262fe93b525123caaa08c5f10bde343aa07cae50a3a2b9aa06c1e904c5502e9da928927f150262fb8712a80f147c2938d1aa80b147c2938b5a8e731ce43c85403822e11daa00c4b106be11d29ffc81d27f14ff6030838aa7f7199c9d453f98bfa19ac35d53f788a618c29fac51f0a462dd268cc51f0a4e148c68c53f38a3e148c6b553f1822e3f029f7c5f315794a2e321864d0b7146ce32d928a88fb46cc23e53ed803e1bea3f1c5bd0b061bea236c6910cb216543f1877324161e84388846d05a54fae2598b82a7cf167c2cd83811ce54f868ff82d6a7bf1a3c33293a8a7bb1df49ab53db8ae24f660f1859aa7af13643e2523fa47e185a9eac5d716693e3632692049ecb19e47c646318cb23d92235c5750d221964161866d0f061d543a7876f0c6211ac74053d183de4f3e9a291aaa79b4d5c30082d6a79719e425353c9973a17f45ca53c78cea0e8c25153b3a7662d1a9e2c35527594f062739234a77b12cc9d44fbf83de1e0e16182d088070d842f886590e3a1b4c7df87830f3e100c1298800a7771c443b993b4a773078c9bd53b783de0b5a809c5ef20250d5601a802106a94ed62bb85fd0b292a3e2f985f1151d3ade30b82991a5b03ec15f4b079d6e1a7a56fcb070bee17d456f4b07960e17e469650138be617c456d435586aa0d1c80952af89663f069578fc0a76717f45a053b18be217bc69753ad884a0fba9d5c7570eb21e1c34f862708f54ea632d8e18a4bf497c5cd53a7869a10b41f7534585864d12967c6910aea17bc96753a58af64e8e33a8650a413482490c53a181321174245848d068e4e7e09180369caf10ec94a437f8a6e0dfc72b4e098ece199470453998caa195c5c75397863239329cac06312c54e4e031895ea723018c48d538f864239324adc06312b54e2e32a865b11614e2601880330492037c94a52bb81b6037495d5387a4a647aa9c2c2a1270706a419753818dba48ea9b9c0f901054dbe2fe8d6ca6d3045c169534f860a3b42991c62f05a14c8633683210d794c560898165031d4c161aa9294a5cb12dc67552db8ce2128a90fd21f173d4b5634a8f7f8cb63dfa90ad2151bfd1f6e3c387daa59710c415192baa5834a541aa83472409077e0ef81d10b354aee12480352529385633284b31c2a474a93fc463006d49de91086bca4d70dd4956525f8642)))) (q (q (ReplayFast.packedGroup 6 0x176c1a28091180652fc1f092f50506177c1f88635027610643f2557f9afa256c670957f1a0d56666528c4d1ac22dc4ac7c2372a5954f63328e5f0ff646bc35e831705ee563ca9e55978cea12a2acac80d2b2e0df40ef937b014e07c4aca9598ab3719dcab28650ab33113c06f84270b7a1f641075595814e56525e2d53b1789565e40681df0cea15ec02d80ad014e0e1c1a285b92b2b18242275593863a2e82a9ec665243217643fe87fb0a7a4d248d7956d0d7a54f418d95918bae31f2ac7c665243217643fd853d235e55b4aa4558d8df24f52ac5c5d70b9a30aa5a3cb470df2307aac4c5e30f394fee6708d071a0633d45ab85230d2217cc9fd8d08ab0f2dcc18d8b7ea60307a4710522f863a518c9178310a05740ac8019301226d561632d831d058a3e0a8ddd57b1a7a33245ce8d7f0cb646eaac1c4592a613d4e2588ff51ea63402aa1d45f063a4e2caa18c62a9d312f461147af8c6211d42f987af173231d43ac93f383d21be29c5cca5063a31324add4e927e5246e4a393952716018c48d88e712aa25344ad85232b030c747a9557f8be618c2abecb31046e2e62abdcda7046e31e20efc1df101955d62eb9574aaf319e48d2557795a655d62e78b0ea903520458b55738caa516c70c556585965592406c05b101955c65698b0109622bb2ab7c679298212a406e83a8955b2ab42fe8aaeaa3f547c58b556d88be54c2aa9cb010a7e2be2815d5532055077e0ef8ec7289b1094a26556b8856113aab4c387068a390aab2c2cd006d5586214844e83bf077c13981f1014e02b418a865f2ac2559491183051f2a113c06f821125c9559e1538210aac3197c18a81df04e655940f880a7015a3a4cab055658d8e3a0c30b9249007d558eab18a3d0982335aab1c4bb09662902a5cc6652971558602d8387068a3e5422780df08520844721955b85fa4b92a92c43705be036c30646bb8d761b043358c71063a33022ecc6650bb1326664c95251991555e2bf859a83bf0c547ca865f2ab6077c7418da3860a13da0efd5570a720c5432f81df1b46306aa5bc1b50a4a158a0efc0ad014e0c5413b81df2ac12f1660e8323178951be25f8a84a8bb51bca2e94b71a9d558662b8248aabf17344aa4cc782e6062a64cccc9183e326465b8cc70caa1a5429285f11c31557618e87531c620c42aadd2232aad5566292855caaaf016c05693b3870e15f42cd4feba7662d0a630cfeb18c138367068c3caaab31d42fe8c709a2f148c2928d16a8ab17c4a2a5553844a086480749bd931a27a425989bcaaa319e423182cd0ca1553e66185cf1911552635e95490d75553629c845d006e048c2465543896230ba607cd0b181e32d28d4d1a91a12173c6d251a9a8ee46a418d85cd1af146a63d787870eb2200c8d495298bae2d5a86ad21921aa51daa36d5432a5251b2aa5c84105e9551eaa38c4caa934c8418e8ba90a7e2e9a6bbc6c11e5635dc29f8d8aaa8f30fc1ad8c2ea98f318c62c853f298d55165b88e21189951ae63c8e2117393f1618e8fc5062138be32d8e2e97d351ac5f4545fa8be321c65284b11969517ea2f84b7096631faaa1cd091aca12c46c95529896e12cc67a4c0f981e54a2aa0c31d061940ae8ad930120551c36035870caa7f017c096553d98220c8c5dc553b86420c745d85539989a316461f8c63294a30ba607ccad0a7e32d25f9cc130a42303a5eecbf317ba2fa45ea94a517f954de18e88e6aa6b04240858650a5cb4b948ad822320554a0e32c9282aa67494c0c355318a5e1442a97cc0b17ae172c602552d8df20c7490f552b981a304c60794a518212ece3c18bb2936317344d85529992e32b465294a5190d4e0629f9380aa4f2cf459a8b3b166e2ce429f94a4aa4b199c6615523840a362a741c5351d0554862338512a5cb0884115900e87a74b946a44029803200a40368071071a0f4aa8fcad50986488c4fc551d9a0e130c9118a82aa372d5c26192231425140e229851f0a05546633a85ba90db018c4365517860a0bcaa8ac5750b29544e2908e18aa230a6c198550f8d1e1a446b1550d86420cdaa62c51f2989542e17d8684a22b445418d55098a6a3b3a281c5031015541e97680a2888b19bc9e04439888a10e407055058a7212329ffc71327fd5146348852128a1540e33a86510d9f160436754db8bee536aa80ca0f29ff488c5b748198cca2062989d3131d01536e32b81ef0da61e7e3cf920b05ae0b44089862d29b61242a7ec4c91d1111ae2358b06a9f70b0c33687a08e8b1d143bb54f98bee17bc58954f78a7e29aaa7ac1b50ff1200625985230cae38d42c9943c8fb70d8440087db063553ce88a847aa9e3044ca7254ef8d865372201c69108054fce9f98d50a9db02ac1c954eb822614e4a72536985864da2a74c5230a3a3522a73c165031553962658e88a9c707b454d51bb83d20acc8dd54e18d8619bca6fc2f90d09537633884cb241d100e1ee8402a4bb12d408b86d324361ea492e468989aa1a22a6dc35707c95366291940ea9af39fc9108782a9ab049c272848ca9a7196c3ef94d18c4a486a3a3c1ef0e8e0992a67c2f90d0d2d9e291851d16cd533634986911add532e91594c98c020b4aa63c7bd0f4547fe8ff83e4a98b0d7ca1e54c3836a27d2809c4ed24692b7e8098adea3e31a4432c91f11001530625384a908661552a5fc18b031a) (q (ReplayFast.packedGroup 6 0x56fc05392650b3615f41c3805f18de571c6a7c6ab032134a618e94629a2f40ec34f874b0da6482cacc82630c624c8cabe4b25964a353c2928d14964b148c2938d268fdf05942ff47ab8a461eac20086270fdd2ad68bd927d227d2ab6710922f168921b69c880632a6e21b23f0cd171aa2149c69443eb813243120bad5bf014e197c0ba93950fc24ab49bd95c906ae0e046fb81d307d6246c5568b2508a2117c55a4b2583ea00b46fb941a956b175cabf4aad8d4a00fc94d818c9237175c56a43eba6f65724956838103ea00b40e98df7272a0faa3f0c1751cb511e6aa98355291a2c920bac175255a4dec2bd95c90702074c0fa81cf08f254642fd83570cea54f223cd37b2b924ab41c081f5005a009c0e98df707d7197caa982ab8d2e56320bace5f0ff646bc33287e12b7e029c48d847907d614f42ec87530bf60c5c30b86ab08522ad45568447082a0e0473994bb03ea00b40e782ab01c205d40c64e73882a0dbc2cd864b0a2e3dec0bb93e6955b3a4ca2a8aad2ba12ad604c8355291a120c203818f0b3e481402e8df71ce50fae23c956d0fc211e459295bf2a4249e448d8e5f0ffa49041aa8ed907d62ad49f394bb08be390c82985fb088e5522829ce5f0ff646bca5c93211cc12c9674993c52a6111e633287e12b7e029caa990d5087611e400a8555035600fca929387031911e6adf80a70fc2554c33290d5082a0d5c72f87fd269251dc18d843b23ae498ca3887fb235e414c2cd8df703a607d40e784790bf656cc592959088f351dc72f87fd2692185c355955b1c8619e422882f708f254e48f553878d56185a86ac7e12b7e029cae38d0b0d56515486a859f240a37dc2bf925328e607d286ac35724024e1c86a45e5aaea1792aa7c6972b9d552693c845f1ca6390c0ba832b117a0aac070514f863a0c3a5a3c6b9229d2aee55b852315752c9617a954895672d1c55983190df22c92550caa10df22a2aa86c5230a4a322a730c31d2bb12ece06280d1057d1f8663795d71cb631bcadf80a70fc203ec15f829901a256e420a838106de246caa782ad1cbe20143be83372a1a0c74aec956505e92cce1a185e30b521e7254dc1771be51f86aed87e12432199c2eb8d028fc3576c1ea8c6f0ffa49043f08bb303c62a6c37c8c730b9630c254dcb33172e2e6c54d8577046e3982aedd54f18de56e41568e5f100a1df45d98f5b03a6543419b831d05ea57662e68bac9767101c2cf4ab396662acc0f48bb2aa9f31bcaa795d7a55a4dec2bd838103ea073caeac6132a31563622f941aaa9f553c9eace5f0ffa490455ad5a3156a4fcc9ea5481ab1a568a9fdc65f18352ab60c68191020e044c92995310a7a2ab472dd4810bae4fea556c68f1cbe19942ec87fb28ee46bc3a9831d1c1a2ab463085f91cb5574e29e956caba3326472f87fd248206340c881070226494ca98853d0bb23fac9a395a2ab9f559495a552182ee5482ae6c29704894ad622f92b4a6cf1acc9b3818c8a2b0b7c28a55cb86aa0fbaac3c0df2b0d56fe35485390a6a14ecadf95c72b934ab4932937aab8f177cae2d2eb0c2d551ea208c4d2a8e50f462c55c3a8ee12cc25b85cd19dd570672f94770ffa1fec9a491af06364c842eb8bcaab7f14d429d8c6eab732b2c7894c6f81f631baac3c0cd057d554e2128355252952ee0e8824683a719340e994ba98af032c62b55398352494aa74cdf7296b494ca2ac0c9296937de0188df6a22b018490250e181b206340c880952b7a041c994805f007e43161a38036a17b3fdc61384b718893fde25994e89f6f359488a8d9297e32fc48628fb7028642f27e7c00b0f292fc65f88fcf029243825f8c13d027e3fda5eccbd90be22fc288acda71a1234f4a2a8d7e9e8f510488a853f2a721f7c312866b1e8e368288acae115f22bb4aa995b898b72c040f48b869883178c11e47eda4824d243f686f92b0e2dcc5ab835b16c91fb66278c5b18621fb46204d699a9e349c5c38cf31ad2318c1ad91150df156f601a80310d2e494c94d80dd2b774f0c01f435386a60fb2a14cb7d15f23164ac78d7a97c32f8425e956a97bb303c685942906422ff429f8bdcab735294569486d90da518c9c846df8dbe0b4281dc65b207556de3d28e7d2b6b0a9410855b385521832ad8c77d28c5246e48d886cab5f10cc1d455ad823e0442ad1cc190b96303255ad575156955ee0b9811083bf55ec58b40a7ab46016405381df03ea56ae2bf9204ab33566457655a996f22e1a74ec66d1d39302e63c8319181500560d680150aa92e9e18e83388f470c8435c8ba7174a1e8c5d455a1a8c6180437c559f8ffa2014920877d066e567c37c82b31565567e1598a9a814f077c32f8315014e3a0c3229204814f02b4ad0959f014e077c95695a79b82569631f864b2ac212b2ad1c1df0b3d47ce29791f2ab43077c902519da33a1ae48cf51f388ce05dc8f9948d0a2d47ce29795310a260fbc0bb91f2ab3f077cacec57d24091fde3c187f71d3956560ba8512a8af1be49e48b9896f3515c29f85fd16f155ae5e48bcd09662f52663c5cd0bae320a2f2c5cd159d177eab5861683bf016c7ca80930cbe077c9bd95950a6a1b1c4068315014e07c413982750bbe185c06c874d06e2182c01b80e10246331a2efcec700b6024c32f8315015a029c136827304ea0e1c900861701b2179401f85992536) (ReplayFast.packedGroup 6 0x1a5c3478175095e197c48d939328821ebcabb8c5b162243d422c8e8b06e20e0caa681270afe301c18e8d290b3651343ba81d52b0646bc331853d0ea52c467d1903b164a550c5598f531899246e2e58175095e570c87a8e8b06e20e0c093891b095e18fc2bf897d2a99246e2578e8b024e4944182859b03ea073c63792e48b9705d425795bf123636d42e5491b981e05d4adf80a70b960e0c1b884af031a025448d864b0c7e15fc246954d024e25f248dd4e90b35172ea2f95c316f255da0bac1750886172c9bd92ad00c2197c0ba95bf014e49946fb81f503a6009c016891b15f71a945504ae39dca3fb485c8fae9543115ca0d491ba1c23a0a2e5c175088605d448d8aaf162a4f140ef8dd10b95077e6648b17173a31e40ef82b303d236c49f945cb95c6172ca948aa10a422bea2e5cd370b96334a57dcd790b9633aa550c65515412b8e32a8ae316222bec333951290db51044369576923705d49e2891b288255dc6e8886c966f08dc9f992c90bcd21b659b886d063a1aec5be8b9516c62e641ee928890db316461f852110d92cde3478cc5168a330460e8c97195a08dc32d85fd07ba1484755491b82ea1b1c9e285e51ba2397c402877d1236397c3fe92410caa2ab47da8bf327e62cec2908b3695670c7435d4aa5a5ae176a48dd58b063a52e49aa83368fdf0b148a746bb83d2568230cc24d066d0d5626982ab8a9a15ba0bac17506aa4ab4155939526f6078c1c1837d0cbe37dc0e981f5005a1aec30c91bb162d186658a8655283e38d4a94435585564e540ba95bf014e186448d841501320d5472b845909220dfc09187ee92372abc58a891b172e2c5a48dcb1512362a9422c8491240a167c09594748c330aac5578175272a56fc1be8619162a2acc5cbcd93173a34f463c865b03d214948f14ab386fa326458a838306e2197c552869721ea1164a26851702ee00dc2bf859b03c6075433192190ffa567c920867915652abe34a869118ed2a9632a8d7d283e38643338b97154307a471a4a899b262e7469e8c790cb607a42fc85250d2a478a30cc91b162d0aae0ba865f05564ab49bd835706fa0e0c0f18df703a607d4013802d0c321aee34b84592835186634786bb28821ebca14942b15122a8472d831d1a5214fc3bb87750e2646bc30c87529513510454c8b1315c22ac45d783dd17751aee3478e5f0cca20143be86bb151234a432a8aaf1c322a946288521186d2abe2fc85f318792a9628e852518692a2672f87fb235e1ff49208a89063a1be49218a950a7e2a4a544caaf154a2a2455485f128851aee72f87fd0caa1a3c64686bb155a1c4a155c1752b7e029c155837d082a02641aa84471cae1164248837f0246049c04183050fde009c0378ff303ea40aa3f7d5ab006d0aae34781752b7e0aac3f7957728821ebc62d8b7908b212440898127180e0c7469487770eea49048d79347172a2e649e48f2a980f2cc461f8a2b0cb614949ee4b7998b65104347942b10da0c7469487770eea1c4c8d786190cb635dc5bc875290db1a3c63a8b31187e316432d81e907ba3e0a3f7c1751cbe1fec8d78c070bca4f549e295830a7a1764921831d0caa1a3c63042ab8d1e05d4adf835710da55dca2087af1a2e1164155831d1a521ddc3ba8765235e5134ac185170a7a05943f74c5b98b6396a3f7c30f0c4a1d4a155cc63166230fc3f7865b0a4a0f5438982ab2b05345ea20868f28562a8418e8d290eee1dd438991af0c32196c35e95a90ea52a8663a8c63187e31641ee87ee90db05d41c183710d1e56fc32a8e5f0ff620148d7877d10da2a8460390f508b2560c28b853d02ee176492180370afe345c18e85e518c3383463085f90a4a3e9a68bc5d91cbe1ff49208feb2b464f6437c4c079cbe20143be8c070bca34a4ac54c95849a2e7a607c6ab18de571a603c655191a17947da8aad8bf217cc64a4aa1a89a05d23f7cb31187e196c2fc85251a751ebe5a28c1d158232d464b8c0f0cb61be42fc944e8d771ff49208aa088f308bc5cf446d8cea4692155c53d247505d60ba903b29260aac6d38b9d162e35946c98c790be6148c8f342ab88f205d4a499393014e197c23692ad26f60d5c1c081e31bee074c0fa9599005a1ebc15586ba8f5f2ac45808ac115320c743db85230fde3fc2236c47902ea524c9c995bf014e55dc3d7859f082a078c1ea846c8f5f524c81d8357155a316c6078d690a4639cc31787ae955b0dbc1c08357292640ec32f95990d7611b47a383d51cb62ab4291859703ea1ebc01684512a6214f415993352a9e345c2f98c0688db40ecacc846d1cb6148c7c18b31172a56045cc4f839f0617cc40586d30e92482c9da86f918e13e0e63a831d2b4135a60f48b70955b40ecacc8f471cb6148c6b487af08a218bc6f982d102ca2cc4abe8aac9e8f33145a28c1d196a17cc37c852323dd39ce0f48b3117320c747c14d698eb2490434f87771ad20c5ca314e5b98c62e1cac78d8e9ad317cc5cc8c752a5a0c7412b909888db33145a28cc1183a17cc162866b0aee17f42364c0f83d22d1235dd59928ce1ebc2299429195911e60ba949320765104592869f0e9611e46648b9d162e077c159940c88f305d4a49944120762c94369920b0e262074ae484791d26396c2cf81e3181e54c429e86bb28ae5552607cb252076303caa394291ad20c747a34e5bab92))) (q (ReplayFast.packedGroup 6 0x2fa69d9859e97c3147ca1e4bdd990617f46424b97a43622d2425c84b097a130441f484b9096130c4a74b478c9a18fc17845b38b66194255ac1ad065d2a26212844e88bb19dc2df434997c22fa20bad14d168e4542053c17508ba4dec0f88349255a0e0c1b8857b0a720c540538db91512121c878954c95130c540c8445d956a05d40538315172e2a240f883491b7207cc29c845d0922048cace8036975f0fcc01f4b9782ea0c541a48db9156a05d405383150a720dc45888383006e048c0c84b118afe07c42cd4ab5a726018caaf47a3a6be1fb42dd434982ea0c54053834926f615ec0f887a304f61fb49af95188fdb182c12447a386924ab43d18175014e197c29d831521c2306a3d1c17506924dec0f992ad0cbe3a4c3d1831524a20c1427b8e8309de0e1c1a295968f470d24956817526f607cc1c383451d2607c418a80a70cbe1e8c3f68b9704f61a3460984f727f51e8e1a4857b255a05d49bd81f3070e0d140f88315014e14d45d7901f0ec6184c3ec434982ea0c5405383490f4614ec55a47a3869205d418a80a70f462ad65f98aa1832206340838f168f470d241828175062a029c29a84ef0f4607cc0f89251175e3d6c55095c328b92a868b3822320790d2655a8443014e05d41a49393156a1e8c0f881f30a760c54550827b012e092406f8b11205e48142be9305006e05dc08f818e962305d40538315154209ec1a49393156a1e8c0f8824901be036c04b822f03e6078c29d835706de370401b811f031e05940bb946b2a8a15548d094c71c425182550c175156a14ec18a865f186a2ad405381750f463d6c34681f30cbe0dbc5504ab58cbe029c0ba831516221fb455a827f04f607445cb4b11956a14d457dc6a92b8d2ad61a48175062a029c32f82bb17ba2bec2cf81f303e21a347ad87ed240a19342be9393156a1e945888f7b23e600da588cb2516223eda57dcbdd069205d4053851b0a5e14d4603868d1eb63edc9028b110afa19340f88afb2b6d301e2cf8bdd86924e4c0ba83150cbe480460381f303e21a347ad83eb00fe306c1a48175062a197c6038f5b0d1a4e4c0f8920103e60fac03f8e83164a3a4c15e852f1f6e5584ab48b1185fa0cac5ee8b109817302c66447a3862a2fca1a4c34902ea0c540538c0703e607c4607827b012e427c12480df0f4640bc902864b0c9a15f4982803702ee56b23d1c349180e05d40f880a7062a303c13d824901960c7c150909f1ec6025c22181f303c614ec1ab836f1b8200dc08f8463031e304c176816502ee1e8c5884c0f869214ec0ba83150cbe303c61ad2050c8a306a607c0a702ea0d24603865f088607cc1b78f5b0d1a2a8615d853b062a2a8427b8c1a8f47570ca2d92190ffa4904a4086dd2352570418e87a295430bf40c68ab515420254038956495432ad43278c128fdb1b1c7418ddf031a4d9c34b811f2a7203749f1803e86930d240ba8315014e197c3f686c709a615bc2a793668fdb029c0ba8349062a2fcc0f881f303c630d4902864d0c7e15f461e827b05761a347ad8ab505e60cac58887ed1ef647cc01b93952722018ca9b47ed9a161fb46078aa0956b0bf455a818c987b092406595a6986b029c0ba8349062a2fcc0f8865f0b2e3b0c5cb827b0d1a3d6c03f8c1a98270bf433c84a914734d8c0c84349869214d4297851b02ea0c540538c0703c607cc0f887ed15422ebc15e868d1eb628e40ba82bd240a28c4ad24a399d2628e41958b11181f0c847304c0782ea0c540538bf3aaae1792588d15f044640d21a4c3492b3a2c425ddd4550aa91fb6a3687ed0ffa4864a0e866723523434a3b4baf84f62e5e62b82489623029c0ba831506922a2417e920515f714d429786a90c961934ab795c702ae0aec7ad8187156b4e0c17a4aa1a8be549c72f87fd24821be460a8c130a7e54aa544c27d04fe167415d857f04911ef633c94a886930bf429a86a902ea1ef401083492b8e0af451cd5612ad11ef60ba8315014e1ef2436cb6906362dd23dec387003e07cc2f2c27d04fe0aec12445cb824e137c2b781870a1612320efc7bd23a505d60ef92ad02ea4dec03095bf014e197c6fb81f503a6009c0168afb21c22a820bac1df255a4dec2bd817500c2078c93281f5039e110c7d1945f28da172caa195992ae22c442588c5a8b973e8ca2f946d2a32199485e85fb07a70c7493b86f883bf172c22183d30bca34f458b85f903bd17962e586c702ea12bcadf82ab10da0f4e2e5844302ea17941e980a72b7e12bc2e5865f15121a948cb8a392a3a546ca8f9395095e0dc41c19263172e0c145d78237177615fc2cb82472a9a2ecc55a4bbb9c56044c9a3874f25f2469ca97859b03a63a525d7cc31098628b25cbc12702b928e664484c3244628e21e9c5e50b961b1c0ba95bf278a37442578b3b07a61954a3b84b708a6512468345e5ab7e05d425785cb0d8e331c2f2958b0ade0c7429e92432b62208a5bcc23704c52cee29e856e95133a0c87086471305246e2a68e528f5f482c9f945cb82ea12bcadf85cb123651b41be87af0926364c684812728dd246e2e58175095e56fc48d95bf02ea172c544945f1f46550cab88b1118b612c40f4959896231aec6174a89895e570c48dc37d1b69172e0ba85cb28da547c54487afa88e175c67a45cb82ea12bcadf85cb0f5e21fca2f95c32ae22c4462d47af8b96) (q (ReplayFast.packedGroup 6 0x330a52ecd4b098229728d4ca1103de29ea538c4b3097629c2238c4af08e211cc8d24ddf878e3e52238c4af234a11c46ef91a50b92174c2ea91a90cba11048f38b951a6a07b42fa865d172a194ca4991e318e1479e3198639057146a6089865d16aa045c52486ad0d5e47aa6efc4af234a044c32f86af0cba19848d483ab096e12c41df8d851bbe3e5422183851bd146a625791a50226197c319865d0c7246a45c78cfb022e29ec25484af078e05728d4c4af234a044c356865f0d5e12ec8f391a9148647ae0c88f9502b946a62e683a32351479e25791bb8c6618e425451a98cbe197433084491ea5469632f86330cba198431c91a91aae17342eb91a5095146a6319865d0cc218e42e485d30baa357415c8cdea34b197c3308cd90746354a56dc4ad094e1324977498195b6260430b51a38d2a47228d0c661062a48724d4c01f135144ae8958e88a2f70e8c2dc4c5b98b600da7e5c0651f951a0634083049f97019c0358fcaa2f3073c0d3517588ae454633c84a8a29b14fc9b24f7581fe065c7ba4c0f809e303a8a0d5bb068e00fa73bc4571ced39b62598e6ca27f38ac29884c72257017c24550ef86460b2418650d58cb2196c5024cc38d5e1ab40c54c19a316169c8af4bc1998630641918bc0a1a70a8c12450c9a34e0c6499f50c5a18a089c10e915aa18b45041109136a1834cac95150b98d8a1374907509fa13e45d42d19178a13f169c2d291a2a13300840414a9f83d207ac5c74a87950e2c7c0f48a9e950f07b40f58a86a11749bc0705053a182053c0a190eea05f085410882eb03b1409e081816ca03f0b7409b47318dd61cc4262501b807601e27f9c42528953ebe00e8fae9fd70b241874fb78d1e534a7dac08f011a422a7d7c03307110116022809e9b9b03e46e64fa780a648140fd4f8383ae0a7c1074f6780a204b27a9cd811aa612cc6cb4f4781f636b61e380828e730d1ca4646038e72180a2aec4230ab92b6e153821493a327444f4cae10b9a174c2eb8add15b62b144ebc3a30cea15ec95689d726f52746a7794ad13a1275e1bd93250b7d274656285cf0baa2b74ae48ada8d1319c434449bd8b020e942df498d9ece1d4a4c3c697293d252621783ec922b118c25447f78cda1fda40fc66d103e17b2487d3b11b36239e2fa8d3891c310640358091033a541c9ba48db8682013400b48d7834a448a466c41f25f5232e20c8343072922fe1dd83fb1b5922de2ad819b0de11c1e01e87069153069409c48a3a0aa379c0d9489d87a203e42b39560909b3d1c3bb47418a561d022cec59d109920ee37580788b83148c95744e39ea60bda24dc671129a126c2e084c10966138c4918663a44620ea271c94d0936170426084b3095e19e433a8f190a7a198c45b88b1112a22a444e882f1146138a45bc8cd244620ca458d335044e535a331c9bd244621722e0c49b095e25340368663116217042ad81b510b205744f481130cf2235c4878e7f111348849a345c18cc627a4444853d0cf2235c4878e7f26562e9a24dc5c10cc622dc3f880d701aa222424d867911ae27a4198832105fa463a45bc5c10a7a19c4444c6790cea3c649c989d10992261a331c6711271170601280190cf622fc29e85c10cc620ec9c886791e32132417f812d2035198e2e088bf0a7a01c44e093908b8322fc4a680630b82198c444853d00e2236c4e089489113409c42346638cf2198c4a69219100a1df433d806f00da04ec0da833b05fe3fb410f911e8b8314bc331894d111248643fe876500c622fc29e864100e2144c0b288b7036a232c2e088e11382239a470c3191d5517062e0885c919714f4031867900e223244e08832916f253403188b70a4614944708679119623343b088c891c322fc4a688b70a46018c29e938f1e32258c264898c91b701c44e08962916f198c4a6921924b2200a444c8bf0cf619e444a8889116d231616492c69113222429e894d01ae035403883210662270441782ff036a449245fc679117e231449f88190646238245fc6790cea198c90c87fb235e275c48a88db063a22fa48ace7f063224524ebd2190ff61d6c40c88db13ae22dc10294689ef7169c8b34e3f8a7238fa7a9c31710313d1e3b28eaa820b041407f84769dcb17144264eab858a0c3a4a4c53f129139ce0538388914722541bb85c51145261e4588987004a00649c984d710b204b408b88d713d2035c06a807100de243c199934706461d3c86490d3235e16a479549b780de26c6326863f05e526ae26a8f18929b26ac4db8063295a25324d5c9b10ba626aa730c6e900f1396e1bb92ac9caf3cf41244e198b6a559a706c13d22553746056902e9b6b17bca8a4db18a7253523bfc1ad0efd270e36289c2902b039c40a491b8a52246a6bbc52f2a412abe3478aae90ff14ac43f4d698cb64e62343c6730d8a0be434347ffa3fa00fa103c65b040d04ce34981328fcb05043ff4699811a1f9212fc053246109766b4869904ba097ca1c4d698e261b4c3bb920b286a0cea69dc657281127362ae89cd0ea534de29086d29a2f0144040468789d61a1a686c05f070d331ea648ba69933135c0b04c8d8a7e17b263bc05524a131be04980990829318604a80990a2d316eab29578987b55eca604c35874e18241634c138c82190c0884c0f81e202ba5adcb5b2849301e2be837124092fce28f852712d1) (ReplayFast.packedGroup 6 0x19404c8093011208e488391052112440c20d83b701ca0a3409a423981a2033c19882230046034c062908b01320fa48b7916d09fa0edca56894a839703440678331012e02548ac917107d244220b7c223045608a489a416b8266244c114822b127a22d437c92410eee4a3c4f5413381a200b40b784ed042204cc30890c50126006c04b802d100e07d2099c13302d605bc27687d513aa173c4b0891313c23e6401680d10422197c04b81cb0472110411b822112e622142a487348fab19cc3618957241e0be4049802b003600b404a81870fa21eb409684870b3d13b60b580d1018a13b433986c30d0a0afc17c87d1862a36f2276c9130fa20ab40b7893d01a222d427689d5005a084404a87d522c6443410e830b14e61be23eac5a30b4e184c8b547d182de04cc06280d1057e27542e7896113c21a4401682110cbe0264308807f088225cc39ac5f1116a196c0498097062a3a0c6dc827d164a1c8e0f191e28c23031404980950c2113b60b789d5005a034410880c50126025c04a81cb09da184647a818689db454c2d3917e82df04cc00d802d26f607d4099937b03c605ac2bd845d02de0ab410084ed116a08b439b92410df2244a276d37b04e21f64308867705bf1a1417c8dbc82df024c04b937b100e43620b5c13302d605bc16f91df0cbe034c06880cf0046031400d8083211649ac97e85bd0cde23644f08913292625cc942937b0c220b242f88113057e09c4359851b172d0b7e06980d1019e008c062832921164bf433788d905fa24f494d89ea8397408c2d3900a82df04cc0b780d301a20b7c30681cb20ad05be062801b005a020c95f816f0d8613b48098ebf0c7e0cce9318fa682df0bf406880cf065200b410b88d9127a244c4ea8319183105ae0b7816a847340c42d3900c82df0344067832882d704cc04c80930112025c04a816b02de209c46c89e1127a244c19983191fba40847cf9045205a3f1c11c823701d210640ce810311c218741ee83e38e4605b20b7c13301a603440b7860d0d86185a0e5c0d101a618340168217039641720b7c0d102dd0cce04b80952046410c7ef41cb8b4e0f8a0b7c57b0cde16fc4ec937a82d71f4449e88d912260c6401180cf01a60314068908b02d6275417e8c1882d7498c956413382d61cd43e889c70b92275432b88d901a603440678023018a02640498095211616f42fd89eb13c219b42f78575066624f448992852a764c8416488f5103a072c8c5915f221642ac3ea821d026605bc1f2487d8c8621f23e8c0c5003652b4041479ba0da164c83c473582d61cd433980c50036020c95f84ed24651cd64f089c70126025c489893d1f0e1cd413c8885056607ac11b913c8e6b03440628093005a0afc18a85e482d705ac06880cf0e6a276c482832f126a0c74068801b005a08440fd9011043a401239ac16b200e169c2e480d1019e00b44e588ff065e24c418e82112021152e8008ffc87c70344069860d07c50fa618588e51ed6230a1f1c0d1005a085c04c9017012e0fa480e85a3139d0b7e068802d042e033c19982df11aa273c4f3890d0b4e0c8c80842df81a200b410b80d3012e183416f83e307d2169c46989db064624121f4d00b0bc640721f1d0210bc6412a16fc0d1005a085c04c90451f9a405c84f82dd11a505ae0b580d1019e0cba0b7c34308320ebc1fd9359072d05ae8038099012600bc00d8097012a3ffc7ea82df033e05ac7dd8f911f863f447e684fd083e0d0c0b783e907c63f4c1fb83fb25063f241e5838882df13f4185879b0e4605ba0e6c0d3019e43dc2aa416b91263f542d08097012a07347f19029061605ac04c9061068610641cd41cd8b420264017801b012e025420f81cd1fc24094185854b0736082419f83ab209e41441c5454b812a02647f0816b8f164adc0b541cd8b42024c04a87d10f164adc0e68c251f260c2c0818ea6839b1f443c7873523ea107c0d18097012a3f5c08184fd0fce0734191854a984b16843e892dd083e068c0358089012a0a3461292df01d23f6493886130b793f562d08099012a41147ee82df1f8e309482442df8cde0b7c3628567241d0b7e04c80d3005e56ec06780c5012a0b7c2aa86a90a5a0c1c2274c25833a040c27e87d1269a1e2a481c66f1205224e3378903003600b417c81fb184a4a8c44988ff1072223c47285d503da23ac22288fb036a3f92449c01b005a07ec04b8095063a24c47ea8892a547006c01681fb012e02544e5891911763f560f68fd4984b006c01681fb012e024c80280d1018a089c612902c9fff22d44e3801b012e00b404a891303f607b48028fd59faa0c2c7ff529b864240d20e6c097012a3f5c81487d1039a3a9a821c30b2085401e049801b012e00b40fd900717be2ecc1139030a0bb41742d29014a507034c06886b50c19415e04b90230132415c82e85e313c2492c4e74ff7a50612bc7fb84b1241e30ba426c31d109a2e9a6dac3d51b6938660e78e18a5134efc2dd41c983860724168527d970207ac54a4ac380c22b0c1c5527983da07a457e462d8c5a0b42398c73100f149de32f805303f607440fb86af1f2a1a3413d526f8f121ec239ed2ed20a91cbe39e872e9d6310341c64e9b8d5a1a9c2a7856e96673ac47608e9f1d362ccc75a52218cbe1974330921d99da406466c51ef80aa20228f5c65f0cc220228f3c0e10356)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x108c898486b87560af4433c08300a23e54428c6ad0d5e0642416c05b23d5201e00983948fb31f64111821d20051f6689b8229201d1f563ea8f9b04423e5a3eac2230456426a397d31b263d1c8e0e981f68dab0adc0b7441381ea104cab046bd843a088c80445ff8bfe445c1118fe48bff08a410e8fe68a970c8c4e645458aaa0b7c07042b782b237320b7c2b702de152a28ac21105ed13b62c98cd888f70c84ac942b7844e08a410e900c84bb2d349a38c26847319cca6f416b81ee0564043416981ee059e02a808281133b0c1c2402390a2008c482808904ba092c00d802d0da9008e044824b04ba214400d802d00461b5449a4023818a0344044824b057e008c0b5825d10a208e432a85d7056613b40b3895d088214544f3831d2345059e3498099012e17cc11b869f22fa1d2c1ee8b7927720ada044c02304ba214411c85d7011224344758905105a4ab4477837712320f744798e15089223ea044c0230bae214412e823902d602240b385f1056e1f640b487d4856f2564220896c82d34dec0f186f90eb2201433d80a7062a3db46dc84411ee2397c4bb416789da024c04a895d139e4dec95688af03c60d5c1bb86f9130a1d5c22987870bfe11ea044c25d02d608e401184ed10a21a4c32a8089139e4dec39188ae811305ac11c802309da214412e86930caa0344067832f0112276c9bd81e323c622ea044c16b0472008c2eb84ed0d26195440592f90f721c4c40e885104ba04ec33285450d7a059c15b8453011221ac40383dd062a3db4955892c8113008c0b5813b047213b40b486930caa1c4c40e87770132022418e91a3174e490c158882509fa43ca15bc6930caa1c4c40e87fd0eee21bc18e91a3174e397c92182b70ab6131439781ba8d7b219c35e886f926a247472d89248d7b026404a831d1c521af42f1911290cf51fc6ff8807063a38a42f186bc90c317c4a2848518b9a008a413c3c12409097601185d304b913b62788093012a147c28e84ed024e061a276c82709d9097649888ff114e006c01681fb04ba1aec39a887a909716248df482d91d649ac4824807924224d4935891c8fb32744935886e84bb008c18e85d3139508e604c809504ba4a143ec81130046227c11c81e305ae1d5c3c3882d1f0e4ab4403482d92f6044c017835721ae265422184491a1908e6011823900464dec403c5cd13391f66942812702d51f462918fc084bb14bc7bb42398ba6265a0b5c093012a061c12e816b0472008c33d8655013200ac00d8097113e1f44096869310c2223c4578f85046e1c443b987d9114e201c44d83dd060a46023ecc8af004617448e687d59132110444d43e9a35648448d342398472227c3ea851d088622820b5c16b07d208e422084490fb1209e221897e87d305ac0498095104e20b41f4894a905b148428e89430886253a413c16b004619ec017802b00361744942812d04ba209c3ec8457098e39cc4c148278886201c4d7851d132d05ae0b58093012a061c3e881131f32209c4168839058a486c2fb8515100e2142413c023104e3e640498095030e044c3e884c10986219c42588fb10f21104162896f2435219e7cc8443089214547bf88ea904f024c04a818702d6219c403802302261f4441348678046024c04a81870fa2044c43388ff058a4b0c4e548678ba2219c2fb861e90cf008c4378441104f145430f48078a6e0df463747d98fb225ac28e89688fb3148429289948fab227c290889a8e6b024c04b8bde8dab07d49bd46118892029a28ac96f11022742276cbf312f614844b241cd860a0bc209fd0c11cfd008e0e68023027e08e44d143e9830e097687a802b003604b211cd0f502d700ac00d812d250904fe0e6813f0046244c4dd851d0d26216c0498095116a196c16281870fa2044c442893d036a532c12e816a846b0ddc7964023a446073409f80230132025411a82390a7a49ca11cc1cd13c2008c09f823505be14b411c42df8d2e034c0678099012a145211cc9bb13d61a3c4c585230cb225cc2f8823907464ffc4ea4239818a28c211ac9e1137627ac4c58659134614fc2298235238625ca11ac98b08a614fc29d8c6f046a0f042588960846b148c637835726110736011802f0056006c01681cd295a4bc20e6c01b0cde08d40498095030e00ac0e687c5099604b211ac4d9241e073635486ab21d904fe87b813f110a110c4b989e1122608dc0e689a307ba244c49e80d1019e026404b89eb065e0c748c141cd812a246a09fc44312e6278404a891b13d624f42f889a30a42244c18e813e8397195c967419f841e16ea0b5c093012e0254843830b212904fe45a86950cb6024c04b91a323c60ab40f18278826b04fc8674133858a331a011c13302d6008c33981350d860b7a09ac2290456008c33980d1018a006c04b802d012a1aac342819f062a0afc0fa813521fa44f4174830b2285067e18a82290456019406880c50132024c044801b012e00b404a82bf03ea04d487e9145212e44f48a382e908320d0c072803b21c6450c486819d0206219c14682350da904d606880c5003600b415f81f502dd008e01181cd0132025409a852f0a2d04d622f81cc8047026404a92730046033c06980c501a2422c11181cb0662026404b8095026a43fc8ab915509fa23e44948319119d04d601180cf01a60314068908b0446072c04a8331033e) (ReplayFast.packedGroup 6 0x56472241498292056470d43d987b246ea27ac3d9005222846df8ded0276065c09b87170f26184c0508e8f1bf90f661cf80290d5a18cc31d86af0cba092c1ec830505fa0bdc27a8dbf1b6e37ac6dd90ed02ae01c431c8c09279513d63198637057a184c21383c70b76020c01083a888df389c7388deb1c9d0f6601486330c760af412582f31102386c7318deb1c8a01446d6439f805218cc31d839f07b20bcc6ef888087b309cc014821d1b9e3e541e48d951dc611c471b439f84e600a41cf8f9507a246ea1cfc21d1b9d0cbe37f870f25d21f5a0f2c197026d00a61148028833f01841c641498cba0c1470d40b380b6197c33080b280530aec01480eb01ca3a5c9798e0a81670d1c758402980ca18dc31982bb0496184c05080b302923a5c7568ec125e609a40208e0b11323a7c14780291d72067c22083c5275a16e475a8f5b07f62cca0cfc0410cba19840cf83f7088613d427786f302763982014c6131d820a3c7058ead1b56028432e86610ca60ab42578029033e110ca2f9221234a163c237943a833f4eb475a83fb0bc6333a014c6131d82197c330824b088210f49d6802904363ad40c9841d07f60f620a4c0b30142184c31b86330576092c0cf85a10b7616e4037842704360794220839f078a052476b8f6f25e6053c3e38e1e8293064c0328041029209ac1398ec91dce3b8c147889b029e3b7c8998078829301cc32e832f039e378c02e93ad02ba0c1427c8f4d1e92386c0a483e3808222fa197c24b1dc6383c0a787c683cb064c12581e525e6073c3b18de305b200e402e889300f21b941f381371cd24e7437286e707ce4bb409b8e2d102a38120f2c1931dae07947c182d91cb2050c09b928727390796773865f0d5e198413e8ec9051e226c76f83410bc633e466e83610f39067e050861300ca197c32e82bb033e01bc7ad82111ec63b9c01a81c11d9207946e08edb0b460f8a0f2c6131dce0a3c047824b088210f49d6821b1dbe064c2f1841d2639067e050861305760cbc9798269113207940cf80270032378a0f2cdc10cbe19740f283e39a02174c67b419f8c260284059832f04d20aec9798899088210f41f7821b0326067c1118f0e833f067c1118efd1c263bac782828f06820fecac4419f80ca07942d283c51e12384c7758f05029e406c14791328167184c32f86370c66198415d819f070a0f042dc80b3042245cc197c2231d8902ce32f8661003e02ca10dc65f0d5e0af472893e501263e2a0cfc0a104960fdc220841110f609a4707803b09ea1bcc374819e825f1974453812f023e0c12097c3e3025e197c4808ed100620aec197821a87c703744538e63020e3a140ce865f12023b44097806501fa00cc00e80310d5a18e415d821b035a3d442898e85011a1ab432f86af0cc2063413580ad1e2a0e341f681c51e863d2446d84fd07c5086e319863b05e2083c10d8ef4914f229c31d86392af5229e15d88a6917707b45aa48a7804a00ac31986390d92178425648a38cba3e9227cc65d060a3912097c2bd09f204ba44fc4711c75223e26b808289f3007404183598c6618e41e384f883cb07942d285a71ef9079678785a31e0104be32f890100620aec6e78613025e0794108821d1ba9079631b863322f504be07e82bd003a20b44408dbf02760b640508dc9032e04bc8fa80670cbe24046e780330cc20e2c6f4804d0b262d3c66c895303ca005c46d83591be233342058885910a36da440c65d05fa3782416d2bf1141067e32e8079027608a49a740a18142067c41683ab0c6e18cc31d86af0c2616e44408f6907660edc7b78de902d63e5443582f2910318dc0cf86330c2616e4050882d0756197c3578661207e0e14208886b10f6025c319863b0c720bdc6048e4290f7197c357866104fa22649fe486b9ec63d6c13e482d8cba0bf47a28f43076e498c6f0419f81420eac31b86330cba0aec309882d05fa3d0c8f591d7003e067a416c0a1075620b415d80230d92184c43580a1075618dc31986af057a092c43d8de9114247ac8eb806100be16ec13e888102b921ee15d80230d920efc0c982d910d602841d582bd0576092c449887b111e04da050c3bd0cba028417e886b1bc102861dc83af075618dc319863b0d5e02846f68f790c260adc93b8f950b720bcc7b1827c81430b6401182bb10d6184c364889f0142228632e83051bc1227e6fe865f0cba09ac1398dd91b9e164c44d8df10bc6175c6cd489b88164e9a416c82d1f2a09cc76b82291bd1226601a8021217d21ee32f86370c6619743308e711cd2184c8eb838523d620b42dd8443003e018402f84ef041e21ec71648938cba04ec44983051cc5224e32e813b02860c14752488f90d60eac12583bf1126223c139882d04523b5a449c70f25da03943f4488f8cbe18dc31986af0cba198415e824b1c3e389c8eb838523d6184c2dd844300c213bc440827c814304ec0c9886b111e04dc05083bd1b6d223e1de8dbe8143011c435865f0cba1984125870f25da02841ad835d0bae355a442c70f25da092c1fb80a1814213d40738dc891033e0c16c8193027621ec2698a3107ee22148f5805f1b7638044408e2c910b387c6f48e69110313d46f3813690f7064c437c4d3093228c41fb811305b2056c174886f1c1e08a46db486f808621bc4518dbf04523962437cec11b923af4754806501ca)) (q (ReplayFast.packedGroup 6 0xe64833878f23ea0514002906f03ca064c135439986663e3c002906f07560f1c1e6907b20f2169c1cc441d844241ba199c00504f3088c837426b85ba41da0edc0ef20d5064e0c981a903b6419a10ac87b20ed076e781930283af075c1244005a0ce076c13c8f8f083a00120edc0c901b6083c00f81cf03b604ec95f88d91f1d076e06d820f003e03240028083078e036c10781cf20da076c113826a83b7036c10781db058e085213cc27904161e6c839822720da014c0fd857b066509e683580c901b63cec108821520da007c16c92bf0276089c83a907302b20afc83f827920f6079438b8793110a184c2109082800b3e3c06d822920da41d44ec82e920ce001483547eba0ce10760a1906a83ff003c838839b0b423d8a002cf8f01d641dc0c980db01aa033c7018e0103fe420c472822920da41d40e789d91eb6238417582e705b216842d6907b0ca20edc20e9081035641a478187eb1ebe1c5c8fa90790f261bac1a5807908ce00141cb84191e0d239646d8f8e83ff3e3c0ff88db845641ca0ffcf8f01d607fc83481ab2102108c46d90770326036c06a80cf00ca380c700822920da41d40e789d9083a3d6c16c82eb05ce41ec2d78651021e0d2c83c939d1ebe3f3c37248e181b616d479d441d81d6064c1db841f0e1a0a54143908304d7184c83941ff91b63e3c135907b084207fc11481cf20d909ae0b281af1c063804135810311b63e3c0ff841d20fa23641a6819301b603540118f8f1c0638044ec82d91ebe41e403091d707d655942d7957883ff040c046819301b607fa46dcf8f051e0a24838907326b62366114906c91ab0b6410748d3887a4efa3cdd067053208443cd80f701060eac95f813b20d60b649318f470c2641e483d9083067e07948fb8ee88f37419c83a82e900aa41e42d0906b01ee0b6415b907f077205143cd8087078e41ec0f291f707311e6e02a9079056e41fc1dc907700a650dc3cd807d190233f418e8c288e670f1c84c91ce80d3068c03382dd001a4b7c36c9311002201a2006c00b001a1cca467c5a107560e8c83d806b26c1230e1408299053641bc83b81c705ba22fe03492910fcd229e0cb9066914708a407c8f8e914308ac7c7489ba0ea3d5c83646ff80da419c0cb802324c641e444f83c707a241ec25582210dfe41cc3c78c091135227e07c831f043a41b244dd1f5203e41da44cc08f051a4b7a1a5c34b1df509e60eb81cf04f2007c7a34893a0da089c839488f819a020a442d2fb24c641e2218c2a308620fbc01a824891034fb4041487b85d241d2437c15920e921ae2038ff290cf01b407c8023180520b621090831806111c968479d843e41ca37fc5a9067e10841cd4653a8c61804a1f44fba8ba558ca3c84c3097a296227cc45715b513d682f8cbc8943327c18e8c46893b2f046398319180911be6008cbf063231b21ecc3d9177e0c8c60b43d986420c745d5439f97820c8418e8bac865f127424b865084d7127c25081d8828f44a47f6814721bd08f65e28c0a8437051c0a6814f216d02ce2a980b28383559473e40b38a5e5652050c03503b6166c1c64029805202846e480b30142070437f8e3308e23ae20e0c0a11d4906ce528812f822e2d7a059c0a1057a23d475240a1805204bc33082bd01420b6444080b300a23d9c04181550c6618e47484149867e3ba2059c65d01420b6417e8e45049602cc70d8e63102a1bcc9698e0c8167197405082d905fa39140148881057a013c23888a3111e20b2050c0a10c2608f40a4806f0052197c319863b057a0aec12580b3084e0f1410d80cf032606cc0e0826b105a3d1c8f588811bfa373c6f28de905e2164c0ab8cfd0d72479c6fc426b8c660f1431d865d0496007c10782f1060a05640ab84d31b7628c4056886e83830c7c97983d91b7e36dc02e8deb1b7506ce037842704360f1401482bd057606cc00f820f05d2219c1e28039032600a415e88a11b7e056c09d84d3026e015c4428a3083673d1c44082e91bc102ce309823d029201bc01486370c6618ec3578639057a0aec2dc8f5b10d63d8c10882150126007c0e0882d01660bc460484ac816705640ab8dbf1bda3f2c6e78dd91b76012404780ff03661c3c365833f068637a40598df0847b0524037812f0c6e18cc31d86af057a0aec11e826b065e184c0af805101060f647a384410e6a16e44358211042a05ec01a82f1275a30247318e851eaa3d147a48f510206168c6f7432f8cc23d9c1cf426b8052058c450423d829200a4356865f0d5e197418282fd05d204ec11e8dbf02ba379487691791b9e11bc125826b1bb205ec0e2832f1b8511be01480a10c26373c0ae81131bea18dc31986af057621ac2dc86c90c661a9c32e86610c723a6c25391a50746517c910946d0a7a164418e8ff7184d08f632e82fd029218dc31986af0576365411e8e4f0c26498c0508e4b004611bc43585b904160f1c3648fa71d3638dc2c9922088df18cc31c804f1e8e12a211ecd950cba052417e82e9049611c4738846f1ec2019c07f81b304d609cc7ca870f1e423b8c974808f038a0a3411e80490d960cf43098441275a3e242f18f8087b3197c27d4149805205246ea83d91e123bd46ca889e87b31bfc77a439f8cba0c1427c84711e990526097866104960e7c27a83d902921bfc7318deb0ca605547b346ff8cba0564182465389f2) (q (ReplayFast.packedGroup 6 0x229c38181db11a641ca071c0690bf6008c03680010b7a038c02981cf006e160416340e38bf601a42de80b501f2008c00288d3112502d603482b704d612aa034c427004601b4000806920e60884113906f20da014c0e78037068a0d447d340698046001407b93bf20de0f1c44f402b81d641aa007c3b71dd1003607d86fe800300cc000907b026e41a40068417083e1064840907d0a1a4a52006c00d2102003c015906f000241ec8338215016a038c84185a900d241dc14d873e816b037c015906f001a4204000907b20ce03f405a81db20e603b414e82970272420c83887150b520cca071c02b20de419c10a80fd05520a8c83b907103460b7433e402ba0d600ac071829f20e2023c10a829920e6076c8338067054a41dc0d192df25a603f400e8eff0f7e04ec7c788cf24a1038e015829920e6076c83382a520ee068c14f9071011e1c92015c00d2102003e0079067004a00ac002842920d603840cb80f91f1e050c0069081026e41a4000907b20ce085407e8eff0e1a02441d8907d20f214348e5400f804a00ac00280e309e50036018800d20de003c15288d5001a41bc00782a520ce069410a80fd021a1b64047935f20e10436018810c801f0034837803102e2003c0ed90730532043613785a10421003e83b810f000241ec07e906702e222a438b879325a6003483781a5026e41a40868067042a00c436c8899001e41c41cd829f0b4239f410b410f800241ec07e906702e222a438b879325a6003483781a500ce085408786d9113207fa087c13720d2043c7018e0103b641cc14c902f0b4209ba0b8c00d20de0b64000853d026e41a408780311f5a084a006d067001a0b740e39076801b0884839800120f605c484185a90326419c0d2821501fa09bc00686d8838f0884839800120f605c484185a90792064e83380fd052e0a6c838907705ba23644544171844241cc14e81710062023c43d4171844241cc14e888520ce069410a80fd0db20b6416e886720ed04de000907b20ce019c10a808d033a04dc837828b20e609040ed85a102e2420420f92a10e0604ec3c9820907360eac19f9079043e31dc7c74171838e41dc015828b004a090409b81651826000483d8171083241f441685be82e3071c83b828b20e605c40028607011a419c0ce828b20e6076c0c941c78516071c839428b864a420c012802b000a0a7470883250856420a120c325210610ac0028325210641cc0b8802b004a4bac07041c782e2076c09b906f20ce0904012802b000a105c07080f9113505c60ed8325210604dc8379067033a000483d80fd0066037c15482a320ee41c416e830b038e05c41454325826e41bc39f8325000241ec09b906f0b52419c14b88c320e10c96000907b026e41bc2d49067000a0c9437d826f05ba0ca483b473f844241ca37dd067026e41bc37d82dd20ee0c943cd46fb80021bec83d4325800241ec210813720de16a4833819d011a085407e82d90db209be000907b20ce03f4012802b000a038c0708429084a42046f7907c826f00c409b832503b609bc839432582ca04dc39f8031064a0a2a39fc00120f600c42109083054e0b6c10b46fb88420a2e833808d033a064e07e82150db104de0b28001004a00ac0028137054e0a2c0008165026e0a9c4429067033a023403382150c3a47d439f87e6826f304c94585b90c960442000c13720de419c3eb82dd20ee00047c7819307930b643cd419385361e7209bc0011f1e1f5c16c80310df6236a000c0010746064c019801d026e020c92880cd23f2118c43784a68327419c00e813b03264942076d067004a00ac00288a28003419c07e8033084e0ea41e283c71f1e3c7400080c101724c0c94383c8800300cc21383a9078e3e3c83380250056001441d9081034a000407180ed01c241cc14c82789077109c3eb9067004a00ac002883b20e6228e60480fb20ee4efc16e906e907700cc21383a9078e2282000c033084e0ea41d59067042a03f445193031dfe47d4000883a914700cc21383a90fae0b6447088a320dd238601882129147419c0c988a28faf109c00e88e10fae4dcc7c748e1878e3e3c3ebc7d711b50f261e283c11e3a4e7483c41938792064c83547d7a0ce03f401987d7053a0a6414d8297210641bc83b907111c20f142d2880f25260f1c38a8f8f1e3a375a470c3a90b424b6446cd291101d1f5e01580050d911cfe01888d48e4b085407e80310db20c9616c821285b70b348bb41c78e4a0b6c39f81c705ba1f5c15983249147088c7c7417182e21064278929520f90a2e20b828b01c1226e10f8f8e910b0094015800501c64cb243dc24920e116ce2d785b70ca10a2e07d80f911c9085614582810062083c14585b321060a5410a45b388560a2c1408025005600c400280e1049241c414690771146226a2d6c5ad0b650a2e837828b20e20a04018824890cf0aa43cdc00506511bfe14e932c829f03ac0a7807887330a3c62042b7856e41d2135c26b20e603e418f822720d909ae21480f9000a008c9df889f20dd04de09b80f9213104de219813720de008c00280f9063e4efc4494137a0d610cc83381972b5e1684036800501f209ac841886720ee008c16e80e1026e0a8c38a907106674a4c407426b8dfe41aa0f2c29100d1064e0a2907e800b001483780c906663e3c835821d20ea41b415b831f20fe) (ReplayFast.packedGroup 6 0x48aa4a1d3d72a1524d670487ee92631abc35285b305ed1e463c88e5e8bcf0c6416485e71cfd0a46633879b19710a36148828d22a524b624d90cc911322249a9492983c640da492c3cb1243475c9b8446f863a20621ecc3d908dd247624d930a92330c8c2f6490d824204a401b486f832a21ba3cdc1b50f350a8e33a82a2865301041944905832e4e3247fc5232801233e2f98b78808b039c02240318062233a155c5350555230e34788c2910310649a5480f8a62203a104c6750411159607b88808827159420948fba5662a9247cc0e5203523d6266917491e719d44de48ef89923a8a475c3d104f923960458fb491c3115c89f48df8c8a18f48bd446b8d1e11aa12fc06d04bd1eae32c87aa8fcb03fc3f248db8d863c6a201c51f0805236632d8e3491ab17d48f848d38cb24eaa467c01d23e5231635290e08b9714d42e542ab8d560aaa461c65b29f522be2fb8ba28e8f17dc3a348ad8a465292455c5392741080e257820291531a5c95a48a18aae536244dc2cb284d21ee1e08a3080bb0174918486f81ce06ea3f4c24f0fd1219ea8c83a89093016c1a3840d07111e760d48f0a8f3305144d04763878a478448d8a3082930ebc0a4473f8c822122399c12b02461b3a289c345249914062e98d5486671c745f0878d0666140225ec73f170a2d0c3cc8b9910f62e6c3b1853f16f6144c25e938f1642117c597879b141e4f2c26b87328f372e9c9b5867c897b1cfc5c28b9b0ec614fc5bd845f0f322e6443d84af097a12cc5a98b6f278e14ac5c982350b8a2e32289c513171a1e6444d451390de22845c9879b0ff646bc39f8b85168606d4507922316de219c3ce93490eca1e645cd887b014e135c45193cb1642497c6468b7b0a5e144a451c4510c9622aa450c73f170a2d0c0da8a0f24462dbc433879d269221bc3cc92ad0cea21ec05383570746135c23a845109451e76437879917321ff43ce486f96861cfc5c281b5141e1e644378b988f371e645cc866724311e6636187c529ba2dbc39f8b8511462d8429288a10cba2d0c3cd88a916f6114c26a8b5306b611d49a487cb09b21e642b1479b91462d84a6e8b6f1e6a196439f8b850a4a1e6c5a148a98a5e1a5c8e28a8e914f0c6c29f92249147228c5c683070baa2d4a451cb2f11421cfc5c28b43115a22bc37d8a0f036a228c5b7852317360c7419c92590ef5228e1be8c07240a192c2bf854706fe4e7a272c4e5299d228639f8b85295a2d4c25f84b12a01144e28988c5165d227e1088f5b2aad226e2e98b98913319ec053489383a2434a442c5391e5921ee29e8762905b0c5476747638ec6283c37d8b99105a1cfc5c2886f896653fa433c73f170a148ca7f482d968620b45cd47638e7e2e145a181b51736219c36187c509962dbc2af87630fa5219e5a1873f170a2e6c5cc84c1105b20b440c483b862a3b52416c31d165d157e0da84b50abd203e26e848c8fd7137c71f47d78226539a3d8c52729391cce3998b528ec71df43b1479d9cbe2e6a3cdc4af09b20e743ccc1b5141d09ae330826a8f234dac5d34763974e2cba399c67b0e651cfe2248b5321ee2e64399c0a70ba22e32392c37d25591c362f785f7157d1c1e32b865919b11c0e29b848a8dff1a5c98746fb8d864f5a36dc32b231d050e88f90e50286403a36bc6591ccd0b8691382e08d7b4f5c1838a1a8c0f0c74a578e5f103220142ac86068cfb130472f46078efa2e9a2f3c81f103a208c92087650efa4d1c5d388df229d16a629193bc8a07148c32d925c851701ac14544f385fa13169eb82fa886f0f3c1c2441d85522ad220bc0e701ca3fa21fcc4372b650f260cb81ba8297052c48443b18c9a0b34165949a87370dd42cf41ff885e07fa134c031006a34fc9f3838a816b09a405a40b9898a1ec43cc87890e560e5406080b903750e5e20f855b072a49bc2624351984e06d4606434b86320c8c644433387f248f2194c3bb116e4b340a7432582021c1a175c5e721760c3216ec6c30dad0ae62fa85f11b390ade2e98cfc854b56ec32842a389ae0ae214fcd1d0bf22be2145c14908421b6a13ec155256109e6029925084df1b1c8db426b8d8e266a120c65b2391087e6b9936f1add085e35e901d045244ea10ac315031508262c083a50b7107fe1a3929483b7109420593e2838f29c452e41a5a0c6419435c9046805701bc0154147a0a6051a0d1c4cd1d11064e31f8e7482e308dc87741378ba6361a087c36d0a8d043634986590a0503f620692da81db1aa46a740e38352061a034c40b1d9600849d6400d80b60faa000c00d1f1e236c07d80008057073c1a54001800200344504001800241ca002cf830ec609f2000c0010b4201a2000c00d1f1e000403782788003008c0068f8f000200147018e01044608a4837906d20ea4efc3b181cf05d6105c173802b069641e4213907b0fd6376a034c00d1f1e088c114906f1eb641b2006c0e300d2420c011806d000a1074006907281c701a4841802300da001415380f9265902d6029937680d301a42d085a320f603e4399406980d241ec210926320f20ebc19f83970f224a4c05a80e320de03b407c802300da0014110907320ce0b7483b829b087a0382076c0f900da0014407822120e241cc21e93e481c7038c18980b500d241ec210926320f20ebc19f83970f2603e4035802320d600147b19071051e)))) (q (q (ReplayFast.packedGroup 6 0x17cc67c40d9862a02b46e8818f07aa484a06bc5f70bde2b4206ac5ef1859031e2668e8a80e31a543488c2c80df1a4c8e0406d86da1c0a031c5f50661009e08b9110804b17c48ed4019804e0064012806f00da031c06b82bf03ea05ba012c4db01ae018c26780d909d2162c012821b0fe214f406a92f301da46844e9820300da05045f880710032009c17d81fb09aa3a4c721402580c603540128f171f420c122c5c06f00da17fa26dc31509b513a618a8663040606d44a684db899e00a406c8e82899f0364037806d0032009c0b784cf1bc611fa267c2030cc601bc036894d036a1cba101c4cf01aa018c41e82030609133e87b821a893705944a9421b80c60c1406a414180da086c7de81411f55080e46987f083170c6430c91a6828f062c79c818680c7018c22484e880c703540a382f92726018caaf80630cee4bfc2e98950828f018c10181470df6257a198c6931a6d080e06a82fd2026112424d414792d2035619880d5028e080c26788591086162c29884db225e08d477288528b17051c10184cf10860cc4264892c899f133c19884e980e2135c48e89c0899f0cc4274873e8407080c0a38331105e01b426b81628407051c19880d500da1a2408984cf1932126c4a688590406162c29e859d0cca21722cec523240d162e291865900e2199c25690cb1066114422f866905864f3c8d5884703c61ff43498e6d0e261fd41ab858b0b39133e08984cf00e2214442c937121e2214c48f807100de3dec8ca473f80da058a344c0d50662051c344807126e211a4036816300e201bc0128019025a434486390f10b4e214a344c4af09ae133c42c87d11299051e198806d0d1213240a34689827601b40128019025a2b8a333c07100de1cfc72143318d12044c06a939300da009400c88950662251c0968163095e20a2198c663112a03549c980631246126c497932712fa199c19888c8925f01b42668162924701b4491883d09be058a491c06d098e051a333c06f05da26dc18b806300e201bc19c877926a2117490c866712a90cc68d588050efa4f3c19d81e3055a0cc2414cfc10a46134c4a6468980da056c571883c81ab20a406a433180de01b481540d58d12035c06a83310cc601c403780631192258c19086c30d0a19bc60c8954923f12cc224894c8cc7198c49f48d38a7a26aa331c8d3272252b449c894d2722110448f85250cca198c49184b3240e14f478c90cb079643c490289330b8a24ba331c6652722198c903853d09923c62331c4c10cc5234e22493909177017ca50488f911e365c2ea8d00911f173c2e48cfa90ab193432186490c9e16fc973928a90a301b40b046c99842174461c456591a60b4c314862f1d6513861bb84e1241e1aa442a44e58d3a3fc2167c67309c901462bf81cf0b35006e16292410df24f6c3fa400981f2002402880828013006c07c8083003a007c1d385af0b6a057c36485650012185c35382cf065d1b2607c80831f2a16d453986c901da185a364c20d003e16d403d85e5057d12966c1823718b90ea693c927c835f0c5413b4009801256ea00dc15900361ad417e401b8b6a006c03dc31514b1006e17c820d094a11449b9801f15ee01ec00d8f9502a629cc1d4820100e62144447827f055a1b2422f849f035e059428d9437072635f46b489d90e6e08b445d85d70ba6338c67c8861199922ee6b48ae10baa22ea570cd9b1a5e21846b849d99ad21b744ec890f0e2527662eb85d319c633e48da8ccc911f16d435482bf0c2d21467ca8153032112969b9801d003e214425286a50b660b9c16744a590a205649b9801f0036223c21691fd278612942d9855313b1223e7ca885126e6007c57b801d02a600fc2d982e7041e036c0c8852f2a6521467ca85b782a621421d4ca7300aa0f0c1a285b701064944066815302b22cbc1d445b787860d146e08b3307862b842b2805514e601b44478345164216dc2da91eb08ae13345978121168607640118036968700248a04b33878631da597cb2126f24dec1c44b21a6f60e2a570c0550786020c1a2867900aa01b4062956515960bc2539c05314e64dca56dc08b0122423a552c6570cb2355a3dec7bd18b529ce1e89263039e0f1c9b88fa688cf2434247430b861630721b3c47300960d9a232c46708c90a8e151846124fd29c629a821488cb119401b41118c96044252ec05903f504d609a903494b31aac75b4a0fa3ca546204bc0971e19279e3308c5493b746ac8d8932093b301b400e807b01c2083416749d597122c0c3298cb6939f07aca7149cd88be129a4e5c88127d2232a4b5c96b16224a9a4e3c1ab085e495401993c2937b190c32685ba937726ec69785f9161126ee2fb85f515c126bea7c8b090be6366a4d0c1e30df122b629f88ac933b19ac29f875285c30b8419c499ba41e12bc4b244b5933612d4a598b689337280450484b1140912d625f84b51691265e18c922912a5265625f94229317115c0d184cd11ea24341a2848a930b11ec6184983895e3a2427d497f85fa057a4b7c31905921d744b7497b87ce38324bbc31905920b4c3a792410eb625be3bb935c92d725ac902496d8ba6175c640496b9caa07cc2cf49698cf60bf21a9d1e106a612a20e0c0d12aca19e493081c092cb4c34857411182221b3a4aed3531c621fba4acc31705e1254e18c8fea929f07b464f494b863a) (q (ReplayFast.packedGroup 6 0x3f0430f94110a0111362e985d71486333466c85d1169d050619885f11999031e257867b004611340a08457112a1234305884311e614ac47a85ab018e552c165873f08ce20f402a815c818f198406381290fa114ae22b8843060a14aa421c5b52b2d14ae55a82ec891b008c104848d11ea14ac1058009107a0572295c4570cee008c4649519035a160c421852b29811236104845700460c143d29597074e16bc24685370a562eea246c661091a44ac95884f70fe91e964de87a4912b11340a08457095e19dc25341418cf6175c0a0444d92da008c44a854f1156182c22648ab8a9e14f415b88d3041a232418b88ab2485234e011844c919326f417a42b78bae0ada455c3170d8e208c3be923e912b12bc444c6c7136521762a7844c8317199428e818a8d531aa430b45d18a4e521a250c4a10ba2308a42cca1b0ba22892428c8e1098e110c1c4919689c714f4271484b80ba1242423c54f0aa6552a40fcb270ba22cb23fbcb490ba22daa3f5cb570ba22e423e7cd870ba233d23cdcce10ba235623c8ca7d0ba2292a013ca6f004e3172371c1ad01c11a6608b9219241249143fe85930c5e3ea2300c6f90c024a3a303c20b08b9179e29193f08b13048c01b454d8a4a148c68744df8d1e496a267c68f0d22367224dc461105d02a6054838885ff04f47ba42e3a75238aa101c51f08a653cc9a3409781aa025c6798d09190e30bc5ea8cfb16aa080c66f82e319d221440da922314910b8e29f81ed29ad080e32b85230a9a0c8c336807110a6202c3ef8ce925f214f4297849b1ca5025e06a8b550d8e34246438c2f06562f541648cfb0cae0c8c33685350a9a0b8c257825d099e337c04b8a4905fe3d048d084df04050b8e06a8d0919f62f5461783230656153436382e3012e0bfc263918e8a9b17bc68242e381aa337c6438c2f17aa33ec17184cf8a4e11ee2218cd085c72d54164865700e2202c583921b25f2137c089895302ca29c212ecb3b0fbd081e2639196831f15344e6418b8a7e481a0a0c5d3243903561a5847b01aa0504103818b031e31fc9118a2f098219f471c87fb0a7e1d0463e418f831e488c25785391d12044c12e8a41140222242ad813284bb1e6c5a68f73028a04ca0c7c2c923561e440c782e30ffa04f43cd924104b9062e23d820705920d2c06a81410cd21b1c04b818b08ae38ac2639197166a044c26791d883170b2429c818b095e115c71591970226476429e881f027e22240a28a0083171b1c0c58e38840f0d2c23d80d5028230341038c272446286c1a884c11c99081e3348207095e115c7159197164e044c8ec82c3099f0b4c29e86e30e9d081e36385391032062e29e8e48828330c467e8c89028233d40c584c12889062e29c91ab272e1ff40da876514963fac0938165042a2b549e88b56828330c47158b57022625da06ac47b0696081c06a818b0ba60502141c1650a5e394a0a0ccd9190233b40a0879b031d062e06a834b08f6081c2e9818a84071fdc0a286de831f0b248d58e3913b61e4417187fd100a108c3b2877d21de453c94782830d31062e29a86c719b232045a7818f031612bc2b7853d11122574a6b93350226059412d8a711599062e33491ab126a4f3c88887fd100a059408987650efa29c40c58acc831f1b1c038818f040612bc2b7853d0bcd080e33480712842149c2218ccc831f195428f871312dd03561a5847b040e30a461180d5031e309c8d585230ffa080c59393df0b8217d40898846840701c410140d581aa14d43638589095e15bc29e854d0886133c3e745898cd201c4a10852708863082103c66900e230c467e8ce1040e51b467a91ab0a461ff4a1087651a7617d47f58ad519a6059425dc31506ab02b429d818c840f1b1c5ab82070bde341a103c669004e292c29a8071040e0d5467542078cd2114c28f929f0b12081a013c4bb004d11ee5eb8bcf17422ed423d8607179a1e6c9118a168c0f2f5c5d0847b0a722ed458c84571c56131c089848b23b214f4444447b976a181c29a8b1910b219943f586c706aa11ea3f5cbc90fd6009c50b447b858a2f24332865500e22f2c23d845310964a7a303d56b179a181c42cc5ef17a51d0619191af25f217b429e87411fd5214e29f933c90a304fc4cb853d0e8305943a0469981de1a62423c9d318411fae5e484bb142d036629d80d888f72f2428f8bca869711ec5da847b0696303223dc985063211ec5eb45cb9e7a091a076c5cd19ed035e06b80ed1599137e26f8b548a170c549cd44df83de2b4a04bc5390b961fac09384df1d4215bc02d84110a16051a00cc019012d119600c84648223006408847bd80321ef2233c01908cd0a8e00c82a2908700644c5405d8032017241ec019121920ce00c896a838300640e0473380321cca3cec0190f390ec600c83b084d3006413446cf80321b3a417c0192a0520a600c92bc801b006400647f58032566a3f8c0191ca9151600c854487d700641f547d18032553a21cc01908711cfe00c95648e0700649f346d1803222aa344c0190da1199e00c92a68cc70064785461980323942226c0190899178600c8c028b3b0064604458b80321782070c01901c100de00c803689d300648d644db86c228ea267c51f0a4e332a1b6c2c50ca62b32198c5f50bde333a10dc337045e0ab495442039a762a8a0c7d0bd185d050680c8cec81db) (ReplayFast.packedGroup 6 0x8d629c82348a530a9c17b45018cce4ab2260c63f05ed0cc6108829904ed002600484490661123600e8383091a301c32f8023240a192c322863f109512860ba803e85e3048c2a3425f96560c7459e402b8fe24812004c67b00120cc4015825f00460ec433c830505e10a8e25085cd0545097e19884d70cf2002422080230762097c41980330062118c08f8c3c84bf13046fb800900460cc41d884d70cf2197c21e825f240a22a44138667138201442aa81ad05e9097e9338df70046192c322825f00ba0572250c4a10a4e173469144e38b9a3632260c02b0012130419844d38422559ca1644c18b3e128e492859a894317346a5407d8b9a357a015c07d00120cc4956867726f6128401183b10cf60c1427b802a80fb01f419844a1878629cc97e449fa8fa12cc54b43d783520f5a247c73f1d291236011859f0b360e0c3f841d38c9a074a23ac27918ee167a237c36f2409119e011845d8b3e0dbc38141d383a6166a178c2f305e20144ada43318cf6029c004402b8af619dc32f80232aa200aca8b42a58be20f749dd42a38a461494688420b8a521aca004c00901da112410542918ba60a8c0e685cd0521082e00480ed08820834152800901da083433284410ba6073410585250cf2488c26b83310a7a14fc4e6844d8b9a35b2152c44d0ba60a8c0e6820b0cfa149440187970ac606d4152444d8ba60a8c26081cc88070adc198c5d30cf6073490382b98b9a3d4a15bc5d30a9a0732152c5cd197108362e9820c8547173453b424388ae12b2106c5cd1b31082e2e68d2a839b17346c040b388be02ca0e3c0350485058e2e681c681db174c2eb80ec824b057c0b181250105063e0c786b9208208a48a5418fa06a08a48a440c788ae13242474009818e05cc004417580fe23ea0b9c457099247a20a0c2ad004d031e004807d018d044615c8d3081c7174c6ac407d80460e8c26b937108ba082c151807d024a0572063c009087a044410580c701c600241d181410c9e4a2cacb87ed095e14f42fd85d90882184c0c787e1155e195456f923d026d05060048111041a031c33b867b0046112c07081ad03990446063800900460e8c2de887d0c16211c0a040c780120e8c33b80c70c9e12b2063c1110416002407181730fda0e8c063817484131bf45ef40c7895e17ec33d830508820f443098e431cfa117c18b94b9018e063e18a8026818f342c557867b060a195456f94210e3a18943cb89d50ac6063c57181b50226031c6538caf12ca307a0c7ca6114fa2a0c53689f9080629520bac3a3095505ce00483a3058e192c721414188960382088c009074621f433d83050cee0bca071c4490011031e2e98b3e80f705041988cf8804f09dc52e827a8013002422b80c70cee009c2fd82b70bb214f49978009004e17ec06382b70bb214f433d8e77060a52e418b82ec804f002433d820910a201ec01382b680f739dc266848c804f0024104867b00460c143d280270e7e115c03d40278cf60c140638677004e14f44ac8818804f002410487a50416115c33080c70cee008c01380e3232600dc03dc5390256124402d807b0321038e33083a70b5e0cbcadd84f71596021a013cf4f0b66128a004c0e30a7a031c00485fb0bb20ada004c2b7004e05d4104802302224a2c39f82e70012134a088c0c701c614f440c83170cee11340138175031e008c17882a50932055c16386450c6e119c417811102e605dc8e844678a7a20644b6846f08ea128440f84670d9111d64e98a5929d9119e29393df0be22772226c64b093e16e2152c2092b2e0e9c2d7844d0549009e071853d031e031c4b682b70cca206423784a1103e21642f38699004d05d607180c70cee26f427182b681c70adc347818f018e05d407185fb058225b43328e5f29721ff418e84a12482207c16884670b52174c62e44678b22119a071c1750bf6063c06380e30b6a390c228845f08ea1f3c3f5879b0bae33ac6838cfd0bde200223ac96d1cbe52e43fe831d2692128440f81f908ea4f7c2c784678bae30a20fcc51f0a463142071c1750c1618242fd818f018e19dc33d82f305ee0c1418b94b90f9e1fac3cd8523255e044c071815903f2390c325845c83f323cc2d593831e66330c197807f08cd038e4e693cb02ba118c7ca80e32a6505d60c786770cf6008c104817509de07e40d285b9092e0e9c004844d0a021fd42d982e709a51406add887509ed134e092815a889b008c353861727a60e4e01493ae83f3063c0ba81f90cf613bc3d281570b7a0e9c33b89bd05ee54640118acb01c20e4c0d481108727038451880ab01c507e633d84ef0cee26f417b87a502ae54642c185bd01960a6c1508a310c2e1aac1c992a903f21b520baca0f04121134255800902ea0ba40b14175889a283c10484ab0012063c063815d022645e40ba87cf0fd617043cd444d831e031c4b6867b060a11342698e5f233a20143be923f0c2a111c8c38087045640f2269c7cf0fd61e442f3879a88cf176c1108548831f063c26984430899063e0c7860b1112008c42e418f8886063c269844c834b192c2d784ac82eb06941148174831f110c0638677089a063c23387f70fd65014280854f11a608344de84e28a0308249e584ab141e1144004815d022639e2233c6c708ce153c469820d24ea2322233c44304121b1c2558a0f001215bc0ae851b0226))) (q (ReplayFast.packedGroup 6 0xd6c52142b7856e136a22dc5870e8101b622d806c8327064c27047db8d2e47f401f829b156915be32c856e854b1a4415246778cee24c2145c3af05151f460f682f08cab0c5432a474581be491a247c5fd0aee19a21c1c38306e2123a38acb6916ba2d341ad886c81ef03dc13f46c783560382105c6c70415181630287148b0b30fc1ee8c58805f00b4017858481871bf4061827a84c7098c3a2946284c31d1413047cf8a4a148c56b411180b204423ddc0fb089d1eae32b88108f4b13d46cf470d8e1a366a3cdc52318b91e4660a852318211d6e2938c448e834ec44734735ab9a4e1a26dca3d09b6290a386cc6b046e2c2236dd55518f11b3e3678d5706b60d7c69746cf86ba0d7c68a420b8d2e082a364c6430c9e1eea1a7c34f095104d609a90ea8d3356bc253449b947e292c29f8a4088db11b424d8036871700cc1c5467d8cfa16942d391988cfb458c2d1916a881310245444253a26e427412991528cd308dc1f446558d2e14bc9b6448f8fe2123a24fc49f0a4e148c69240d9a15e0c6c08980d88c3f3e5480745e7899a4dfa2ecc7350c323abc07045d19066029a2e2c52715b1164654885231529163e2928c328a572ca42918b2a89d30cac7a044e383da1e0a267c441014d12ce0f681eb1515127e68985251a99097e12f8b8887c703941f141a58c7e0692076c0ed111d127607287e8803f00b400f40a1839e0282018c033006111be35188c488d715f4237444d811a2b6a21ec6551549043e22d810e88071a942f243e98d2238f21ecc68f13190e7e2f7846a864b0d6c3d542698532227a00fc01f04d105360a683248143007c05042f18d2a4a7a15cc52711a90ade1af835d14990a8e6c885231ac507fe01f91fd03fe12b2148cafd0a462ba210fcc430a3a311206cc35701b1083630f9489290907365c1852316d904461398e6a81ab0e8c588857b2916187a03ec11101aa01f411a8449052208320b1c3770b3d044606a817300fb1a6406a844900fa008c0888833001219ec17e81cd043e058c004807d1622084c30980d50cf6002417e843d2b661734972839f07a2463a10fc02300fa035408888330066002433d82fd0062112468581cd1622084c0b1945b093a0f141e58463240a18fc256853d240e138c24f881882c7002433d82b702c507362f38b110cbe00242bd882710aa13a49d1411181aa10f4224807d00460bc40888619039a0024a2d820d080614fc05985d30899044606a844905e20a8c15c821f0bf6044210fc0d508920bc40e682b9001210f403e83150d52516c10684030a7e14f41ec81e3266207ec01a83ef2ada174c10f84b287b3002433d82fd0a550bc600480d505e219d41d186c885e3035403e82f1062a163c33a83a307b2160ca4b43d9a1a6009a088c00906560f64267867b05fa03541f494b9079617648c486690221163e33d800905fa01f4295c31504ee3e0c86242f1862a00241d182f089670024a2d92190ff646bc295858f097a12cc4ed8b3f0b8a2d022c7c7fb235e4d14295c0090d9e17448a68bef0b8a2fb2259cb7f16e62d943ed8b90822350842c78110893f00242e6839e893b0cac8b3918f233e16941cfc39f0939123631d885487d300241ec86da85e30b1c2de85831f06009a15bc11f09ae25fa0aed4071a1e14846a040e39962148c64f407d81aa112406a82b7046a057434c8b150fc22abc071800900fa55ca0c5c5391cea0ddc246864b05e21fc20aec0d5089205740718163056e1a6400480e328b603541519219295e062c3fd852b07d246bc3ad84b282bb1a6415b80e301aa0024151867d02ba127c0f1859f1242166a24fc2a3155e00242e6849e82bb516c0c594af152e2a3c2c88fc103c6044c2cf926302b9062e21e95cb24321ff49a494af152e51f44519207031614f4a988bd8856f038c10680d508920adc07182908e071d043a74291a4460a422fcc45323a9174600485d0856f035422480e30572110415b85f88d9f002460085c5180917465fc85c517ed12ce19093210bfa1694a3484bc893f12cc24f93eb16d912ce5fc84b317c90fa62e883e880fb138c259807c8bcf191427b926324090ae62e9867b057107362e981cc81c703540b980d50892038c06a92ad06d649ac2f380231a1600c436786668dab2d645b4852716b9038e06a844901aa038c1d18675095e179c22090c31a15038e06a844901c5063e5fd852317cd04de65b8523194d038e2f380d500120cac1ec80e3001219ec0fb82fd297220648c785fb07a2063a071c1370a46038a2f3c5e7089203522ecc0090bb117e65578adf0bf1179e06a89d70bcd1b3e028861e8d93184c3f185b88bcf195434c8adf155e202c8d780d50bf212bc36485e7026d1b261d191e90c9612aca4182c68d33110406a467d89ae0352332c70d27de32ea315c5f31b390f6600485d307b1127e3c187590caa4f3c24f869e8c3f19d494b45f9a84219a400485d3150e236458f45e78966038a2ecc5d31801133e2e984ce8ba317e42f88b0c87d334cc5ed8add19260fa461d45c18b822b142f88ad08b8317cc2fc8cce8b5f148467145ab88ae1e7a2d4c74f0eb6480a06ac89901a916469e78a8e8adf08dc318862b1c790fa611b83e88ac71b3c2dd454f8c120e9c2de40d5801219ec2eb80d48a9b2284a07851f15e10cc67b183308a572ab44e885f1157d) (q (ReplayFast.packedGroup 6 0x5bcac393af2b72184c2208d2d27a6117c13185c90baa085c0e685170a9a239c5ee4263a85e26f433b416f803e092c0fb80e91b9a1b0c30b843b088e02cc07082a702dd04c6098873482f303a400f8009100a098c14884cf02f208dc421426385220c743e74179803e1a743e7839b03d6098a055c95b0fc2007c3eb8ab3015503a600f8179093e03a447386d48b2b007c12588270752148c4624591963a148c58d458f9b06148c6aa454d9b12148c6ad45179892148c62f4415974a148c5d4431f8f36311a0fccb810a462daa00fc01f063e07e21cdcd570a46361218fc07d0f9e2c9418a851b10020a444928804852331342918c62843f49ac05341f9803e01f45768523160107865dc8523177905e6a8687e9191d03a6074875b186d03a6291858e81470c8c1908790805720ec44992a8803f197428d86c3003e00ac4168697014602ae0fc821e8147146c41686970fae146c416869712b61f8418e821b1a1500ae37f854c803f0c5400f8291100617ec40a85910a9a4d0c3aa87730146059422f802a81470c542c88abb003e0a4440a93430e9e4be43f787fa8057153428d85171b6a24a200fc803062a17142a68abb0a3604c401581e30b3e4dec1cd859b0702007cab3864b18c211740bb840703c100ae18a854d0b8a24a42fd88150b22146c34e86f90eaa1dcc015859b0c9615c4630859508ba0f5454d402b902a0c5435287231bee164437c92410eee1d543b9854d0b8a24a42fd83f709e21b0c28d869d0882111c309831f0f8a21e4310859507aa02ac0fa802b0fe2073c40684150faa16b444081790dee028c07480e706751f162e2844708820c7c30985910df249043bb87550ee6153449485fb09e21b0c28d869d0a4621cc3e285950c4318841e987fa8f8b1c8c6fb83f707aa02ac0fa802b0fe2073c40687d5082a16b444081790dee028c07481b70675105632e832f0f8902ae0558381082924a657f852315d5200e18a880305224e1c15688150b222aec2e2854d0a360b7c3fd860103c6167c22e888f82ee223a401c815062a2aec3fd8803055a4e1a401c8030b21205618a8aa70a462aa2401c8270c011846339865d0d2e4ab42bd836f291d142e59c852316791196337920e83c337cc0f0846482eb00fc0ba8f5709ed11be32f80ad0a16471c322846f2409142e35084e58a760c5476784ce86ab4aec92a425184a231c212ac65b04821a7c156875913a640e441d425184a236920d7c65b0d2a1a7c3b682f103c609045cf82ad045e06ba10dc9d302264d1c3a7924125f21ddc10d8b9e84a32e5412a86f90eb24904128425599820c7412a8b9f0eda1d94128c77704a218446c5425583c60954156822f049a06bc587425599820c7419b877d0cb6330418e8695066e18043bb81e324821d949a38b9f022608bc1aa869f04aa2c3c285881486ab08bc0f183550a162c3c11b8da086ab34d4401852709c90946660865b063a1a54947922b14fe488c6ae85230d3e0944a96825b161e0c541aa8815902a34d2128ccc1251e0ab41178251161e0c541aa8277134234d434a8b950cb61d643088803102a1a7a492c31d015a0d543bb92410eca4d1c98a8eaa86ab4a3c156835510760594494484b8c46214a2b2c6590ac91846308884a8317062c053484b889203b240ac5f11b4113967158d5c87ff0c7413143fd8d1e505213ac901266209d442581fa85ab045c27282d484eb09d40fb42af80fa08f2118c50d1291079e37a83fd07fe106c04880e7102a18740dc81e704620abc8dc46e388521b8a491c08f1ae924861f58a9f03da2a62315d4f715090fae54f8b08869718ac585403380424dcc1a581bf004200cc01a83d507d61b341d785dc869700849b9832b06960f7a48fd21f268d247626c815e921b0b0c19094ca8d33115c265867128620dc434c84a885a749049a482d291f717cc59b42eb86460baa169c2d30c5e500a473c2b3119f07a4196c8cf065a4fca470cb570df230c20f8c1f303e200da46cc2fb0ce60c1246acfef044644822d6c5ad0456088480a45ada062088c8ae448d854e40bc2d682e70919234e035809108324b7a464c191031a041c7b344b389662cfc0f48abc918b2ba40f48b6a9177018402d85e4915718242e148a388a64e021bac375014d0a9629082a49143078c178480787ce1e2420f880721cd098e1598262871700741c5489fa5c60fb2043c6fd01ee021a44ccabd29862bf244ad1a913ed19a68b1841f22d1199e2f9866883830dec1b581c10ccd223e29684071eed070640c81c1042121f629f9225215d206633c881890db337c2938cd090bb0ddc74648598bfa2e2242ac6590cb62d22428cb3f036a282a3ded2050b3601843de484bab7a52fa1b7c36f07021cfa423c0830fb1210e6b085231b1d20f60f681eb151920be18a8986904f07ac0f68590903f07b40f58a9290330b3417948118a7204ac45d854686f304ac1bc8546900b364c2918d649007362c2928d3490032e1c2918b708f9f32942918cb48b8b1f3c2e28ae68ff72c0c2918aee8fc332a43f047f79712148c5b947f59946148c65947ed88c200da3f5c0db01ba18323f4c5271939193e32787bc8fc7039c5e347e19936147464e415782ae274a3ebd3f516ce2da202ec05d0e8300d486e44e1a68e1f5c755400d93523ebc006427584ea2a8226dca5114b6) (ReplayFast.packedGroup 6 0x427402281831dea3be4137406d88fe02ba023d263201d00ee041910102fa447c036900f008e458402f80451dea3be401d856d22cd00ee04a80e50aae04ec051803b0182458c1da88f90dce1bac976872d037622dc0cc916922be10a43ce859d22a612748ad40c187823e740538512807700ec0728ef51df20fdc04f91dd0dea45a439688b68107447c036900f008a155c09d886f0e561ba496988f901060efc8b34083808a04ec2b3916921ca040c873406d808a011c8b08129014605bc2ab813b079a0c248728127223e0f2439592d3025a05c2023c129008a011c8b390e511d6155c09d900f223e0f24036872a808f4394022804701821e3c37a8083013e458c1fb83fb02610306022855702761cb41e4911e81070cfc1d680470aae04ec1ca88cb018210848b2916b223e0f245e1872925da184c04f915b07ee093c2189152808b04ec02283ab01d24584041810b07ee102c84e8047024a403c1e3916321ca04f404f86f30dde4b4c403881722d2120c880413d8216020c205909d0253039c88f412591f20394625410b8216447a08fc6e507ce04a2085c083021642740749161008a0eac09d811f22c60cfc092916711d6403c47c87c70dca092c3c48ee922d6184c09e915a824b03a48b080450106042c08f813b095e43940cb84ab0906440440b870f256e409c27894aa823f42741d5813b078a0f1c8f09167201e13c447c83290dca45a403a92e12202065481390e4821703a48b080451dea3be40c2818302f6447c3598c1b22020654307915b011a45ac077828904560a2c0f04083a1ca4594041810b22cd020e02283ab027623ac1e2900f0106458a085d0e522ca03a48b08045075604ec08583c722c6232c3c5878f25da47d440b910102f6447c84e804701ce3aea085d0e522ca403c0749161008201141d5813b07c642740bd911f22022bd40a740e9808a0eac09d83cd0782403c8b190e510d64594041c18f119642743c791f502f605c2022d341008901b6374939c808b020c022916100da04ec2778155223e403c87280eb0082042c07480790dca0f9c48282d9012d03a6041806d09de0554807804501d1042e041806d09de43940aa900f223e01148b08587077a0104075813b014601e437286e70f120f9c38f87bf00260d941fb8a312ac2458c3348bf4820f0b0c2d491fa810701b43e1916709f6028c092404580da020c0b78107070a011426c80a6808b01b4022953e820f047c8b1900f0276104484e840722ca0edc0c74083823e458c8b38083201e041c09d8411080e42740e69164820f047c8b183b500da028c686834722ca232c3c7872d223e22dcab091688107017c0518082808b047c036813b0216041c90090e522020fdc0ce8819102e1c3c96992ed0e5605e48b384ab095214f4338834928da3e8c88f8411213a011407394d7037105e68728107220204ec40b870f25da01b490083f7071605e42778155223e403c07584111b8a42720bcc0a31dea3be426c86711a2e54d40b3c5970fb1047e011806d00be20241a2838708de059c6fb80a3023e345c3ec416780da017c4048345070e1fc423783450146059c97282bf01be0a74433412d80be041c092812c8253205c872406d8276028c036812902f207e4518956122d2560c25588eb253a133424d41f9825205e48b283ab22c20d04234813b1e5a061484e804707f60d8c3c0873b0f121bb446588f903c3458c1e3900e82f301b40518425089e05e4264916682f301b42128129095e21fc1f6803500421b42094c86b02520f34807806d014621ec8b1848722ce122402f916502763bd477c81cd213a3ce41158c1b22b504a603680a310f6121c227842b0f8616f433e812180fa0942036c0a31dea3be4090812900da05e48b1842726fe0dcc02f848106fa47e44f3831503fa211a0bcc12926fe101c8b2911f0252459c1fb846921ca0ecc1a1813b072e232c4e591690f1e13c4214855523ea06ac0b8c817220104a61fb812882430fdc090812982f2447a090c1710bce01b40b8812102520dcc240837d03c2109c8eb91f90c1e008c2b141e1a2ce458c1d99151095219c404b41cd876a063e1a18419267623e20bcc46911d6121c8079161077a03ac020813b00f21b9437383e70e3e0d8c00987bf21c905c63b0853725621aac77a8ef918364b920a1c61322b504f6127825922a652ec89b413b8276447a02ecf8700b904ee09d80a30286403c872813d0fe6431a0a1c073028505be1e7827c826f053c375872d0de104c69d3916481d30ef48b040e3893245a2055c19721c9028e07c900f01f608ac8ad401f8156028c071801f01d208dc15990c881c7038c28540e9897a038e051801f0156038c09b87f502e21ebc3b340e3803e028c05583190d75028e055801f0a560b0c3c880e90146194a055c0e30156007c20a818f11ce1642071c1e1015702ac071801f054604dc3fb88e701d331942918c4e81c7146c16f81790ce61b0c11c80e9130e483c6e686850cba1a5c071846b0c2211046e0845f0262078c233888f0b3d04c600f824b026207340b784bd0a9a4fcc2e79241190a1ddc69441cd8a2e173c6138523184505be00f869d046e0ffc28588cf055a08ac1108617091a402a071c01f0b2a05bc2c780e3063e563c0fc416f803e092c0bc81f70a360b7c33986c3047203a44c3920f1b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x42035c00f22be0a540cc804522ce00348b280910076431c035900f00ca00f40758085a502053a035c00722c245a40518ef51df210a44068411079a004618a91dd089d001e007915f052a06640229167001a4594048803b218e04ec1ab84730082403c008800700d6458c041909d009e3a841e3894481070fec2b44011801a4594048804522ce003c8af8199052a0104807803b218e0044027909d01ce0fec39e9374809f0eac7ca4011801a4594048804522ce003c8af8199052a0104807803b218e11cc1ab91690022039c077909d22b6013c3c087890292458c1e3868d082644dc2cf849309d9013e0069165068200ec863847300960d9c1b1859307ee044489b4011801a45940488199052a010480783410076431c239804b02764b7c9ba8dfb0e121e14974872706c60fdc1fd909d009e303c12583011212456c00880f30732454a020c065077603ac9408040801f01148b39169001a459401d90c7014606b4214866322a6003c8b0804b08e60d04041900f00ca0eec07580410dce1ba438f836307f6427404985e122d602ac49140838076431c0229167001e45842399169001a459409d80a3010645ac3bf85e1213a02541fd856902024402041c03b001e45a40d680a30852198c0228083250a1672041d153051e00348b285e30bf600ec863916722c211cc1dc808322c60f1c354849319b9020e0a485a30c05003e023804522ce0efc075803b218e00f48b481ad014610a4331804522ce053c37392ed0106427404e800f04a5020e3738ac70dca4c6437480eb0076431c01e8065035a028c214866322a60c5c00691650276024c40685e10dc61674125916b25320a048ad8399124608fc7768011032a2692022c04522d212648b18083075e4582041d1690852020c2b380a3089e011400691650932458c208909d015e0edc8074045a2d212648b1800d22ca00ec02290c6810712648b1800d22ca00ec86383ab008b232c04490e4801b0034022808301c5011688f800d010a0112041d11f0336020c84e803b218e1094073800d0276028c1e2805721ca1c3c4cc92ed0aae04a422740838816020a044d1f71c19020e88f800d01463bd402283c50ec64784518817f041501d687387170f262fd2006c03b01824274044804f001a01d48b0840d078603a203ac00d069a10b405c910101ca45a40d0803b218e0404060909d22ce04ec484870500ea05b4278840b07d90036072916922ce458c01d90c70172440408080c1213a04ec041800d22c10226072916907aa403c04480eb223d0396060909d081603948b0842f0076431c05c91010202459c09d89090e0a01d49f184f102da067487240e58182003484e40b9818242740729169081610948b3911f07de156c01d90c702760cf41a3834d22c2458c23983ad0171039628681da8183459c01d90c70086447c07380e522d20304880850d2396458423990e505fe155c24140c1a23e03048b340e587aa039401d90c70086459c09d80a31dea039c0cd855b178e06ec1fb810b0e56458496e88cd22c60f1c07e40e5a01e039404440fd885a478422782ab041502268b291670076431c807803d0276028c212808901fa113c1d580790dca1e24435916722c223349d3916281fb00ec863803d02760fdc2058407213a45841dd81248113110c807803b01fa472c745808881fb155c8b3803b218e00f409d9161077611cc3984089889202240b38384801f003c0234013881e113c2988384801f00ec86380430276049447c87c707ee1b943738789158e03f48ad80610076431c09d861322d6046c2899163001e0cf40098edd033d046e8b5859710d6459408d91632a32475a08dc343001d03f61258061049e4ddc8a940e9868e41348f040998de64b4c02bc03b218e04ec02b400d801a00ec7d980a300b610341a3838d01323d6407480fd1aee07c43f8859a81d3103439c400d881a0f2c763800d0996029a057d0e5002f065c01d90c701fe019c0738043012204ec0518ef31dee38344cc870f25a647d42ab92ed158e1cac82a811d02360fdc1fd846922c201541e683872ac20cf48b481e7002d021609486f325a600ec863806d9c1a4392022c42501463bd477c8045201e0f4444e844f22d202bc84e804f00d90116042916301d603a437286eb0f121cb409d80a3023e45840a4916b0c2602ac093915b10520c04022411f884a04ec0518347079608c422791690aae43a2074c0eb0076431c01e916302760edc03c4085a2c600ec863813b220204040ca8085201e00f4075811f0e561ca437492b700f205b4074929c823f458c042900f01d600ec863803d22020654212813b014606ec2ab844f0756047c03c4085a202109401d80a307a2227422791690ad6021484e804f028d04a601d90c707ee102c82a909c824f04ec14e82a922b60c048af410b868e01541e690588183065401d90c702024394060900f01d61f940a6872122c205b4074c4f12395030601d84af02be4394863810102760c248b0890915921c12057c557223e00ec863813b0336039c0dd872b25a6448c87240858076431c021808b083e01ac2ab813b0202068488f80e710de2f0c483872904960a0495b816d010a13c411983f3038e454a041c8cd294e242202bc8d721c90106020814e808b06a48af403b9df23bd4022803b213a028c02b806d0076) (q (ReplayFast.packedGroup 6 0x15a023c0d901e62d3425e80e5008e2e0c35a84af01d60c54237898717022dd42f79433298a0112075c0e5008e2e0c18a898701d612f45ae8b7516b617c40238b830d6a12bc0798b4d0d220d6c9fb40f3a95a0362023c0d9167a52b402386c30ce6483c257825f0d8603945c4866b097a17f47959333103a0ab418a89872692185c01594dd0e29011e36185a1163a2604102804681d3537400f40e5897a03945c180a1152a08dc2f98b3d01d22e049bd81e307fe2e22074c07d170e175407440eba8660112074d4ad1699039603e8b870d8612f454a80a1046e537425e8577152a17cc00f80450cb221641f440e38bde12f206cc07d170d028606c80e301d2318c2e98c5d0142396c02240a181c603a463185d318ba4ab42bd80d924d60394234820d01424a32074d4ad01b1038e06c8c5f295a038a072c0d9001252b463140d981d203ac07280f318be03649bd40f38b9e309a075d4ef01d3029c07240e7895e485a072cc270baa3172071c5cd18c5036600f804503c652b490b86fb184e12bc5118b2b022e3fc41ab92ad0b9e317a05cc065150a2864381934680d7196c032c0b900d6038c0438064817302e406c8a0b018353bc0534065897a284c07280c1140617c403240e581c612f40728a07295a12d450086c3003e281486a92ad240a28342b885fd01ce280c1ad80e90caa27b2074c5f10d2215bc4fe40e78d2e14b44fe936d062a199c4f640e5941252b425a801f0a7e036450592ad141a48e49fc40c1803e281450980c114120d5c07288a7140d039636180d914161a5c296936d062a27b42f98064818312bc06092171421038e50580d98172175450040b9818202e2065c2710c2d030633d806a817352b450840b78bc612f205ac4591d2502be51f8a4707ba28ea055c2b5014744542cd409d897a17f45ce4099846e0ffa044c58518e9021e22490f7014d01b65b18b9d00da2df2042c65f2749020e4e78b0b03d22e4203cc3a30cea12b481986c90c8e192c2364075a5ee2322036c2a5097901ae03e8a1080cb27fc4fe801f140a282434a90d50e261ff403594ad096a4354504801f0d2a0e7400f8a0514121a5486a87130ffa01ac032921680d73c8c0354065836a4354257801f0d2a1c4c3fe806509aa01ae50891ab001227ea032c695003e06d486a871d0f2e28142578a0100ca280c91e806b140e2f841af806d141501ae34a81b50e3a1e5c0328a03247a14f403585d510a101b629e806b140e14fc509406b88de27b441886951aee12f422e823703c60acc8dc406586b65274192955917c211441ea853d2a62281a02bc45301b101165b48057188a32740228ae7003e086ca3d81ae80af311464e831d1aa1015613c8086809f1b0c025c66f1285011e2798006808b32746a68c4511ce2da2021c2b306424cca020ccb51b1e2c0463188e7170d00f62f9823705920baa01dc03b004619e41d882f28077008c32f803b0af600640e7820d001e13dcaa885008077006445e8f3b01a2073c0e09205003222f49348b468033167c9bd84a2801f003c2cf859b07860f3c9b8401780fa0bf4008c251047a3062007c3cd001e135c90283c726e1003e0299306801b032c14e9288800f447c003819b001a459401d90c70276003c8b0804b0022005c00c83ab07a20f14807916301d601e437488d28033003c8b08007001a459401d90c7003242741fd809920a90066008800d22ca001c20d819b0122015c87291f500ce1874075861e802f003c8b0803b218e459c23980171d420ee400391670ab614f44448cd6802f00348b28091001e4584003841b03360044020900f0076431c239834102760eac1e3839722c50046872800d22ca003c8b0803b218e001c7068011201e005c84e8f950076431c07f800d22ca106c09d83ab078e01d48b14011a3ea1bac05b800f22c204ec9ce400f800e066c01d90c70276003c1d590e501fe383438792d3158e1cac00880b70f320f240dc91670aae498c807815b007a0474158846922b613bc30a927a8023001c872803b218e03fc00783ab001a459420d819b012204ec77f882501d6456c0b4900e801f00ec863813b21ca003c807803d01d601e44bd86e4801f003c8b383cb001a459418480af213a104426684d9014e10da007c007033600ec863855b008e00f409b40078076431c02291670022001c807803d029e1b941f3806c800f01140069165000e10648b1803b078e003c8b0803b218e459c239800d22ca04ec872815f01fe4bdc041909c8023459c01d83bf201e003c1dc9160801f057c1844007808a459c00383bf201e00348b2804f015e4272003c00722d6003c8af804522ce00ec8638011201e00f40a786eb0e5a010a008c00722d6003c8af804522ce45a400691650076431c051805500ca0044143828d22b6006405a81ab226e44040af8101061245842c9834102960d9c39d870a80cb019c872405581de050a008c00722d6003c8af8199001a459404887950e4e0042021c199002304ec1808142800f003c8af8199008a459c0069165012200ec8638295000e4584008909d0086039c02a804700ca021202ac03b218e004484e80e7001e457c14a8199008a459c006916501220154807806525be1f948724055875600ec0039161008a028c02a815f01010046003916122d2028c77a8ef900d60eac214880d0822) (ReplayFast.packedGroup 6 0x40c250854900fe09b47ed85db25ea1b62016c457002a1a8ca0b815b071256ec34b91fd244609e427b82e90822128200ad22302b6052433c84570cc2016c00a802d012600bc2018650802b016c00a888506d2115c1bc80670246053c33c8661006e02a47b181d9060a082427b40a9829e052433c951680cf13247d9405b82e6005600a84570a8e14e418a80670292056c0a784570cc202a413f92f700b603dc3508ef110760e2207bcda30d6502a618a815b0cc202a497b884901ee1acc27b807f05d200fa07bc06702b6016c0a484570cc21a8477880ad071102a622b80670cf219845ef82971cae2f7c322935f2ba9027e054854680cf056c026c14f01d90056095831521b619e422b8661002a013403381d90b11019e0a480151d2a053c18289b0809b052400a8e95062a19e4330809f090a1acc02686811361013618a801502923a542c080350661005618a80f702be081c16c84570d4613fc2ee83f1091601340338015006a0cf42f2817b1ba60f843f381030e1e1b2c0e181c50a924d7c2cc40158d2e115c0b3816923da005401f416989ee1a5c33c8457095a13e48fe803f262e0ba403f85da82cf0fc427b86970cf20b642d08167095a47f401f82e92652152403f83e10386176c14288be82cf1a5c3228679093247b401f82e91082170a0afc31521b6056c0a4867908ae121c25493cb068a10ccad7838902be1a5c3ed95bb04ee0a8441a81ad0871057e3998e9482b708d4053814f899619e40a586a1241d052e18a85391d9d05260a581491f19052e0a4814f110a052a0a7c1492861052e03e815b08ae05242a382cd0cc2192433c805d062a14e491182cb0c9a0c140a582510662053c33e415b862a488c6de82cb059a115c0a48547025600dc1d280ec82ab2abc128942b243601b20a7c457029e0bb20a4c15505960b340ad8093006e0d140a4815505960b340ad8093006e19241c1874106d20d1447a92f70c9a19e418a8661060a14e40a583310fb1052e3d1814b0b71056e0ad82cb062a17940aa81fa82b70b3432480230705055616583151175053e33c841d095905360da86de829736a413b41498cf2115c26584a881ef4bdc07b8080828f1a7c90d8759058a0b5c0f48ab082870dec1b5873f0cbe0e8c2bd80a508d904f61d089150fda12a209dce451c8e1aca09bc6fd119104c64808f16825b146c245801e825304a410e8227223904a688c8221222d049e1af82d4824b1a7c3d587590c59047e08b856482371be405040fb9c3a1b0c31e91a0815f139c3628099a41e2364345402b80d602bc04c8a250326000401585cf144d00ae04c8a25015e01ac3378725217228740508a2d005628a2057c0af142a01ac87b80a1013228945148a1f10721b0c90b86bd095e173c51392ad145a0d5c0158a1d08de18444f79465144102be03582d90071026603586c30baa1af2035c07d1455010e2e98a2a805700ac510806b008500ae03e8a2b0d8617c429f83dd2816289c35a92ad095e0d5c0ef802a808701f451586c30caa27bc03285250be21a3c369920b00fa28ac36192170d7a53742578a1f29461ec2015d4dd143d004e00f871280030004523400d8cb60904178869f055a078c3b6847904ed000608d865d0d860004006802b149617f452286b5095e004c322856d1482261c8e391a1147e02bc4518a3c802700042fd802b02361b0c0218a4b0bfa291430b82bd0d6a240c337800d0cba48b42dd842701323b3c2b680130812374451840998d2e21d43ff4043801a00ac02a80010bf6046c361865d107e2c4430b8a4b0bfa2914481937b255a15ec92581f304e621ac17d83450e7e05d4236402b800217ec08d86c3107e010c015807a8087292c4f881eb145e286c2f98098801b00042fd811b0d8620fc18a89f10be6010c03d8a4b0cae17f4522866f0c2e0ab407d8a2f1a5a4ebcac38f130532003432590f72866098c00f83fd142d010e18a80010bf6046c361883f0057185c52585fd148a34b49d795870cde15ec006400180860c5402180550002292c5178a1b063a01ec2f78657023619740388987147e0474520847f0d060f7c92482a9156a1d34015938327c61eca08ec51d0a7e5242021c00100f615d44f8806511f6286a000c11b0d86292c08e89f1145e010c50b94dd00ca000451e411d8236021c361811d0d6a4ab425783571496290408d865508de28fc05794dd03be28f208eca4b02361b0c522865508de28fca6e8a3b21aa0a9208dc0a71492174c03d402b8c2600aa088c31d0435042e29a90f8820314842fc40438cda010a07ec69706a903ce17c891c81d712fca5b40d98a3e36ca052c5830c0d006e34a801a813f11841a74059862a1762019c32b0d2e00cc5d740398d860bec93d4001810e19cc90784af00022a8c35e8c0d06a207a408b93cc8003021c23a8469003e01c41628039022e486c00085c0807327c45598a2e800311bc1fb82c50b0e486c9a3847d0eae0d5c3c392050b3e11dca5d857f08aa07d43d6803900b20d9400087850de6029404f8257082d01ee6148b4f1902036467e831d0d762b3410d807b035d036606c8cfd19020c741b68cfd19020c7410d8315199a261c2d740d999f6002404b404b8d86012c06c40e58bfa0f4a06cc0d905fa1b0c26240d99622084c003807d2682548c5fe40258aee009202bd3490dba))) (q (ReplayFast.packedGroup 6 0x22c85481811e4a02f2049c08d011e21dc4348865110e06d4aae882b0cda03cc43140698016023404780690172024c43b886910ca38a43b287770d864f5c4a5882a8127002c049831300d202e434780bb11c60284361943312164f5c00f88f10be600ac32c94f4817701a40498313011a022c04783110ed206243b980bb136a17cc7038265277226b205dc00b00d202e4046808f06221d943bb87690ee61db434786c3017603a405f40bb926e252c05d40bf8122023c2f985e90c361a7a05dd3d710ad02e60468091011e26fc4a08887122e1a5418887690eda1d943b9877713ca17cc2f483390c36156434f406980fe00d405486b700d205fc0c080ba812700d405c818100fe024c05ec17f1d9d02ee0498ece817300d403f80a90cd619c42d0808b011e01a4852832b035214cc2538e4309aa3b62034c00b0d7202ec05c806910d20c7443240bb86420c8c47140b9918e0c744604069801601a405c808b011e02ec471802b036a425205dc08d011e3f14058d301112102a60058887122e0234047809fa60222e203fc0350016197499b809f0a1e19c42e540358016010c122824701be00d479940438016010a034c08d0122023c49589bf014221dc4da8e290be642ec2f5404380d22392005c0f700fe02a4226808b0122023c853800b21622b2c3ce400b812202a4045807f016242d407e882f210a03ec8598e23001602fc05d80bd011a1ae40218941122e269c4ba898f0632114c09c88610c0902c607e80f7105e01fc054844d01f6024404583d7216219c405884ab095a135423194b4816302440459085011e429c19380b1017e024404585a10b6a079485040fd812202a4045807f1c4a03f207bc82f00fe02a422680910116023c85380df01ba08ea054c0f7015103f618a94948153022c03f808f01f6239470b882f062a525405440f7905e4b2c07e8e5d013e03ec417807f011a024404590912126423435c804301ed03f641792ba81f720bc03f83150ce203ec06480dd0356113425d818d06a6135420440fb905e474205cc08b011e0be4851407f862a261c03f8dd30d8646840468091017203de48b89a7131e37fc3e0876d1e2222e205cc315130e371c03f8dd30d86468400f80ad01ee02e43e480fb12ce25e432c880b0be2267a07dc08d012214143e0876d01f6238c788889081f7023404885050f1a20843e0876d0a7e023c7148e7f11da23c446088ad0abe19cc4749013106d03de0468091011e24ac4c980a1008a485471440cd835a151205cc08d011e4be405c8927134e38a447b40b9a5f21ee40468091011e14142838e65122d02a68f0865d0ce23ee4256889f01ba14ca03fc18100fd020629a808100ff01fc416409fa5764e24929407f8122022c04786971ba6027c70b807f1c49027e6e995bd0d2e02b40498701049200fc06f93e28127374c048808f1e3e1afc4e38f2481030244045808f0102374c99b83db1c2d020622484d10102225c04388a50d6a171c189408189a2542404089c30a7a1a1c046808f012621a443288870137218c04ac66d2ab9024e046808f2602022647188c12932245a040c0890126045c02e8865010e0202049c08d011e024c438930111e1024e155853529ca081c0c1817d23961132044c08b011e20ac41b8f110ed206244578087109d0206045808f022e1d1c02e88fc80ff4e2407e406d810e2712033cf11116501767438f1080b717c44ef402f938a381c4ef4005805e115c0368315002a14e491180051022017402d81130086000c135830300fa019c195823d231e0efc81a406d80060cac2438315002a14e4911800508ae204402e804300060c0c0538097055e46241de903480cf00046438d0919e62f544868b5480bb0204078818c80b7010c9118003060601f411e84e88087052c35094dc800b00bc0bd812324460054001831508ae198402182bd000a345c17d82dd014e0bec27b87d900ba19d40764043805e05ec18a827f0256048c04a802d006e09ec0018ee100861b0c00a80a70e81010e8d080fd007d00be0018015062a00bc02d89d30085016e29c94e5009b005405340438a72115c00a8315013e0642017c53929ca01f4a499223060638ac22b854706ae54140878371121e064404d92f715c6294ca0c8a750a4a195c202401582e60052016d37d04fd005618a801504d603ec016888506ee488c264800308ae5414089807d171e32f453d8bff1b0a24346cf402d910a0ddc07d922300060c0c6b484c90ec2115c03e802d2a0a044c96d845b04a20cac11e815500da46341628088805b1324745811300fa488c0018303065608f489290eb231e051405c8042802b000c3b086970d463cb496d81be8007115c00184c9110a47a433c924e8007056c02685390006198433c801508ae07540ad941703f5000e911801502b619e422b86450d46000c01688ab00b645e4248402d802a488c22b86a302b609e427b802d22f20ba48a08490805b005491180030292056c01680350d2e191433c85c3034e38acaa58242805b115c017805b005a131c8a8405b8d2e191433c80cd1e4e13dc45582e903fd00be35186450cf2115c1038491005a45e4455402d8d2e19e4add88350485000e00186a30d2e488c00a82d908ae0e441d283a723fa56ec0168207092220d49948dd304f24b141f886cd09ee18d41f082e90836) (q (ReplayFast.packedGroup 6 0xee00881d30cbe4ab49bd857b101a101c1c081f502ea0cbc0524037802200dc956937b0996499201bc6c30c2e10ac0438c570c1900860109267180e11ac5f440118d8600dc31f868500220be401c4011806e18fc00386c30d0a0bec18a8dbd002100dea77846f240a1b0c05183070ce23a4c4f180070959005e04394ef003e011405080170b3648140f18357008e012c37c867312ae0be43ab92350f0e12bc99c831b105e298a00bc3150d8618fc342808700960be46de80870096001c008c0110af615f436183071b82464a008c57d162207c401b88bb0b3d001e588865f0076004406780db01ba06b42a992c1007e005c042807d047a0bf41078007012215ec051846c81231fac12885a52321021632f87bd05ea15ec10840178d8619c490b927b092a13cc0428514802300ec04380110af630d42aa86970121004601d8b11018a005c2cd857d062a2c44068807d0656006419882fd2b5e0042068c003062a2c4400b859f1176179400c841117d1005e01d8b1103c6031400b807d01b1005e043803b1622031400b80310aa9005e06f874508663cec17a8016818b1b0c338868509a613cc17b92b907f2185a01dc315010e00ec06280cf01a2034c2aa852f0a8900ee01d86fb01ce0bf41d880a681cf00ec37d80a709ae20cc007810902c100ee0738305014e20cc01d800f021201f4195823d026a010a073c64d014648143218649010e1b0c76783070d0a0bec39f836f05ce23cc57d82bd2ac1039634885f101750366128891313d6278445a80c71279032608d8046818f19ac07240318d2e139401840bf86420b0c3be87590dc20cdc3c18219240500e636193d7007102f605f80bd194252b42e78c7a817b02f405fc07d194902f605e866f278231ec04385d5193d02f66518b39003e304405e8ab7017e0bc42f885ef191611bc64f40bf9672078c9bd894e817b17cc17881e303de4dec64f4055862a015205dd21b0c5e1b5a05ccd2d0c2d02c606493af0bbd02a60a192ac813f1a7419d833704ce06643f1400b801628d204dc00b0379025600588248127002c77f409188be0212047cab929622bc2046c81f024d022625c8126810301f46bf8081295a33aa040c0810bae35fa040d0f70112007c6a4808101220232044ccaf011e02040488a6d00ee19bc04487252172347c6b580eb036a1f3438d94eb02a102060408d728123136435a808f8b9e35e2046c0871ad629b40448caf16fe022e0da811701161c644ca408b822e0b4a044c08901ce35fc25b92231a91022653684c3097e35fc87b8d6a810302042e98d7e810352b42ea8cea80ff08ac79b406d80fa2482035c4290d8d01a6043890e80bb007c1784043946e01940348a7b00ba010c22085d50001017602e844314a5019e492802a80bb2a040348a7b0bde019c02e8a6b0d26019432d852107ba1c443b8800514be0d84200406980ce01a42378a5280d30174535808714ea1474540869300ca196c42d85f107ba1c743c6818b14be18ac06c4067950227dc03288e700550176542806b00ca0c74162865313ee017410d8a5280bb01742f88a8080bb019418e82c50ca627dc033852700ba198452f4067863a06bc032405d8a4a29d418a820a80b719645db405780ae48ea021ca5314f62a0402d804314bd016e53d8657150217bc53a8a530a4a1a4434f87590aea001444a82d70f56044c1ab835d018e2922021c1ed057100be6178d29190d002e03e800b0086016c3a18749010e00ba02dc00b00b6220c021893b0116021c95289c480b7002c48880670ed21dcc02d897108de00ba02dc00b0086019c97c8695000a262432c8527101617d403640438016244400588b300b6220c4dc808d011e017408989d30085016e005808d011e22cc9808910806300c42e8404392e2149402d8e2e801702040054035822e2432005c069008600d4005808d011e022403f82f9012238a418e87650eee0cdc5d382b310ee06d44154091811a023c04f888680ff0234048808b1e9642b403f910e8113010c33980350016024404780a110ca022418b80932302158489382ef066a0774a2991848127022c04782f9005622340da82b303d209849ab4089811a0244049910f05f2022487d40938122023c0498751270a0acc8be40938122463417c912d011306d40154043806a002c0468091011606fc19580430112028448b88c10642444c8588f5d02fe0604048808f0d864db4a4a88fd15be23b448585750a4a3a62044c03500860cac0df808d0122022c04488dd06323fac88990b10ed205fc0c087730d864db44e48e0713c9022601a8043065606fc046809101160c7488990b100ff05fc0c08ece8087023404888e3128224ac46383230f6a1dac3b6878d104614142f695d3124d00d604680350a7a02a4021807f11c6231c3da8e31123101fe02180a9006a14f4046808f00fe223404a888a80ff002c01a853d0152010c03f8089011a023caae8e210cd619b40f181ef06264dec468407f811a023c04d8864808702a401a853d00160234034804310ca217c426805d0226024a034c00b10d2238c046808f0161010e054808d011e010c91780a0808702a40058043006a120c6e980690eee34a436182b31a3208e441b40698ce619740468091011e1d9436e8e290a0a23dc28485ca808700d42418042806b023c03f8069006a) (ReplayFast.packedGroup 6 0x268c0c58d470cb202042478d7a80bb31640408cad063a014c57c821b16f9014e5be8c5901022acc656404b8e9e46bc59d8e7e80870d7c000403b802232aa01bc01117d900bea568000805b0044629402980222992013c01116ed008e0088d668013008c00486af0076197c0fb80531bc60744061802f0c7218cc92b8009004e1abc01d865f03ee014c6f181d10186054c014802d01e23e1c53986330c76178417b8036807700bc00483d1005200ec79b82271dc500ee23880090d5a1abc3308137004e002401481531c6e089c720402f80123e5400480270b6e00ba01bc009004e056432e897e805f002435686af0cc201d2013c00906b2000400486ad0cbe1abc3538661004e3d141d983af1e9a3d0c475843702763a9473183f700ba38346f39054804f009c00080090d5a1abc3538435005e3d0c1dc8f4d11d603e409d8ea51cc6113c70683f70e1e4bb482a8f951c3500be004865f0cc247ba013c65f0cba1984224844300020e147a1807d0d9d002602186370c6600242df865d004e01846f64027808618dc31980090b7e00a432e822b1e623bbc2d38120804700a435386168013002402186330c7212a401b8449089600bc21480290d5a1a9c26b86170096206c01d400980521a9c30b82a703ae1ab40178429006e1124225804b054e00a432f86af0cba009c13b8023001201ac4908e971cf63b347648ed3066a0c2a021c05f008601ba02fc0290d4e185c115822904463b3470c8eee80970aa4066404380521a9c1fa8616806f010c00083bf0002010c257803700e237a201bc043095e197c31986610c7211c425480371b75010e0258df500be0004021865f0cc2012c56180291bba089c6e7404b8052012c03f805f893200ba025c0010096020c0148f31044a017c76d4083876e0002017c083045600ba041c083012200040178029077e3cda041c09101061ab432f86af0cba198404283850822110c51c4085812200bc0428097877a0002042c0290109024604883c5206502463198639094d02161158f2e810700bc014822b1e5100be3198639094e40cc1e280290d4e185c01785b500df01bc6ea406180fa01846ea407b88920002013c0290cbe1abc0e7802680e30ee41de8df480df00a411182211bb901862d38250804f009c0fb405f80c200a432f86af0cc207dc3a08de3071a1044016405d9e86104470d404b80e6010e0218fb11bd9010e1d783b71bd100ee32e82af1e7d00e603e8042805300e401483930cba0bf432f81f71da212cc543951101060c8479f40398c7600e414d829905e900e60148d2c806f017c404402f8cbe19740764013863a1fe2000c02f21ee0004009803700722d42000c037000200ec6414001806e0004615803b802600e6a19802e800300e4009804b006e00bc00886c300f60b3c9a18001248206d43bb8ba72866340a01cc013006e00bca198cee8027004c022802f0096011c048803b00f6007c03894e10d6a0004257811719e217bc05d4013812200ec03d804b005e01c40098b5719c2538468380010bde140a009c0910076004c00f804b0072335429f807b017a2154017807129c21ad466e8001095e17bc9364039812200ec03d8013003e012c0178071007231f4a7086b519ce000425785ef00b9015e29f8056807300e4048801f009600bca7086b5000212bc08b887c8073024401d807b0026012c42a801f16962cd403880e30a7e00bc389803880a30c7429f869f00de214c08e876d0c4a02dc18640398f96157ca7080008027025c048802f0096021417c852f05be004c956937b0af61844055401380f620f40008855003e00bc03886b500a212bc009869f0eee1d6447080c9007206d49ee8ba7154500e603880bd00722cd204bc82f005d0246017804b010a0be400080371a0633bc5a88cdb1906045c0da8133185502160258957005d013e2a781a5186900fe32c853f007d004e0178071002250cc3838012809700bc027804a80bb06d432b839c80a300bc00880d6809700dc6818bd119de00ec03d8c830096001419086570cda00dc0178acf0bee214c672845916a236c416181ef029a0002025c03717a200ec03d8d0319b62d4401b81ed073e33fa01fc45307b100ee008802e8073045c05d4037805e1724008807a805f01f40538b55005e33a403d803919e6147401b803f19a100de01b8ad31a120c546178b550a762494643403980f62d540178ce9088601a46688521007500de61780a716aa00bc674807b0bee07bc178851d0a4211ec679402f96aa00dc56980a700f607bc61786f924821ddc0178d08806f2d5401b8cd10d2e0c54053803900f600fe2fa803b8fa230ba01cccd110da14941358cf2806f029c04b8b551a0a01ec2f78961185e0c542a88003016602b430c827f0886078c02e4021808e2e7c050401180221b0c01c82390ce6483ca568475006e008406d80b900761faa010c037004200e400881d3010e197c025852d05be1844454857f018900de01c86c30ce6483ca56801103a6021c05880370096561c34b80b51eca00fa025c021010e474201fc6c3010e113c3dd95c4804300fc00895870d8600e4339920f09aa00845d9895703a6012cadc82f68097197c134805105d20694add87bc807f1b0c37d80990d860c1c00886fb03a61b0c6e68617268219fc01c8037007610acad985290c19)))) (q (q (ReplayFast.packedGroup 6 0x1f405b80b908a6196406180b5000e024c18e80a71066007400d80790241006e335899d0036207201fc08100fa02dc05c80c301d612f4053821f0126204c090831d058a15c4335803e80fb01f4082808701f1041625e80b90a3e01f40824107863a024a082c0ab010e014c0f782f1012501f604980b90a3e1964061808101de0c7418a853500fa202c34f92f90eb2138425e407d8102030c18e8069043612f2029c07d00a5009e03e8026820701f454f406980fa01a207fc07d028d027603e809c808301f402040fd80fa243a07dc07d08b503e603e89ae81ef01f436d40f380fa4e2a078c07d227103be03e949281d701f4a2040e980fa25ca073c07d1169038e03e89ea81bf01f460e40dd80fa32d206dc07d1a29036603e8b6281af01f469c40d380fa325a068c07d1a4d033e03e8b44819b01f459840c980fa2c8a062c07d16e1030e03e8cc4817301f46b040b780fa363a05ac07d13c102ce03e8aec816301f458040af80fa2b02055c07d1625029603e8b16814701f4664409b80fa34f204cc07d18f1025603e8d64812701f463a409180fa30fa047c07d1561023603e8bb0811701f4626408980fa244a042c07d1739020e03e8a98810301f46d3406b80fa19646c78da72926002c89c806a80ff35dc005407b98d217cc555407187aa1444005406f86b60002030c6a30bca56f40c64053997a2e3c0308c6b0f4a367c029807a80c31e94635865b00de002c29a806100e2148428f8d2f1aae086c71581130e1a247a030cc6b0f4a018463587a500f71aec584406f8a5e32f46b48b8f00f601fc6978d9f18d61e940378071000a149c6ab407f971e32f46cf8c6b0f4a086c5848cbd15662e3a03dc9af197a1a5c6cf804b00a501c6162869523460bc403a869f25f21d6418684e1049a0c54584406f997a01ec6c28b090d2a34bc4dd84f500e201bc6ab843d00b6468c3b68b8f192a0bc2038cd851a5e1484293800b1aae131c038406f80de38aa03dc9bb1a5e14945c783eb05e1014e635905f0d1e0c54002801f00a62e3c487800c80a731ac82f805280eb196c40540719b0a367c7458113171e01c43a7934718d501c65c792f9123631ac0b287ef197901be08992d5171d01ae22985230665019e34b804a80c3086c034405384362e3a004c00904e9012e004847e809300242d9403b801216c201bc009238d00d60048e828067002444d402d80121a22014c0090ca1009e5ce82c518f1008e004864b0c9d005e296800b8016014c030803a8017002c0298061004d002e005805309b2485c029400b80a602040118557005a005c014800b006d00a6016801700a600dc29c80290046020402994f1121900b60148023036a00b4040865b0bee00cc29c81ef0bee4d5c2d587788067155c347801f27b9008e0298033002e00dc01a85390066020402980230d8a137402582e28047008c02940358066005c0298049002200dc01a8d40809300cc00b808100162faa01ac0530d8a14d40148049010100ce0198035005a07bc040802900a6019c22280010112310cac78d4480cf00a401681ef006a019c044807a80cf17246a1403580a61b1429a802d03de17dc04084dd006a019c33990b880cf014c26e86b511b62fbc3208573101e39bc089835723fe0b5a01ac04b1f7d00ce016808115660282016c081005a00cc01a80050016018400b8bec80c3014ca56805f8baa000201ac02d15e600a40298035095e13542658001011a2b9201ac033011e2bc4016802900a62bcca568001103e07dc25f911a806743dc029402d80a6161c00b802d0d8a00d4085846f015e00ca01ac053005a1b1429a80290b0e005c0408a9d006a2b94024d36909a2012a01ac0530d8a064c26e84650d3100b60148587002e02040298035153a2bc401694eb121900d62c38081006a00140054035802e00dc0294029810200d44f98a69005207bcac7802a805300a4029403584960c540408035149e14ec033403593e60fdc5348005149e02043488a570a4e17c40158315005f0c74006400b803e0b0c190802f006a295c005875d0eee207474e9203066e0ce473f82850a82156c04a810501fe416a005c3210d1e196c92087130f0647ec0058113022a012419b825b13e6274c52785f114d101260db81b105861de43ba877b0ebe46bc3cb8e9d24064c8473f87990aba0a4c049400ba3f604543c1804903c62114190866d058604fc17083390a8607243bc875f1d3a002c22a88c30b1a15e4532937b14cd00d61908053121a48ac08b8777248200442718d40805f0c844c8804514c64da408b874f2482041c8d78777264239fc19b83390526066c21180ef013500b654e8ae513e600d4578401780a6004402980170d0e017c5798a651ade5334040802f1a3617c400284d11a82057408b94d100a635bc0178d1b0be21b1429a865b04ba0c74016402f862a14d44928c52802f017c00b8061005e014c3618af3000a08e400f8d4114ca12c4045402f805e014a030c01100a5005e0298af1002e359a02fc053002235bc473802c80bb249425e405380fa2df402f8d7103da35ec02f8d7100a6017468e82b9000a351a029c05315f1017e02e8d1d00be17c46bd405f98b22df402f805d010e50ac65681af063a020202fc05d010e50ac14f8c5900be09449bd81e305e22df202fcaf918b20174043942b053e) (q (ReplayFast.packedGroup 6 0x9602180a700a5006e077801500360c54010801f00ea1d24017802d000f0d5c1b08053255a167c09088a1003a03dc0448025000d00be2378441020d00b6077809b005e0242010c08700a61124021401ba076005400d802100a6010c224802c806b110c4f4402d802a007c0404021810e010200dc3570a460084047801b05e1008607785030072148c389873706ae03fc089801b160e46cc178808d05820acca09831705ea080411680730f4e025a00dc1e30b3e01b200ac01501d6005400d801d01fa17c40748007800e01fc2e8401b802a006c08680908037005400d810d0135006e00d8015021a036a00dc0150036043403480d0803702dc07e801b063a0434069401b88a61a6c00d812126f64ab40f1835700421edc10181650226085200ac01500a617bc00e4015816e00d4016801508de02d4052403588de02d4057402d88de02d4047401586ea087c00e859f0242078c0634013803e000ea77801300a6000c02f40138182000ea77800308ae1d8400a84c9005a21741bb88ef1cea058c72d812d022615c40f1812101d603bc03e8012805b05cca778121002a01b4a77801500a615cc264800308ae2214a828357022600749f08013803a03240418085019a027401e400380060044001801306ee029a009c003110a00d2001c5390006132c91b40038026000c089802d110a0d5c00e805300da4f8406b8e80805b488c0098003060a00e403681f725620412009c04d29ca115c24883571c56004c0298047014200a60f780b0802753940778053009a17dc22b849106ae53f471581a3130600e433c807106fe043c009928503de536c39f879f0a3a1de403180290ae20f943ee87590df2037c0da9356802735a433c80e7010a033439f80cf0026018c076802d007f00fc16d407181de014c2fb8d6901ba021406c85251b9648f43b8853d0a7e01c420040dd81de014c0f794db0a4a0244058c2c500a34c4c00e404da9ca000c041808f058a115c248835700a600740f69312804f020c081801c80430084086853b0042034c04d80b701f614ec048831d00ce14e406d84530a6a0344074869b0d46029c00d8121009a03aa010c05100ce1a4c28d85392076202c3dc8021004e040400e402780a214e481d802100ce022c05e8095063a009a028c51b00ce1a4c29c903b0d3e1df440592f90a76036404880d30136146c17882c50d625504947802f049a27a2013c51b0fbe188c08440218a6a019c3498539004e14fc02286590a3614ec06880a1021a202c97c80dd063a1ac4023802104820034178824d0161009e033853b0132026c042802700a601449059342804f14ec04d8027021b17c400e402780ce009c349851b00ba042e0f180188213470c00e40fb8a76014c07d853b00ce146c085810907ba0072084c53501de014c32b851b10161ee429c810d0212031404291d3008d043604c80a123a6022a084c51b0211042e06c8091021303c417840198032029a02bc51d0152015a03ec65b00fa36ba083c04300a500c601884da820b0004801410380a615d42f781030f5503e632b812481e3014c0f6800500d9035e0028083019e02143ee877d018734a406640778d1e0212000c077000102e62e78000815712e400040a989620002035c4f10aa9002e28c800a80cf14bc00540638d2e002a011c0232795018618a806080a3195c03140238c8e008a01ac011014d00ce28f887c8063161c15b4013863a1a3c05b851d00a10016066806b003a02740908005006a002c033803500161a5c0188d69010a1a3c05b880b25f21c4c40e80530aea033c18e8047062a117c05580130c4a19b4aa080c9045e00cc0a091a28027033c042831d016e1a3c0188d690e26207436987a900a61d4c3d082c90192000c00980c5036a156c47f803901520002055c0cf010a0c74311862f0ea60c3c29e8282806b02dc042868f006235a4067831d006a011c028c84b00a100d618a806b0bf600c4029803511be017a002c0050d2e02ac005406b819e00c46b48053010a02dc035800b0172011c066801d0186148406ac44301b1030e18e868f0e26202c26f81cb103a4be431286c109fa453a05cc06b0016033c0188d69010a1a3c05b811d063a0332035c01d0d2e033c0188d6900a6021434780b7019a0c7400287131016072c26f881d25f20f5403540058496012c002801e80d71b04312853d00d60c3a055c51f015502a61d184d722a24f1c064853d0cda152a026c0a901a900c602680e700610136026846f01b2002c29080cd010a1a3c05b903b018a114c04380cf00a2011a05bc01d0be617c42f7808301b211bc02940b58be60072002c005010502ae00280c481271b0c339920f04723732040c04701420ea4178407d858a0b0c046406b82ca49ca02ed1b3010900fe0bb800a803b01ac002803f003a03e426780ea803b00fc00e800b0186020405a852f062a00c407e805d012501e6033800a807f00fc035c0ab01860204049831d01861aec25e403f817212f404080c301260c7410d80d70a4e06ba00ec0b900fa007428f865901860204077803f0156202c97c84bd01260c741788c95234500fe04084f101e2147c06184bd021a059408380c3010203c432c80ef04aa3edc06b811300d6061c2399458803b020403e80b70172147c00e80f901fa015c2208ff4803b12f401f8b110102) (ReplayFast.packedGroup 5 0x11c4288005087e3fe4007801d0d7214fc2fd872f0bfe3fbc00d8751002e4e9c005400f80ce018c5c58011087e3fec01d801d00a2003c46a402180ce018c00680211715018e003805e8023001c008404180c60102034c0bb0c4e18a48de4067800e02e200dc00d005207dc065801a809300a430b401d8092007202ec1570039016e0b5801c806b00d400e405385d20072028c2e50039006600c8038808703d40c34021804200e2018c031008601bc097404180ce0102026c003070901261738048800b024c0024041905a001201fc99b000900f637d800480731ad4002403585f20012017c4eb000900b6337800480531b0c0024027895e48d40024011800a017c0088b3e804b0bec00e4023802a011a010c4d9000900769a0800480373b3c002401989a2001200ad0f70009003e18e8b2c801b00440024007a95a0016001801b003a001c0028083010a40ec00a801f0d1e1c4c3bb80c2800f0074003800d003e005417881e3003201b2003c00d003a007c003903b002a03bc04580a1011e1a7c08f8759007215940898021015207a407c87a7001e014a010c0ef294618c2006c01b003a007c003903b002a0084006802301de026434f80bf0119008e08f80390aca044c04480ef0046014c07880f8804719e458880a70762006426b883303e604f4231803f2af601ac011400d802a006c00e801f01de0b1418a802501c6017400681e3062e0abc0788b11014e166c9bd83b106621302012c31d035d0086012801a803b006c00e80c5004202cc012c0250115008600e8095018a006c04580f30d750076003801d01aa01dc00280870a4e009a00ec08700a6001c81d801500421d543ac876f00520264016808f03de3a0400e4029810e014c34a805b0d3e147c031804b005200d2010c08700a64d0c00d808700a6001c00a8099005a023c0f7802105a21f741c7402d810e1a3c029804b003a018c2ba851f03da1eaa010c74b0efa021c34780530aae07bc9db80f9022e046429382b3013d006e06780df058a02f4003801b010e014c010851f00c6012c05781ef00a1008600d80a30d1e40ec00a869f0eb2021c02980df2686033a00dc0df01461a3c067903b002a007c34f875900364d0c029401ba0760054051868f003e1a7c3ac80df019e042c37c4007803600b405780a30d1e033c05e903b002a0084017801f01a6202c3a48006805b006c051868f019e02f481d801501be4fcc3ac805b0d3e034c221801e8037006c0458095018a0b1418e80250ca602ca012c095063a005408881af01b6007c2908078803703bc81d8015003603340428005063a020c012802d0a4e504a016c44101b1))) (q (ReplayFast.packedGroup 4 0xfc0f180050082147c18a920d00be00e4257800101c2010c0b2800f00de52f48cd83dd14f1003e6988d21036600ca002c00500be0042002c0370016000402f801d000a008401482b3065a003a002c01b0016000400a8041003a00e4257865b002600ec29f88b1002e00d4002801f036a49b421f80250045006e033803100be006a018c05f007a00040338a770156045c018804112ca319a018c00100ce36640058b0503d20acc3008c668007000c018403f800604c201dc003008900a600188c4801300a40018008806f000ca874027805200fa012c029006d008e00194108043000c574401f8006296a00ec0031aa9006e0018d52802f000c5f1401180063562007c003188d002e0318cbf001600f4519400b8016110c0018cb10016003c05e800700ae0102007c003017a019c65c802d004e000408b8665001e007c034400f80ce006465c400b8006019c65c8cbb017a00b40138001022e324429380e48003001c011800b0042019c031800d171600e4428800f00020044309872e8023016c13c81288003018c006802100ca00044288025172200440298b2d063a00147f7400f80060034031885100ce2e2c0328b9116d6004416385bd034a14f42af87d30efa2e9c596400b80420194000802500ce018c0068b8b00722e4400a84970932) (q (ReplayFast.packedGroup 2 0x4cc48f94cb094a2262007ca7d14f227d4ac2802a8013006400d400380be006c01c8005005a00040208009009a003c017804b00aa17740378003004e30e2004c3150a760094056805d00120182007c03d062a483400d80110c12182c007945500b1004602482bb0f7651542c5804e801f515400d860b0c12) (ReplayFast.packedGroup 1 0x1c00680010016006c0028039095e017c0018009007a004c007811700d20d2c03d82c5063a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38532 : (runProg 6 (evenMask 217) (s38532,get4 s38532 0) p38532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h52 h64 h75 h78 h80 h84 h90 h93 h96 h104 h107 h116 h117 h118 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s38532 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,Z6795,(R u1 Z4 1)⟩,⟨Z917,(R Z4787 u90 90),Z917,Z917⟩,⟨(R Z1945 u40 40),(R Z5498 u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2839,Z6030,Z2839,Z2839⟩⟩,⟨⟨Z189,(R Z4240 u117 117),Z6898,Z189⟩,⟨Z1129,(R Z4899 u117 117),Z1129,Z1129⟩,⟨Z2171,(R Z5592 u96 96),Z2171,Z2171⟩,⟨Z3116,Z6248,Z3116,Z3116⟩⟩,⟨⟨(R u1 Z392 1),(R Z4402 u93 93),(R Z7322 u28 28),(R u1 Z392 1)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5296,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2316,Z5700,Z2316,Z2316⟩,⟨Z3388,Z6422,Z3388,Z3388⟩⟩,⟨⟨(R u78 Z687 78),Z4570,(R Z7646 u28 28),(R u78 Z687 78)⟩,⟨Z1757,(R Z5397 u90 90),Z1757,Z1757⟩,⟨(R u121 Z2547 121),Z5838,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,Z6658,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3885,Z6820,(R u65 Z23 65)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z4818 u93 93),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u7 Z1996 7),(R Z5521 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z6076,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z270,(R Z4288 u90 90),Z6965,Z270⟩,⟨(R u71 Z1169 71),(R (R Z5222 u93 93) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2232 107),(R Z5612 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3195 126),(R Z6304 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z470,(R Z4428 u96 96),(R Z7414 u80 80),Z470⟩,⟨Z1560,(R (R Z5323 u90 90) u117 117),Z1560,Z1560⟩,⟨(R u62 Z2356 62),Z5732,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3445,Z6478,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),(R Z4636 u117 117),Z7800,(R u7 Z720 7)⟩,⟨(R u107 Z1796 107),(R Z5419 u93 93),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2613,(R Z5864 u117 117),Z2613,Z2613⟩,⟨Z3675,Z6724,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4006,(R Z6847 u28 28),(R u1 Z39 1)⟩,⟨Z1049,Z4842,Z1049,Z1049⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R Z5541 u93 93) u127 127),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z2956 121),Z6126,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4315 u93 93),(R Z7069 u80 80),(R u7 Z315 7)⟩,⟨Z1235,(R Z5245 u96 96),Z1235,Z1235⟩,⟨Z2261,(R Z5645 u96 96),Z2261,Z2261⟩,⟨(R Z3235 u64 64),(R Z6346 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z550,(R (R Z4467 u96 96) u127 127),(R Z7512 u28 28),Z550⟩,⟨(R u1 Z1666 1),(R (R Z5347 u90 90) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2409,Z5762,Z2409,Z2409⟩,⟨Z3525,(R Z6536 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z811,Z4674,Z811,Z811⟩,⟨(R u104 Z1845 104),(R Z5438 u96 96),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2664 u116 116),(R Z5964 u75 75),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3741,(R Z6751 u75 75),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4192 u90 90),Z6871,(R u65 Z71 65)⟩,⟨(R Z1097 u30 30),(R Z4867 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5568 u93 93) u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6192 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4370 u93 93) u96 96),(R (R Z7198 u75 75) u80 80),(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),Z5266,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2282,(R Z5671 u127 127),Z2282,Z2282⟩,⟨Z3339,Z6380,Z3339,Z3339⟩⟩,⟨⟨(R Z596 u75 75),Z4508,(R Z7589 u28 28),(R Z596 u75 75)⟩,⟨Z1729,(R (R Z5369 u90 90) u117 117),Z1729,Z1729⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z5784 u117 117),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3579,Z6586,Z3579,Z3579⟩⟩,⟨⟨Z859,(R Z4716 u117 117),Z859,Z859⟩,⟨Z1888,Z5466,Z1888,Z1888⟩,⟨Z2732,(R Z5990 u28 28),Z2732,Z2732⟩,⟨Z3803,Z6773,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,Z6805,(R u1 Z11 1)⟩,⟨Z943,(R Z4792 u90 90),Z943,Z943⟩,⟨(R u104 Z1952 104),(R (R Z5505 u117 117) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u120 Z2857 120),Z6040,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z194,(R Z4254 u90 90),Z6919,Z194⟩,⟨(R u7 Z1139 7),(R (R Z5194 u90 90) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2180,(R (R Z5597 u96 96) u127 127),Z2180,Z2180⟩,⟨(R Z3121 u116 116),Z6260,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4406 u93 93) u117 117),Z7329,(R u65 Z421 65)⟩,⟨Z1459,Z5301,Z1459,Z1459⟩,⟨Z2332,(R Z5707 u127 127),Z2332,Z2332⟩,⟨Z3415,Z6434,Z3415,Z3415⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4583,(R Z7733 u28 28),(R (R u78 Z700 78) u80 80)⟩,⟨Z1761,(R (R Z5402 u90 90) u127 127),Z1761,Z1761⟩,⟨(R u52 Z2564 52),(R Z5843 u117 117),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3642,Z6698,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3982,Z6826,(R u65 Z27 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R (R Z4822 u93 93) u117 117),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5526 u93 93),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2944 57),Z6092,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4294 u90 90),Z6979,(R u78 Z290 78)⟩,⟨(R u71 Z1175 71),(R Z5228 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 (R Z2239 u75 75) 107),(R Z5625 u96 96),(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨(R u126 Z3202 126),(R Z6314 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z481,(R Z4440 u96 96),(R (R Z7449 u28 28) u80 80),Z481⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5330 u90 90) u93 93),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u126 Z2377 126),(R Z5737 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3470,(R Z6494 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z745 71),(R Z4648 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1814,(R Z5424 u93 93),Z1814,Z1814⟩,⟨Z2632,Z5874,Z2632,Z2632⟩,⟨Z3710,Z6732,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4022,Z6853,(R u1 Z43 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4847,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5546 u93 93),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2960 121),Z6136,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4322,Z7098,(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),Z5250,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2270 107),(R (R Z5652 u96 96) u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3318,Z6354,Z3318,Z3318⟩⟩,⟨⟨Z557,Z4482,(R Z7522 u28 28),Z557⟩,⟨(R u65 Z1694 65),(R Z5353 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2425,(R Z5767 u127 127),Z2425,Z2425⟩,⟨Z3531,(R Z6546 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z825 1),(R Z4691 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1853,Z5444,Z1853,Z1853⟩,⟨(R u52 (R u20 Z2670 20) 52),(R Z5970 u80 80),(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,⟨Z3758,(R Z6756 u75 75),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4203 u96 96),Z6885,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z4879 u117 117),Z1103,Z1103⟩,⟨Z2136,(R (R Z5573 u93 93) u117 117),Z2136,Z2136⟩,⟨(R u57 Z3022 57),(R Z6202 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4375 u93 93),(R Z7224 u75 75),(R u7 Z337 7)⟩,⟨Z1372,Z5271,Z1372,Z1372⟩,⟨Z2286,Z5685,Z2286,Z2286⟩,⟨Z3353,Z6400,Z3353,Z3353⟩⟩,⟨⟨Z618,Z4524,(R Z7594 u28 28),Z618⟩,⟨Z1740,(R Z5375 u90 90),Z1740,Z1740⟩,⟨(R u104 Z2488 104),Z5821,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3594,Z6602,Z3594,Z3594⟩⟩,⟨⟨(R u20 Z875 20),(R Z4730 u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1897,Z5471,Z1897,Z1897⟩,⟨Z2741,Z5998,Z2741,Z2741⟩,⟨Z3821,(R Z6781 u80 80),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,Z6809,(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R Z4797 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1963 104),(R (R Z5511 u93 93) u96 96),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 Z2913 120),Z6048,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4263 u90 90) u96 96),Z6929,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5198 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R Z5602 u96 96),Z2187,Z2187⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6280,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4415 u93 93),(R Z7359 u28 28),(R Z436 u75 75)⟩,⟨(R Z1471 u30 30),(R Z5306 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2342,Z5712,Z2342,Z2342⟩,⟨Z3425,Z6448,Z3425,Z3425⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4621,(R Z7740 u28 28),(R (R u78 Z704 78) u80 80)⟩,⟨Z1765,(R (R Z5407 u90 90) u127 127),Z1765,Z1765⟩,⟨(R u52 Z2573 52),(R (R Z5849 u117 117) u127 127),(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3649,(R Z6714 u75 75),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3988 u90 90),Z6832,(R u65 Z31 65)⟩,⟨Z1024,(R Z4830 u96 96),Z1024,Z1024⟩,⟨(R u71 Z2019 71),(R (R Z5531 u93 93) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2948 57),Z6108,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4306 u90 90),Z7003,(R u7 Z302 7)⟩,⟨(R u20 Z1187 20),(R Z5233 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2253,(R Z5632 u96 96),Z2253,Z2253⟩,⟨(R u126 Z3209 126),(R Z6322 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4448 u96 96),(R Z7465 u80 80),(R Z515 u43 43)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5338 u90 90) u93 93),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u126 Z2386 126),(R Z5742 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,Z6506,Z3501,Z3501⟩⟩,⟨⟨Z768,Z4654,Z768,Z768⟩,⟨Z1822,(R Z5429 u93 93),Z1822,Z1822⟩,⟨Z2656,Z5910,Z2656,Z2656⟩,⟨Z3725,Z6740,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4028,Z6859,(R u65 Z63 65)⟩,⟨Z1080,Z4853,Z1080,Z1080⟩,⟨Z2083,(R Z5559 u93 93),Z2083,Z2083⟩,⟨(R u121 Z2964 121),Z6160,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4347,(R Z7130 u28 28),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5254 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2274 107),Z5661,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3322,(R Z6362 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z572 u28 28),Z4490,Z7563,(R Z572 u28 28)⟩,⟨(R u65 Z1701 65),(R Z5358 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2438 107),(R Z5773 u127 127),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3564,(R Z6558 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z843 65),Z4702,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1862 104),Z5449,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u52 Z2680 52),Z5976,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3763,(R Z6761 u75 75),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4215,Z6889,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1113,Z4884,Z1113,Z1113⟩,⟨Z2149,(R Z5579 u93 93),Z2149,Z2149⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6218 u75 75),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4383 u93 93),(R (R Z7254 u28 28) u75 75),(R u71 Z361 71)⟩,⟨(R Z1390 u75 75),Z5285,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2295,(R Z5689 u117 117),Z2295,Z2295⟩,⟨Z3373,Z6408,Z3373,Z3373⟩⟩,⟨⟨Z625,Z4547,Z7602,Z625⟩,⟨Z1746,(R Z5380 u90 90),Z1746,Z1746⟩,⟨Z2507,Z5826,Z2507,Z2507⟩,⟨Z3611,Z6616,Z3611,Z3611⟩⟩,⟨⟨Z897,Z4772,Z897,Z897⟩,⟨(R Z1921 u117 117),(R Z5484 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2780 62),Z6006,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3830,(R Z6785 u80 80),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,Z6814,(R u65 Z19 65)⟩,⟨(R u20 Z971 20),Z4811,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1990 7),(R (R Z5516 u93 93) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2933 57),Z6060,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4268 u90 90),Z6950,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5206 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2220 107),(R (R Z5607 u96 96) u127 127),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u62 Z3181 62),(R Z6296 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z460,(R (R Z4420 u93 93) u127 127),(R Z7400 u80 80),Z460⟩,⟨Z1554,(R Z5315 u90 90),Z1554,Z1554⟩,⟨Z2347,Z5725,Z2347,Z2347⟩,⟨Z3433,Z6460,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z713 7),Z4630,(R Z7753 u28 28),(R u7 Z713 7)⟩,⟨(R Z1789 u43 43),(R (R Z5413 u90 90) u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z5856 u127 127),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3665,Z6719,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z35,(R Z3996 u93 93),(R Z6841 u28 28),Z35⟩,⟨Z1038,(R (R Z4837 u96 96) u127 127),Z1038,Z1038⟩,⟨(R u104 Z2058 104),(R Z5536 u93 93),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2952 121),Z6116,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4311 u90 90) u127 127),(R (R Z7043 u28 28) u75 75),(R u7 Z306 7)⟩,⟨(R Z1206 u56 56),(R Z5239 u96 96),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2257,(R Z5638 u96 96),Z2257,Z2257⟩,⟨Z3231,(R Z6334 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R Z519 u43 43),(R Z4462 u96 96),Z7494,(R Z519 u43 43)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5342 u90 90) u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z5748 u117 117),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3517,Z6520,Z3517,Z3517⟩⟩,⟨⟨(R Z779 u14 14),Z4667,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u52 Z1832 52),(R Z5433 u96 96),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R Z2660 u116 116),Z5956,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3733,Z6745,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,Z6865,(R u65 Z67 65)⟩,⟨Z1088,Z4861,Z1088,Z1088⟩,⟨(R u121 Z2115 121),(R Z5564 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6178 u75 75),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4364,(R Z7179 u75 75),(R u71 Z329 71)⟩,⟨Z1341,Z5261,Z1341,Z1341⟩,⟨(R u107 Z2278 107),Z5666,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3326,Z6372,Z3326,Z3326⟩⟩,⟨⟨Z592,Z4496,Z7575,Z592⟩,⟨Z1717,(R Z5363 u90 90),Z1717,Z1717⟩,⟨Z2458,(R Z5778 u127 127),Z2458,Z2458⟩,⟨Z3570,Z6572,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z851 65),(R Z4707 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1874,Z5456,Z1874,Z1874⟩,⟨Z2722,Z5982,Z2722,Z2722⟩,⟨Z3780,Z6768,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z163,Z4228,Z6893,Z163⟩,⟨(R Z1125 u118 118),(R Z4890 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2160,(R (R Z5586 u93 93) u127 127),Z2160,Z2160⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6236 u80 80),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4392 u93 93),(R Z7269 u75 75),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1430,Z5290,Z1430,Z1430⟩,⟨Z2306,(R Z5694 u117 117),Z2306,Z2306⟩,⟨Z3382,(R Z6412 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z651 u93 93),Z4559,Z7622,(R Z651 u93 93)⟩,⟨Z1753,(R Z5392 u90 90),Z1753,Z1753⟩,⟨(R u57 Z2521 57),(R Z5831 u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3616,Z6638,Z3616,Z3616⟩⟩,⟨⟨(R Z913 u84 84),(R Z4783 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1930,Z5489,Z1930,Z1930⟩,⟨(R u62 Z2792 62),Z6018,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3854,(R Z6790 u80 80),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R Z6796 u28 28),(R u1 Z5 1)⟩,⟨(R u20 Z922 20),(R Z4788 u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1949,(R Z5499 u117 117),Z1949,Z1949⟩,⟨(R Z2848 u56 56),Z6032,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z190 u84 84),Z4247,Z6900,(R Z190 u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z4900 u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2173,(R Z5593 u96 96),Z2173,Z2173⟩,⟨(R Z3118 u116 116),Z6252,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4403 u93 93),Z7323,(R u1 Z398 1)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5297 u127 127),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2318,(R Z5701 u127 127),Z2318,Z2318⟩,⟨Z3390,Z6424,Z3390,Z3390⟩⟩,⟨⟨(R u78 Z695 78),Z4571,Z7654,(R u78 Z695 78)⟩,⟨Z1758,(R Z5398 u90 90),Z1758,Z1758⟩,⟨(R u121 Z2548 121),(R Z5839 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,Z6660,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3886,Z6822,(R u65 Z24 65)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z4819 u93 93),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u7 Z1997 7),(R Z5522 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),Z6077,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4290 u90 90),(R Z6972 u28 28),(R Z271 u14 14)⟩,⟨(R u71 Z1171 71),(R Z5223 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2236 107),(R (R Z5613 u96 96) u117 117),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3198 126),(R Z6308 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4430 u96 96),(R Z7416 u80 80),(R u78 Z473 78)⟩,⟨Z1566,(R Z5325 u90 90),Z1566,Z1566⟩,⟨(R u62 Z2360 62),Z5733,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,Z6480,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),Z4644,Z7822,(R u7 Z722 7)⟩,⟨(R u107 Z1799 107),(R Z5420 u93 93),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u52 Z2619 52),(R (R Z5865 u117 117) u127 127),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3677,Z6725,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4010,Z6849,(R u1 Z40 1)⟩,⟨(R Z1072 u117 117),Z4843,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5543 u93 93),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z2957 121),Z6128,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4316 u93 93),(R (R Z7072 u28 28) u80 80),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R (R Z5246 u96 96) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2262,(R (R Z5646 u96 96) u127 127),Z2262,Z2262⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6348 u80 80),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z551,Z4472,Z7513,Z551⟩,⟨(R u1 Z1672 1),(R (R (R Z5348 u90 90) u96 96) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2411,Z5763,Z2411,Z2411⟩,⟨Z3527,(R Z6538 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z814 1),Z4675,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1848,(R (R Z5439 u96 96) u117 117),Z1848,Z1848⟩,⟨Z2665,Z5966,Z2665,Z2665⟩,⟨Z3754,(R Z6752 u75 75),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z88,Z4195,Z6878,Z88⟩,⟨(R Z1098 u30 30),Z4876,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5570 u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3018,(R (R Z6194 u28 28) u75 75),Z3018,Z3018⟩⟩,⟨⟨Z334,(R (R Z4371 u93 93) u96 96),(R Z7204 u75 75),Z334⟩,⟨(R Z1364 u28 28),(R Z5267 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2283,Z5681,Z2283,Z2283⟩,⟨Z3341,Z6386,Z3341,Z3341⟩⟩,⟨⟨(R (R Z597 u75 75) u80 80),(R Z4510 u127 127),(R Z7590 u28 28),(R (R Z597 u75 75) u80 80)⟩,⟨Z1734,(R Z5371 u90 90),Z1734,Z1734⟩,⟨(R (R Z2480 u40 40) u64 64),(R (R Z5785 u117 117) u127 127),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3589,Z6588,Z3589,Z3589⟩⟩,⟨⟨Z864,(R (R Z4718 u117 117) u127 127),Z864,Z864⟩,⟨Z1893,Z5467,Z1893,Z1893⟩,⟨Z2735,(R Z5992 u28 28),Z2735,Z2735⟩,⟨Z3805,Z6776,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,Z6806,(R u1 Z12 1)⟩,⟨Z958,(R Z4793 u90 90),Z958,Z958⟩,⟨(R u104 Z1954 104),(R Z5508 u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 Z2858 120),(R Z6042 u80 80),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4255 u90 90),Z6920,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5195 u90 90) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2183,(R Z5598 u96 96),Z2183,Z2183⟩,⟨(R Z3123 u116 116),Z6264,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4407 u93 93) u117 117),(R Z7353 u28 28),(R u65 Z422 65)⟩,⟨Z1461,(R Z5302 u127 127),Z1461,Z1461⟩,⟨Z2334,Z5709,Z2334,Z2334⟩,⟨Z3420,Z6436,Z3420,Z3420⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4584,(R Z7734 u28 28),(R (R u78 Z701 78) u80 80)⟩,⟨Z1762,(R Z5403 u90 90),Z1762,Z1762⟩,⟨Z2566,Z5845,Z2566,Z2566⟩,⟨Z3644,Z6700,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3983,(R Z6829 u28 28),(R u65 Z28 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z4824 u93 93),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5527 u93 93),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2945 57),Z6100,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4295 u90 90),(R Z6992 u28 28),(R u78 Z291 78)⟩,⟨Z1177,(R Z5229 u93 93),Z1177,Z1177⟩,⟨(R u107 (R Z2240 u75 75) 107),(R Z5626 u96 96),(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨(R u126 Z3203 126),(R Z6316 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4443 u96 96),(R (R Z7450 u28 28) u80 80),(R u78 Z484 78)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z5333 u90 90) u93 93),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u126 Z2380 126),Z5738,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,(R Z6496 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z746 71),Z4650,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,(R Z5425 u93 93),Z1818,Z1818⟩,⟨Z2651,(R Z5895 u80 80),Z2651,Z2651⟩,⟨Z3712,(R Z6733 u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4024,Z6855,(R u1 Z44 1)⟩,⟨Z1076,(R Z4848 u127 127),Z1076,Z1076⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z5547 u93 93) u117 117),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z2961 121),Z6138,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4326,Z7100,(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),Z5251,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2271 107),Z5655,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3319,Z6356,Z3319,Z3319⟩⟩,⟨⟨Z559,Z4484,(R Z7530 u28 28),Z559⟩,⟨(R u65 Z1695 65),(R Z5355 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2427 u43 43),Z5769,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3534,(R Z6548 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z828 1),(R Z4692 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1855 104),Z5446,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u52 Z2674 52),(R Z5971 u80 80),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3759,(R Z6757 u75 75),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4204 u96 96),(R Z6886 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z4881,Z1105,Z1105⟩,⟨Z2141,(R Z5575 u93 93),Z2141,Z2141⟩,⟨(R u57 Z3029 57),(R Z6204 u75 75),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4376 u93 93),(R (R Z7248 u28 28) u75 75),(R u7 Z339 7)⟩,⟨Z1376,(R Z5273 u117 117),Z1376,Z1376⟩,⟨Z2287,(R Z5686 u127 127),Z2287,Z2287⟩,⟨Z3355,Z6402,Z3355,Z3355⟩⟩,⟨⟨(R Z620 u14 14),Z4528,(R Z7596 u28 28),(R Z620 u14 14)⟩,⟨Z1741,(R Z5376 u90 90),Z1741,Z1741⟩,⟨(R u104 Z2491 104),(R Z5822 u127 127),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3595,Z6604,Z3595,Z3595⟩⟩,⟨⟨(R u20 Z877 20),(R Z4732 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1899,Z5481,Z1899,Z1899⟩,⟨Z2743,Z6000,Z2743,Z2743⟩,⟨Z3823,(R Z6782 u80 80),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3877,Z6810,(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R (R Z4798 u90 90) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1965 104),(R (R Z5513 u93 93) u96 96),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6050,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4264 u90 90) u96 96),Z6931,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5200 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2188,(R Z5603 u96 96),Z2188,Z2188⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6284,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z440,(R Z4416 u93 93),Z7364,Z440⟩,⟨(R Z1472 u30 30),(R Z5308 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2344,(R Z5713 u117 117),Z2344,Z2344⟩,⟨Z3427,Z6452,Z3427,Z3427⟩⟩,⟨⟨Z705,Z4623,(R Z7745 u28 28),Z705⟩,⟨Z1771,(R (R Z5408 u90 90) u117 117),Z1771,Z1771⟩,⟨(R u52 Z2576 52),(R Z5852 u127 127),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3651,Z6715,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3990,Z6835,(R u65 Z32 65)⟩,⟨Z1025,(R Z4832 u96 96),Z1025,Z1025⟩,⟨(R u71 Z2021 71),(R Z5532 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2949 121),(R Z6110 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4307 u90 90),Z7024,(R u7 Z303 7)⟩,⟨(R u20 Z1193 20),(R (R Z5234 u93 93) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2254,(R (R Z5634 u96 96) u117 117),Z2254,Z2254⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6324 u80 80),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z516 u43 43),(R Z4450 u96 96),(R Z7470 u80 80),(R Z516 u43 43)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5339 u90 90) u93 93) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2388 126),(R Z5743 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3503,Z6508,Z3503,Z3503⟩⟩,⟨⟨Z775,Z4655,Z775,Z775⟩,⟨(R u52 Z1826 52),(R (R Z5430 u93 93) u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2657,Z5918,Z2657,Z2657⟩,⟨Z3727,Z6741,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4030,Z6860,(R u65 Z64 65)⟩,⟨Z1082,Z4857,Z1082,Z1082⟩,⟨(R u57 Z2089 57),(R Z5560 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2965,Z6168,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z326 71),Z4352,Z7138,(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5256,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2275 107),(R Z5662 u127 127),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3323,Z6366,Z3323,Z3323⟩⟩,⟨⟨Z586,Z4491,(R Z7568 u28 28),Z586⟩,⟨(R u65 Z1703 65),(R (R Z5359 u90 90) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2440 107),Z5774,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3566,(R Z6560 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z845 65),Z4703,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1868 u116 116),(R Z5450 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 (R u20 Z2681 20) 52),Z5977,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,⟨Z3764,(R Z6763 u75 75),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z141,Z4216,Z6890,Z141⟩,⟨Z1114,(R Z4885 u117 117),Z1114,Z1114⟩,⟨Z2151,(R (R Z5580 u93 93) u127 127),Z2151,Z2151⟩,⟨(R u121 Z3048 121),(R Z6220 u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4384 u93 93),(R Z7259 u75 75),(R u71 Z363 71)⟩,⟨(R Z1391 u75 75),Z5286,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2297,Z5691,Z2297,Z2297⟩,⟨Z3375,(R Z6409 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z626 78),Z4548,Z7605,(R u78 Z626 78)⟩,⟨Z1749,(R (R Z5381 u90 90) u127 127),Z1749,Z1749⟩,⟨(R u57 Z2509 57),(R Z5827 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,Z6620,Z3613,Z3613⟩⟩,⟨⟨Z909,Z4776,Z909,Z909⟩,⟨(R Z1922 u117 117),Z5486,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2781 62),Z6008,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3833,(R Z6786 u80 80),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,Z6815,(R u65 Z20 65)⟩,⟨(R u20 Z973 20),(R Z4814 u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1992 7),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2935 57),(R Z6062 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z247,(R Z4272 u90 90),Z6960,Z247⟩,⟨(R u71 Z1163 71),(R (R Z5207 u90 90) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2221 107),(R Z5609 u96 96),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u62 Z3188 62),(R Z6298 u80 80),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4422 u96 96),(R Z7407 u80 80),(R Z461 u14 14)⟩,⟨Z1555,(R Z5317 u90 90),Z1555,Z1555⟩,⟨Z2348,Z5726,Z2348,Z2348⟩,⟨Z3434,Z6464,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z714 7),Z4631,(R Z7756 u28 28),(R u7 Z714 7)⟩,⟨(R Z1790 u43 43),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z5858 u117 117),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3666,Z6720,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3998 u96 96),(R Z6842 u28 28),(R u1 Z36 1)⟩,⟨Z1044,Z4838,Z1044,Z1044⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5537 u93 93),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2953 121),Z6118,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4312 u90 90) u127 127),(R Z7046 u75 75),(R u7 Z308 7)⟩,⟨(R u120 Z1212 120),(R Z5240 u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2258,(R (R Z5639 u96 96) u117 117),Z2258,Z2258⟩,⟨(R Z3232 u64 64),(R Z6336 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z546,(R Z4463 u96 96),Z7500,Z546⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5344 u90 90) u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z5749 u117 117) u127 127),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3519,Z6524,Z3519,Z3519⟩⟩,⟨⟨(R Z780 u14 14),Z4668,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1833,(R Z5435 u96 96),Z1833,Z1833⟩,⟨(R Z2661 u116 116),Z5958,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3735,(R Z6748 u75 75),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,Z6866,(R u65 Z68 65)⟩,⟨Z1089,Z4862,Z1089,Z1089⟩,⟨(R u121 Z2117 121),(R (R Z5565 u93 93) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6180 u75 75),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4366 u127 127),(R Z7185 u75 75),(R u71 Z330 71)⟩,⟨Z1353,Z5262,Z1353,Z1353⟩,⟨Z2279,Z5667,Z2279,Z2279⟩,⟨Z3328,Z6374,Z3328,Z3328⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R Z4498 u117 117),(R Z7578 u28 28),(R (R Z593 u75 75) u80 80)⟩,⟨Z1723,(R Z5365 u90 90),Z1723,Z1723⟩,⟨Z2461,(R Z5779 u117 117),Z2461,Z2461⟩,⟨Z3572,Z6576,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z853 65),(R Z4708 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1876,Z5459,Z1876,Z1876⟩,⟨Z2723,Z5984,Z2723,Z2723⟩,⟨Z3782,(R Z6769 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z178,Z4232,Z6894,Z178⟩,⟨(R Z1126 u118 118),Z4892,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2161,(R Z5588 u96 96),Z2161,Z2161⟩,⟨Z3071,Z6238,Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4396 u93 93),(R Z7301 u80 80),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5291 u127 127),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2308,Z5696,Z2308,Z2308⟩,⟨Z3384,Z6416,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z683 78),Z4560,(R Z7633 u28 28),(R u78 Z683 78)⟩,⟨Z1754,(R (R Z5393 u90 90) u117 117),Z1754,Z1754⟩,⟨(R u121 Z2535 121),(R Z5833 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3618,Z6644,Z3618,Z3618⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4784 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,(R Z5490 u117 117),Z1931,Z1931⟩,⟨Z2825,Z6020,Z2825,Z2825⟩,⟨Z3858,(R Z6792 u80 80),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,Z6797,(R u1 Z7 1)⟩,⟨(R u20 Z926 20),(R Z4789 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1950 u40 40),(R Z5502 u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2849 u56 56),(R Z6034 u75 75),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R Z191 u84 84),Z4248,(R Z6911 u75 75),(R Z191 u84 84)⟩,⟨(R u7 Z1135 7),(R Z4903 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2175,(R (R Z5594 u96 96) u117 117),Z2175,Z2175⟩,⟨(R Z3119 u116 116),(R Z6254 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4404 u93 93),Z7325,(R u1 Z402 1)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5298,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2319,(R Z5703 u117 117),Z2319,Z2319⟩,⟨Z3412,Z6426,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z696 78),(R Z4576 u117 117),(R Z7691 u28 28),(R u78 Z696 78)⟩,⟨Z1759,(R (R Z5399 u90 90) u117 117),Z1759,Z1759⟩,⟨(R Z2556 u117 117),Z5841,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3635,Z6664,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3895,Z6823,(R u65 Z25 65)⟩,⟨(R u20 Z982 20),(R Z4820 u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5524 u93 93),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2941 57),Z6080,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4291 u90 90),Z6973,(R Z272 u14 14)⟩,⟨(R u71 Z1172 71),(R Z5224 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 (R Z2237 u75 75) 107),(R Z5615 u96 96),(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨(R u126 Z3199 126),(R (R Z6310 u28 28) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4432 u96 96),(R (R Z7444 u28 28) u80 80),(R u78 Z477 78)⟩,⟨Z1574,(R (R Z5326 u90 90) u127 127),Z1574,Z1574⟩,⟨(R u62 Z2362 62),(R Z5734 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3447,Z6484,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z723 7),(R Z4646 u127 127),Z7827,(R u7 Z723 7)⟩,⟨(R u107 Z1805 107),(R Z5421 u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u52 Z2620 52),(R Z5868 u127 127),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3707,Z6727,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4017,Z6850,(R u1 Z41 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4844,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 Z2071 104),(R Z5544 u93 93),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2958 121),(R Z6130 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4318 u96 96),(R Z7078 u80 80),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),Z5247,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2264 u43 43),(R (R Z5648 u96 96) u117 117),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3302 126),Z6350,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z553,Z4473,Z7515,Z553⟩,⟨(R u65 Z1689 65),(R (R Z5350 u90 90) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2415,(R Z5764 u117 117),Z2415,Z2415⟩,⟨Z3528,(R Z6542 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z817 1),Z4687,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1849 104),(R Z5441 u96 96),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u52 Z2668 52),Z5968,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3756,(R (R Z6754 u28 28) u75 75),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4199 u93 93),Z6880,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1101 u30 30),Z4877,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2126 121),(R (R Z5571 u93 93) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),(R (R Z6196 u28 28) u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4372 u93 93) u96 96),(R (R Z7217 u28 28) u75 75),(R u7 Z335 7)⟩,⟨Z1368,Z5269,Z1368,Z1368⟩,⟨Z2284,Z5682,Z2284,Z2284⟩,⟨Z3351,Z6392,Z3351,Z3351⟩⟩,⟨⟨Z599,Z4516,(R Z7591 u28 28),Z599⟩,⟨Z1735,(R (R Z5372 u90 90) u127 127),Z1735,Z1735⟩,⟨(R u104 Z2482 104),(R Z5788 u127 127),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3591,Z6592,Z3591,Z3591⟩⟩,⟨⟨(R u20 Z866 20),(R (R Z4719 u117 117) u127 127),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1894,Z5468,Z1894,Z1894⟩,⟨Z2738,Z5994,Z2738,Z2738⟩,⟨Z3806,(R Z6779 u80 80),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3874,Z6807,(R u1 Z13 1)⟩,⟨Z961,(R Z4794 u90 90),Z961,Z961⟩,⟨Z1957,(R (R Z5509 u93 93) u96 96),Z1957,Z1957⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6044 u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4259 u90 90) u93 93),Z6923,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5196 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,(R Z5600 u96 96),Z2185,Z2185⟩,⟨Z3124,Z6268,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4408 u93 93) u117 117),(R Z7355 u28 28),(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),(R Z5303 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2336,Z5710,Z2336,Z2336⟩,⟨Z3422,Z6440,Z3422,Z3422⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4586 u127 127),(R Z7735 u28 28),(R (R u78 Z702 78) u80 80)⟩,⟨Z1763,(R (R Z5404 u90 90) u117 117),Z1763,Z1763⟩,⟨Z2567,(R Z5846 u127 127),Z2567,Z2567⟩,⟨Z3645,Z6708,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3984,Z6830,(R u65 Z29 65)⟩,⟨(R (R u20 Z991 20) u28 28),(R (R Z4825 u93 93) u127 127),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R u71 Z2016 71),(R (R Z5528 u93 93) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),(R Z6102 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4298 u90 90) u117 117),(R Z6995 u28 28),(R u78 Z293 78)⟩,⟨Z1182,(R Z5230 u93 93),Z1182,Z1182⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z5630 u96 96),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u126 Z3205 126),(R Z6318 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4444 u96 96),(R Z7455 u80 80),(R Z490 u90 90)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R Z5334 u90 90) u93 93),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u126 Z2382 126),(R Z5739 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3472,Z6500,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z751 71),Z4651,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,(R Z5426 u93 93),Z1820,Z1820⟩,⟨Z2652,Z5902,Z2652,Z2652⟩,⟨Z3713,Z6735,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,Z6856,(R u1 Z45 1)⟩,⟨Z1077,Z4849,Z1077,Z1077⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5549 u93 93),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2962 121),Z6148,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4330,Z7104,(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),Z5252,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2272 107),Z5657,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3320,Z6358,Z3320,Z3320⟩⟩,⟨⟨Z561,Z4486,Z7535,Z561⟩,⟨(R u65 Z1698 65),(R Z5356 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2428 107),(R Z5770 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3550,(R Z6554 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z830 1),(R Z4695 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u104 Z1857 104),Z5447,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z5972 u80 80),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,⟨Z3760,(R Z6758 u75 75),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4206,Z6887,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R Z4882 u127 127),Z1108,Z1108⟩,⟨Z2143,(R (R Z5576 u93 93) u127 127),Z2143,Z2143⟩,⟨(R u57 Z3031 57),(R Z6208 u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4379 u93 93),(R (R Z7251 u28 28) u75 75),(R u7 Z340 7)⟩,⟨(R Z1388 u75 75),Z5275,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2288,Z5687,Z2288,Z2288⟩,⟨Z3359,Z6404,Z3359,Z3359⟩⟩,⟨⟨(R Z621 u14 14),Z4536,Z7598,(R Z621 u14 14)⟩,⟨Z1743,(R Z5377 u90 90),Z1743,Z1743⟩,⟨(R u104 Z2497 104),Z5823,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3596,Z6608,Z3596,Z3596⟩⟩,⟨⟨(R u20 Z879 20),(R Z4768 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1919,Z5482,Z1919,Z1919⟩,⟨Z2744,Z6002,Z2744,Z2744⟩,⟨Z3824,(R (R Z6783 u28 28) u80 80),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3878,Z6811,(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R Z4799 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1975 u118 118),(R (R Z5514 u93 93) u96 96),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6052,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4266 u90 90),(R Z6934 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5201 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2216 107),(R (R Z5604 u96 96) u117 117),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6292,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z450,(R (R Z4418 u93 93) u127 127),Z7367,Z450⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5309 u117 117) u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2345,Z5715,Z2345,Z2345⟩,⟨Z3428,(R Z6454 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z707 7),Z4624,(R Z7750 u28 28),(R u7 Z707 7)⟩,⟨(R Z1787 u43 43),(R Z5410 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2585,(R Z5853 u117 117),Z2585,Z2585⟩,⟨Z3661,(R Z6716 u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3994 u93 93),(R Z6839 u28 28),(R u65 Z33 65)⟩,⟨Z1030,(R (R Z4834 u96 96) u117 117),Z1030,Z1030⟩,⟨(R u71 Z2022 71),(R Z5534 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2950 121),(R Z6112 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4308 u90 90),Z7026,(R u7 Z304 7)⟩,⟨Z1196,(R Z5235 u96 96),Z1196,Z1196⟩,⟨Z2255,(R Z5636 u96 96),Z2255,Z2255⟩,⟨Z3229,(R Z6326 u80 80),Z3229,Z3229⟩⟩,⟨⟨(R Z517 u43 43),(R Z4452 u96 96),Z7490,(R Z517 u43 43)⟩,⟨Z1614,(R (R Z5340 u90 90) u96 96),Z1614,Z1614⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5745,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3505,Z6512,Z3505,Z3505⟩⟩,⟨⟨Z777,(R Z4659 u117 117),Z777,Z777⟩,⟨Z1827,(R Z5431 u96 96),Z1827,Z1827⟩,⟨Z2658,Z5930,Z2658,Z2658⟩,⟨Z3729,Z6742,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4031,Z6862,(R u65 Z65 65)⟩,⟨Z1083,(R Z4858 u127 127),Z1083,Z1083⟩,⟨(R u57 Z2091 57),(R Z5561 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6172 u75 75),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4356 u117 117),Z7154,(R u71 Z327 71)⟩,⟨(R Z1312 u28 28),(R Z5257 u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2276 107),Z5664,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3324,Z6368,Z3324,Z3324⟩⟩,⟨⟨Z587,Z4494,Z7569,Z587⟩,⟨(R u65 Z1704 65),(R Z5361 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2451 u127 127),(R Z5775 u117 117),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3568,(R Z6566 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z847 65),Z4704,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z5452,Z1871,Z1871⟩,⟨(R u52 (R u20 Z2682 20) 52),Z5978,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,⟨Z3776,Z6765,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4224,(R Z6891 u28 28),(R u20 Z160 20)⟩,⟨Z1119,Z4887,Z1119,Z1119⟩,⟨Z2157,(R (R Z5582 u93 93) u117 117),Z2157,Z2157⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6224 u75 75),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4390 u93 93),(R Z7262 u75 75),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1392 u75 75),Z5287,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2299,(R Z5692 u127 127),Z2299,Z2299⟩,⟨Z3376,(R Z6410 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z629 78),(R Z4551 u127 127),Z7612,(R u78 Z629 78)⟩,⟨Z1750,(R Z5390 u90 90),Z1750,Z1750⟩,⟨(R u57 Z2512 57),(R Z5828 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3614,Z6628,Z3614,Z3614⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4778,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),(R Z5487 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2789 62),Z6014,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3835,(R Z6787 u80 80),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,Z6817,(R u65 Z21 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z4815 u93 93),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R u7 Z1993 7),(R (R Z5519 u93 93) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2937 57),Z6068,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4274 u90 90),(R Z6961 u28 28),(R Z268 u14 14)⟩,⟨(R u71 Z1165 71),Z5214,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2223 107),(R Z5610 u96 96),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u62 Z3191 62),(R Z6300 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4424 u96 96),(R Z7412 u80 80),(R Z462 u14 14)⟩,⟨Z1557,(R Z5320 u90 90),Z1557,Z1557⟩,⟨(R u62 Z2351 62),Z5730,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3441,Z6468,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),Z4632,(R Z7763 u28 28),(R u7 Z716 7)⟩,⟨(R Z1791 u43 43),(R (R Z5417 u90 90) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2611 u118 118),(R (R Z5859 u117 117) u127 127),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3668,(R Z6721 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4002,(R Z6844 u28 28),(R u1 Z37 1)⟩,⟨Z1046,Z4839,Z1046,Z1046⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5538 u93 93) u117 117),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2954 121),Z6120,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4313 u93 93),(R Z7049 u75 75),(R u7 Z309 7)⟩,⟨(R u120 Z1224 120),(R Z5241 u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2259,(R Z5641 u96 96),Z2259,Z2259⟩,⟨(R Z3233 u64 64),(R Z6338 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z547,(R Z4464 u96 96),Z7501,Z547⟩,⟨Z1659,(R (R Z5345 u90 90) u96 96),Z1659,Z1659⟩,⟨Z2401,(R Z5752 u127 127),Z2401,Z2401⟩,⟨Z3521,Z6532,Z3521,Z3521⟩⟩,⟨⟨(R Z782 u14 14),(R Z4670 u127 127),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u52 Z1834 52),(R Z5436 u96 96),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2662 u116 116),Z5960,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3737,(R (R Z6749 u75 75) u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4046 u127 127),Z6868,(R u65 Z69 65)⟩,⟨Z1092,Z4863,Z1092,Z1092⟩,⟨(R u121 Z2119 121),(R Z5566 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6184 u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4367 u127 127),(R (R Z7189 u75 75) u80 80),(R u71 Z331 71)⟩,⟨Z1358,Z5263,Z1358,Z1358⟩,⟨Z2280,(R Z5668 u117 117),Z2280,Z2280⟩,⟨Z3331,Z6376,Z3331,Z3331⟩⟩,⟨⟨(R (R Z594 u75 75) u80 80),(R Z4500 u117 117),Z7581,(R (R Z594 u75 75) u80 80)⟩,⟨Z1724,(R Z5366 u90 90),Z1724,Z1724⟩,⟨(R (R Z2475 u40 40) u64 64),Z5781,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3574,Z6577,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z854 65),(R Z4714 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,Z5462,Z1879,Z1879⟩,⟨Z2729,Z5986,Z2729,Z2729⟩,⟨Z3783,Z6770,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z182,Z4234,Z6895,Z182⟩,⟨(R Z1127 u118 118),(R Z4893 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2162,(R Z5590 u96 96),Z2162,Z2162⟩,⟨(R (R Z3094 u28 28) u64 64),Z6240,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z387,(R Z4399 u93 93),Z7309,Z387⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5292,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2310,(R Z5697 u127 127),Z2310,Z2310⟩,⟨Z3385,Z6418,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z684 78),Z4562,Z7637,(R u78 Z684 78)⟩,⟨Z1755,(R Z5395 u90 90),Z1755,Z1755⟩,⟨(R u121 Z2541 121),(R (R Z5834 u117 117) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,Z6650,Z3619,Z3619⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4785 u90 90) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1933,Z5492,Z1933,Z1933⟩,⟨Z2836,Z6026,Z2836,Z2836⟩,⟨Z3859,Z6793,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,Z6799,(R u1 Z9 1)⟩,⟨Z928,(R Z4791 u90 90),Z928,Z928⟩,⟨(R u104 Z1951 104),(R Z5504 u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2850 u56 56),(R Z6036 u75 75),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4251 u127 127),(R Z6917 u80 80),(R Z192 u84 84)⟩,⟨(R u7 Z1137 7),(R Z5193 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,(R Z5596 u96 96),Z2177,Z2177⟩,⟨Z3120,(R Z6256 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4405 u93 93) u117 117),Z7326,(R u65 Z418 65)⟩,⟨Z1458,(R Z5299 u117 117),Z1458,Z1458⟩,⟨Z2320,(R (R Z5704 u117 117) u127 127),Z2320,Z2320⟩,⟨Z3413,Z6428,Z3413,Z3413⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4582,(R Z7693 u28 28),(R (R u78 Z699 78) u80 80)⟩,⟨Z1760,(R Z5401 u90 90),Z1760,Z1760⟩,⟨Z2560,(R Z5842 u127 127),Z2560,Z2560⟩,⟨Z3641,Z6672,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3966,Z6825,(R u65 Z26 65)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z4821 u93 93),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5525 u93 93),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2943 57),Z6086,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4292 u90 90),Z6976,(R u78 Z287 78)⟩,⟨(R u71 Z1174 71),(R Z5225 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 (R Z2238 u75 75) 107),(R (R Z5616 u96 96) u127 127),(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R u126 Z3200 126),(R (R Z6312 u28 28) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4439 u96 96),(R (R Z7447 u28 28) u80 80),(R u78 Z479 78)⟩,⟨Z1579,(R (R Z5328 u90 90) u93 93),Z1579,Z1579⟩,⟨(R u62 Z2365 62),Z5736,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3469,Z6492,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z725 7),(R Z4647 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1808 107),(R Z5423 u93 93),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u52 Z2623 52),(R (R Z5871 u117 117) u127 127),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3708,Z6730,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4018,Z6852,(R u1 Z42 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4845 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5545 u93 93),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z2959 121),(R Z6132 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4319 u96 96),(R Z7097 u28 28),(R u71 Z319 71)⟩,⟨(R u57 Z1244 57),Z5248,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2269 107),(R (R (R Z5649 u96 96) u117 117) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6352,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z555,Z4474,Z7516,Z555⟩,⟨(R u65 Z1692 65),(R (R (R Z5351 u90 90) u96 96) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2423 u43 43),Z5766,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3530,(R Z6544 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z823 1),Z4688,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1851 104),(R (R Z5442 u96 96) u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u52 Z2669 52),(R Z5969 u80 80),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3757,(R Z6755 u75 75),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4200 u93 93),(R Z6884 u75 75),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1102 u30 30),Z4878,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2128 121),(R Z5572 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),(R Z6200 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4374 u93 93),(R Z7220 u75 75),(R u7 Z336 7)⟩,⟨Z1369,Z5270,Z1369,Z1369⟩,⟨Z2285,(R Z5683 u117 117),Z2285,Z2285⟩,⟨Z3352,Z6398,Z3352,Z3352⟩⟩,⟨⟨Z615,Z4523,(R Z7593 u28 28),Z615⟩,⟨Z1736,(R Z5374 u90 90),Z1736,Z1736⟩,⟨(R u104 Z2485 104),Z5817,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3593,Z6600,Z3593,Z3593⟩⟩,⟨⟨Z869,(R (R Z4720 u117 117) u127 127),Z869,Z869⟩,⟨Z1895,(R Z5469 u117 117),Z1895,Z1895⟩,⟨Z2740,Z5996,Z2740,Z2740⟩,⟨Z3820,(R Z6780 u80 80),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R Z6808 u28 28),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R (R Z4795 u90 90) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1961 104),(R (R Z5510 u93 93) u96 96),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6046,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4260 u90 90) u93 93),Z6926,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5197 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,(R Z5601 u96 96),Z2186,Z2186⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6272,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4414 u93 93),(R Z7356 u28 28),(R u65 Z431 65)⟩,⟨(R Z1470 u30 30),Z5305,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2339,Z5711,Z2339,Z2339⟩,⟨Z3424,Z6446,Z3424,Z3424⟩⟩,⟨⟨(R u78 Z703 78),(R Z4587 u127 127),(R Z7737 u28 28),(R u78 Z703 78)⟩,⟨Z1764,(R Z5406 u90 90),Z1764,Z1764⟩,⟨(R u52 Z2572 52),(R Z5848 u117 117),(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3647,Z6713,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3986 u90 90),Z6831,(R u65 Z30 65)⟩,⟨Z1023,(R Z4826 u96 96),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R Z5530 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),(R Z6104 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z296,(R (R Z4300 u90 90) u117 117),(R Z6998 u28 28),Z296⟩,⟨Z1184,(R (R Z5231 u93 93) u117 117),Z1184,Z1184⟩,⟨Z2242,(R (R Z5631 u96 96) u127 127),Z2242,Z2242⟩,⟨(R u126 Z3206 126),(R Z6320 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z514,(R Z4446 u96 96),(R Z7461 u80 80),Z514⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5741,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3475,Z6502,Z3475,Z3475⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z4652,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R u52 Z1821 52),(R (R Z5427 u93 93) u117 117),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2655,Z5906,Z2655,Z2655⟩,⟨Z3715,(R Z6738 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4027,Z6857,(R u65 Z62 65)⟩,⟨Z1079,Z4851,Z1079,Z1079⟩,⟨(R u104 Z2078 104),(R (R Z5550 u93 93) u127 127),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z2963 121),Z6154,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4340,(R Z7128 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5253,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2273 107),(R Z5659 u117 117),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3321,Z6360,Z3321,Z3321⟩⟩,⟨⟨Z564,Z4488,Z7561,Z564⟩,⟨(R u65 Z1700 65),(R Z5357 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2434 107),Z5772,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3563,(R Z6556 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z840 65),(R Z4696 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1859,Z5448,Z1859,Z1859⟩,⟨(R u52 (R u20 Z2676 20) 52),Z5974,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,⟨Z3762,(R Z6760 u75 75),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4208,Z6888,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1110,Z4883,Z1110,Z1110⟩,⟨Z2147,(R (R Z5577 u93 93) u117 117),Z2147,Z2147⟩,⟨(R u121 Z3046 121),(R Z6212 u75 75),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4380 u93 93),(R (R Z7253 u28 28) u75 75),(R u7 Z342 7)⟩,⟨Z1389,(R Z5276 u127 127),Z1389,Z1389⟩,⟨Z2294,Z5688,Z2294,Z2294⟩,⟨Z3372,Z6406,Z3372,Z3372⟩⟩,⟨⟨(R Z623 u14 14),(R Z4540 u117 117),Z7599,(R Z623 u14 14)⟩,⟨Z1744,(R (R Z5378 u90 90) u117 117),Z1744,Z1744⟩,⟨(R Z2503 u80 80),(R Z5824 u117 117),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3610,Z6614,Z3610,Z3610⟩⟩,⟨⟨Z882,(R Z4770 u93 93),Z882,Z882⟩,⟨(R Z1920 u117 117),Z5483,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2777 62),Z6004,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3825,(R Z6784 u80 80),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,Z6812,(R u1 Z18 1)⟩,⟨Z969,Z4801,Z969,Z969⟩,⟨Z1977,(R (R Z5515 u93 93) u96 96),Z1977,Z1977⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6056,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4267 u90 90),Z6948,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5204 u90 90) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2217 107),(R Z5606 u96 96),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6294 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z456,(R (R Z4419 u93 93) u127 127),(R Z7398 u80 80),Z456⟩,⟨Z1553,(R Z5312 u127 127),Z1553,Z1553⟩,⟨Z2346,(R Z5716 u127 127),Z2346,Z2346⟩,⟨Z3430,(R Z6456 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z710 7),Z4628,(R Z7751 u28 28),(R u7 Z710 7)⟩,⟨Z1788,(R (R Z5411 u90 90) u127 127),Z1788,Z1788⟩,⟨Z2596,Z5855,Z2596,Z2596⟩,⟨Z3663,Z6718,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3995 u93 93),(R Z6840 u28 28),(R u65 Z34 65)⟩,⟨Z1032,(R Z4836 u96 96),Z1032,Z1032⟩,⟨(R u71 Z2023 71),(R Z5535 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),Z6114,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4310 u90 90) u127 127),(R (R Z7038 u75 75) u80 80),(R u7 Z305 7)⟩,⟨(R u20 Z1199 20),(R Z5237 u96 96),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2256,(R (R Z5637 u96 96) u127 127),Z2256,Z2256⟩,⟨Z3230,(R Z6328 u80 80),Z3230,Z3230⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4455 u96 96) u117 117),(R Z7491 u28 28),(R Z518 u43 43)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5341 u90 90) u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2391 126),(R Z5746 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3509,Z6518,Z3509,Z3509⟩⟩,⟨⟨Z778,Z4666,Z778,Z778⟩,⟨(R u52 Z1828 52),(R Z5432 u96 96),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2659,Z5954,Z2659,Z2659⟩,⟨Z3732,Z6744,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4035 u117 117),Z6863,(R u65 Z66 65)⟩,⟨Z1086,Z4860,Z1086,Z1086⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5562 u93 93) u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6176 u75 75) u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4362,Z7155,(R u71 Z328 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5258,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2277 107),Z5665,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3325,Z6370,Z3325,Z3325⟩⟩,⟨⟨Z588,Z4495,Z7572,Z588⟩,⟨Z1712,(R (R Z5362 u90 90) u127 127),Z1712,Z1712⟩,⟨Z2454,Z5777,Z2454,Z2454⟩,⟨Z3569,(R Z6568 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z849 65),(R Z4706 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1873,(R Z5453 u127 127),Z1873,Z1873⟩,⟨(R u52 (R u20 Z2686 20) 52),Z5980,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩,⟨Z3778,Z6767,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4227,Z6892,(R u20 Z161 20)⟩,⟨(R Z1124 u118 118),Z4889,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2159,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2159,Z2159⟩,⟨(R u121 Z3059 121),(R Z6232 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4391 u93 93),(R Z7265 u75 75),(R u71 Z366 71)⟩,⟨(R Z1393 u75 75),(R Z5288 u117 117),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2304,Z5693,Z2304,Z2304⟩,⟨Z3380,(R Z6411 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z632 78),(R Z4552 u127 127),Z7614,(R u78 Z632 78)⟩,⟨Z1752,(R Z5391 u90 90),Z1752,Z1752⟩,⟨(R u57 Z2518 57),Z5830,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,Z6632,Z3615,Z3615⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4782,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1924,Z5488,Z1924,Z1924⟩,⟨(R u62 Z2790 62),Z6016,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3837,(R Z6789 u80 80),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,Z6818,(R u65 Z22 65)⟩,⟨(R u20 Z976 20),(R Z4816 u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1995 7),(R (R (R Z5520 u93 93) u96 96) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2938 57),Z6070,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4284 u90 90),Z6964,(R Z269 u14 14)⟩,⟨(R u71 Z1167 71),Z5216,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2226 107),(R Z5611 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6302 u80 80),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4426 u96 96),(R (R Z7413 u28 28) u80 80),(R u78 Z467 78)⟩,⟨Z1558,(R Z5321 u90 90),Z1558,Z1558⟩,⟨(R u62 Z2354 62),(R Z5731 u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3443,Z6472,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),(R Z4635 u117 117),(R Z7765 u28 28),(R u7 Z719 7)⟩,⟨Z1794,(R (R Z5418 u93 93) u96 96),Z1794,Z1794⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z5862 u127 127),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3670,Z6722,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4004,(R Z6845 u28 28),(R u1 Z38 1)⟩,⟨Z1047,Z4841,Z1047,Z1047⟩,⟨(R u104 Z2067 104),(R Z5540 u93 93),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2955 121),Z6124,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4314 u93 93),(R Z7050 u75 75),(R u7 Z310 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5243 u96 96) u117 117),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2260,(R (R Z5642 u96 96) u127 127),Z2260,Z2260⟩,⟨(R Z3234 u64 64),(R Z6340 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z548,(R (R Z4466 u96 96) u127 127),(R Z7502 u28 28),Z548⟩,⟨(R u1 Z1663 1),(R (R Z5346 u90 90) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2404,Z5761,Z2404,Z2404⟩,⟨Z3524,(R Z6534 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z783,(R Z4671 u127 127),Z783,Z783⟩,⟨(R u52 Z1838 52),(R Z5437 u96 96),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R Z2663 u116 116),(R Z5962 u75 75),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3739,(R Z6750 u75 75),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4191 u90 90),Z6870,(R u65 Z70 65)⟩,⟨Z1095,Z4866,Z1095,Z1095⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5567 u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6188 u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4369 u93 93) u96 96),(R (R (R Z7192 u28 28) u75 75) u80 80),(R u71 Z332 71)⟩,⟨Z1360,(R Z5264 u117 117),Z1360,Z1360⟩,⟨Z2281,Z5670,Z2281,Z2281⟩,⟨Z3333,Z6378,Z3333,Z3333⟩⟩,⟨⟨(R (R Z595 u75 75) u80 80),Z4506,(R Z7588 u28 28),(R (R Z595 u75 75) u80 80)⟩,⟨Z1726,(R Z5367 u90 90),Z1726,Z1726⟩,⟨(R Z2477 u64 64),(R Z5782 u127 127),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3575,Z6580,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z856 65),(R Z4715 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,(R Z5463 u127 127),Z1885,Z1885⟩,⟨Z2731,Z5988,Z2731,Z2731⟩,⟨Z3801,Z6772,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4235,Z6897,(R Z188 u84 84)⟩,⟨(R Z1128 u118 118),Z4896,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2164,(R Z5591 u96 96),Z2164,Z2164⟩,⟨Z3107,Z6244,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z389 1),(R Z4400 u93 93),Z7320,(R u1 Z389 1)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5294 u117 117),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2313,(R Z5698 u117 117),Z2313,Z2313⟩,⟨Z3386,Z6420,Z3386,Z3386⟩⟩,⟨⟨(R u78 Z686 78),Z4564,(R Z7645 u28 28),(R u78 Z686 78)⟩,⟨Z1756,(R (R Z5396 u90 90) u127 127),Z1756,Z1756⟩,⟨(R u121 Z2542 121),(R Z5837 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,Z6652,Z3620,Z3620⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4786 u90 90) u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1934,Z5497,Z1934,Z1934⟩,⟨Z2837,Z6028,Z2837,Z2837⟩,⟨Z3860,Z6794,Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38532 ok38532)
