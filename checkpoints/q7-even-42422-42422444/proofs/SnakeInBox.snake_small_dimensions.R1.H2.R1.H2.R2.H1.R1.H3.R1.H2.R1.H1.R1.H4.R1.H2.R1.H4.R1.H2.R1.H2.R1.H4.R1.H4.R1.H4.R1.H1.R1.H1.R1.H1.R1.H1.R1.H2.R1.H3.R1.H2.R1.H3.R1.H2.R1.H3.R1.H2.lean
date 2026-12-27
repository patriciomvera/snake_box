import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s37768 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 57349) (lf 57349)) (node (lf 10625756950164884652048) (lf 9150404801462079504412) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11953832472922519257092) (lf 9150620994035402981440) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407143526599) (lf 1071957876451164182) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 79791760605864921497911300) (lf 1026906486007955484) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952352403462) (lf 1008908577555300392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5167996997) (lf 7305577260705321746440) (lf 5167996997) (lf 5167996997)) (node (lf 1859763) (lf 8191264183819008819232) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 1008906381149601846) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 900814489246040108) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348809) (lf 5534689831825006821388) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 1071957878195994672) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 125351037075467) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 8486529194683838267446) (lf 16711688377) (lf 16711688377)) (node (lf 6510338081) (lf 1071984264059142156) (lf 6510338081) (lf 6510338081)) (lf 3473717))) (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 12953329809) (lf 900805692481929244) (lf 12953329809) (lf 12953329809)) (node (lf 98531217785703672605851654) (lf 8486511190180933402696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542600) (lf 7453223280784909303834) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 24740957888517) (lf 105562444922920) (lf 24740957888517) (lf 24740957888517)) (node (lf 90067113590792198824411146) (lf 1026930672914726952) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 6125039683181291503624) (lf 6375989319) (lf 6375989319)) (node (lf 136356019617974) (lf 8191147092427720228900) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 12013756563) (lf 1026922978682372154) (lf 12013756563) (lf 12013756563)) (node (lf 3288703017) (lf 1116987273641639980) (lf 3288703017) (lf 3288703017)) (node (lf 16711950553) (lf 6272568601973985820684) (lf 16711950553) (lf 16711950553)) (node (lf 3162391) (lf 127556503666756) (lf 3162391) (lf 3162391))) (node (node (lf 8043618172539877081226) (lf 1008926169741606923) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559197) (lf 8486403096093294919738) (lf 12953559197) (lf 12953559197)) (node (lf 6778806339) (lf 7305658332095684329492) (lf 6778806339) (lf 6778806339)) (lf 3506497))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 8412697168098940895260) (lf 15235080355) (lf 15235080355)) (node (lf 4899528713) (lf 1026940568519524438) (lf 4899528713) (lf 4899528713)) (node (lf 893029) (lf 6493992592248802672672) (lf 893029) (lf 893029))) (node (node (lf 385055) (lf 136347495235591) (lf 385055) (lf 385055)) (node (lf 24741897609229) (lf 1035947767908483112) (lf 24741897609229) (lf 24741897609229)) (node (lf 630801) (lf 8191102041038283653128) (lf 630801) (lf 630801)) (node (lf 1153058410315055288) (lf 7231916401692590342182) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10256777031044682629126) (lf 981890281211904064) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 417811) (lf 8486340043499488362550) (lf 417811) (lf 417811)) (node (lf 122060489244874) (lf 6493992581253686394892) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211553) (lf 130857454469230) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397517) (lf 1117018060974129252) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362477601) (lf 8486511182484352008250) (lf 4362477601) (lf 4362477601)) (node (lf 1603336999258325028) (lf 8781541973183208931348) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3195211))) (node (node (node (lf 13221666949) (lf 774704906874748956) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565667) (lf 1116987273641295912) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107668906121) (lf 9150612004428334268512) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911023) (lf 1044931881311010848) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695903) (lf 1008900880973791243) (lf 1695903) (lf 1695903)) (node (lf 130304007577741) (lf 8486322023603420708908) (lf 130304007577741) (lf 130304007577741)) (node (lf 14497235140) (lf 999900281473581064) (lf 14497235140) (lf 14497235140)) (node (lf 3187075) (lf 8781623047872106397734) (lf 3187075) (lf 3187075))) (node (node (lf 14564139159) (lf 1008916276754251848) (lf 14564139159) (lf 14564139159)) (node (lf 101717107957927) (lf 981884780365316150) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376054863) (lf 891813890684928012) (lf 6376054863) (lf 6376054863)) (node (lf 3195179) (lf 1044957173836922968) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 6862963500321660567580) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1035933474257207360) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365639) (lf 828753600967917590) (lf 61029808365639) (lf 61029808365639)) (lf 3359067)))) (node (node (node (node (lf 548869) (lf 3457383) (lf 548869) (lf 548869)) (node (lf 10625756967207516209168) (lf 837755298369716252) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13490495683) (lf 1026930672914759752) (lf 13490495683) (lf 13490495683)) (node (lf 131407143297191) (lf 1044943975268007958) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13490069641) (lf 1116978478555529244) (lf 13490069641) (lf 13490069641)) (node (lf 1035923583015338118) (lf 900825483422728232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6241755205) (lf 6124994647185017716744) (lf 6241755205) (lf 6241755205)) (node (lf 991351) (lf 1044957170078826528) (lf 991351) (lf 991351))) (node (node (lf 792721505079361672) (lf 1035927978913873974) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11879702699) (lf 8486403088396713525292) (lf 11879702699) (lf 11879702699)) (node (lf 1549291054346977352) (lf 6124985642184786214924) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3326221) (lf 8191246178216592326704) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897477251082) (lf 136347495530507) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414162721943142426) (lf 864793388137316410) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12986944728738600517664) (lf 828747003763834900) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3359035))) (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 8486403079600620503068) (lf 1335331) (lf 1335331)) (node (lf 127007083520195) (lf 9150620998433449492552) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040960203) (lf 828755800259641370) (lf 16040960203) (lf 16040960203))) (node (node (lf 81000834017446539126980612) (lf 9328754728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 119852807847976) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 7969714090555602108424) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161176) (lf 972878685588357156) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1946329107) (lf 1116994970222805003) (lf 1946329107) (lf 1946329107)) (node (lf 91880723694654925561987088) (lf 8412724198492798189612) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51133398212635) (lf 6272586616372495335436) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293463) (lf 999907981276201030) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 1117012563415990362) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362559535) (lf 1008908577555447866) (lf 4362559535) (lf 4362559535)) (node (lf 1876195) (lf 7305703368091958116372) (lf 1876195) (lf 1876195)) (lf 3195205))) (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 9150611967044938924060) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 1035951066443415638) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693613) (lf 1044925284241145888) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187979) (lf 819749693805658123) (lf 1187979) (lf 1187979)) (node (lf 90673421184014633310388236) (lf 1117015860944044072) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1728595) (lf 828759097586614280) (lf 1728595) (lf 1728595)) (node (lf 25502253148) (lf 8781442903887011250214) (lf 25502253148) (lf 25502253148))) (node (node (lf 12282159251) (lf 1026926277217255488) (lf 12282159251) (lf 12282159251)) (node (lf 12550824099) (lf 864791189785149494) (lf 12550824099) (lf 12550824099)) (node (lf 6510321755) (lf 7305658327697637818380) (lf 6510321755) (lf 6510321755)) (node (lf 3195173) (lf 8781541999571487998020) (lf 3195173) (lf 3195173))) (node (node (lf 88521223348365) (lf 774704900767809564) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288670369) (lf 9150620990736868098106) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108474425509) (lf 6125039690877872898070) (lf 128108474425509) (lf 128108474425509)) (lf 3490125))) (node (node (node (lf 73735) (lf 837755301658050588) (lf 73735) (lf 73735)) (node (lf 1026915284114751620) (lf 100060658843688) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560262138234951729288) (lf 5682227753418909384712) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 892977) (lf 972878685319921696) (lf 892977) (lf 892977))) (node (node (lf 1140957193) (lf 1035922481355735084) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486564) (lf 837764093791649836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14497120404) (lf 7969876220142187741192) (lf 14497120404) (lf 14497120404)) (node (lf 3285391) (lf 891813892698193962) (lf 3285391) (lf 3285391))) (node (node (lf 14563844233) (lf 1035937874518523976) (lf 14563844233) (lf 14563844233)) (node (lf 135802102669463) (lf 1116992771199696950) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025195679) (lf 127555697999884) (lf 123710025195679) (lf 123710025195679)) (lf 3391789)) (node (node (lf 6375596055) (lf 8043555121041219354652) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 1026926274868330560) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219142) (lf 828759098526138390) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490139)))) (node (node (node (node (lf 286731) (lf 3441009) (lf 286731) (lf 286731)) (node (lf 12953329823) (lf 8486340029205837201436) (lf 12953329823) (lf 12953329823)) (node (lf 125907571875973) (lf 1008916274136924232) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076843046387410583718) (lf 8781623039076013375510) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 221195) (lf 94560953106443) (lf 221195) (lf 221195)) (node (lf 26940786663461) (lf 1008911876090232872) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 7969669054559328321544) (lf 1695823) (lf 1695823)) (node (lf 974951) (lf 7305658340891777351716) (lf 974951) (lf 974951))) (node (node (lf 1812127763) (lf 900822189115768890) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 1008900880974053420) (lf 16040452267) (lf 16040452267)) (node (lf 15101272265) (lf 7231790286609372577804) (lf 15101272265) (lf 15101272265)) (node (lf 3260687) (lf 1044953872617635888) (lf 3260687) (lf 3260687))) (node (node (lf 102814874558611) (lf 123151745466379) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366643826842) (lf 8412580091001303466042) (lf 103366643826842) (lf 103366643826842)) (node (lf 141302345441441) (lf 7231844334202947633172) (lf 141302345441441) (lf 141302345441441)) (lf 3506491))) (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 3422871587) (lf 1008892084881031196) (lf 3422871587) (lf 3422871587)) (node (lf 1035937878814244998) (lf 136347495612492) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040681643) (lf 8191147086930162090010) (lf 16040681643) (lf 16040681643))) (node (node (lf 6346382602072256233604) (lf 123151745089547) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550774955) (lf 136347495530536) (lf 12550774955) (lf 12550774955)) (node (lf 16040845519) (lf 828752500516749320) (lf 16040845519) (lf 16040845519)) (node (lf 141303956299961) (lf 7969885242734605287460) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10537312403) (lf 105558217064455) (lf 10537312403) (lf 10537312403)) (node (lf 105564995961004) (lf 9150611975841031946284) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765570287955625000986) (lf 7969687071156861091852) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244315) (lf 999910180299456586) (lf 3244315) (lf 3244315))) (node (node (lf 51129505521677) (lf 1026943867054456843) (lf 51129505521677) (lf 51129505521677)) (node (lf 532511) (lf 981886979388653626) (lf 532511) (lf 532511)) (node (lf 15504007363) (lf 891813891221798932) (lf 15504007363) (lf 15504007363)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 100064618266635) (lf 9463472261) (lf 9463472261)) (node (lf 3020234789) (lf 864785690750451752) (lf 3020234789) (lf 3020234789)) (node (lf 128106595147973) (lf 1117019159478976598) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676909) (lf 8191102054232423186464) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695889) (lf 900814492534374444) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 6863008545114027376684) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 7969786148149640167432) (lf 1728707) (lf 1728707)) (node (lf 17181802684) (lf 972878685722574886) (lf 17181802684) (lf 17181802684))) (node (node (lf 10134659209) (lf 1116998269764829248) (lf 10134659209) (lf 10134659209)) (node (lf 169328146415636) (lf 8486367065097252634678) (lf 169328146415636) (lf 169328146415636)) (node (lf 6510321693) (lf 1044928581433901068) (lf 6510321693) (lf 6510321693)) (node (lf 3227943) (lf 8781650085962545086532) (lf 3227943) (lf 3227943))) (node (node (lf 846764701413228684) (lf 900805692213231644) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 869298094524989600) (lf 8265042170506912530496) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 128108474179749) (lf 8191075027137100775446) (lf 128108474179749) (lf 128108474179749)) (lf 3260753))) (node (node (node (lf 1122439) (lf 900805696441352220) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 1026920777309929512) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 6493884492663606050824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 7969876233336327274528) (lf 974899) (lf 974899))) (node (node (lf 2214731785) (lf 837769590141796363) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488437388) (lf 864785691555921964) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106488855) (lf 7969885227341442498568) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 127555698245674) (lf 3383707) (lf 3383707))) (node (node (lf 14564139169) (lf 1117002668079775816) (lf 14564139169) (lf 14564139169)) (node (lf 1107986675685277862) (lf 1116992771199778870) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1008928926708908190) (lf 7969885229540465754124) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522861)) (node (node (lf 14966595743) (lf 9150359765465805717532) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 8412697187890150195264) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643271) (lf 7969786155846221561878) (lf 128108608643271) (lf 128108608643271)) (lf 3342687)))) (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (node (lf 15100813469) (lf 8043645193033766928412) (lf 15100813469) (lf 15100813469)) (node (lf 47833655337027) (lf 8265123239698251857992) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108608659657) (lf 828750302701420570) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1269899) (lf 102258474024971) (lf 1269899) (lf 1269899)) (node (lf 1333091880732508196) (lf 109956263641128) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 909391) (lf 828747002958528520) (lf 909391) (lf 909391)) (node (lf 7986798647) (lf 7231916400593078714404) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 102260353220619) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622121) (lf 981879282807259180) (lf 35737416622121) (lf 35737416622121)) (node (lf 1777865) (lf 8191020978444014092300) (lf 1777865) (lf 1777865)) (node (lf 3195157) (lf 1071984266475061296) (lf 3195157) (lf 3195157))) (node (node (lf 120409073901723) (lf 126453166162006) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559227) (lf 900822185827434554) (lf 12953559227) (lf 12953559227)) (node (lf 140752589668512) (lf 6493992585651732906004) (lf 140752589668512) (lf 140752589668512)) (lf 3350935))) (node (node (node (lf 1597603) (lf 3441021) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 1026906483659030556) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 1026943867054456908) (lf 4899528773) (lf 4899528773)) (node (lf 130857723052202) (lf 7969885237237047148570) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 774704907278172292) (lf 125353654517800) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 6862972516324592599178) (lf 126450683002920) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 647241) (lf 6494001586253917896712) (lf 647241) (lf 647241)) (node (lf 141303956054201) (lf 1044953871812329508) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10537312389) (lf 105558888153099) (lf 10537312389) (lf 10537312389)) (node (lf 1466419) (lf 837769592020877366) (lf 1466419) (lf 1466419)) (node (lf 122610245066955) (lf 7305631306099873546252) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440925) (lf 127557845844056) (lf 3440925) (lf 3440925))) (node (node (lf 10478164982626875817996) (lf 1117015860944044043) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 450607) (lf 8265123232001670463546) (lf 450607) (lf 450607)) (node (lf 1876069) (lf 8781532965983954173972) (lf 1876069) (lf 1876069)) (lf 3293511))) (node (node (node (lf 10000375941) (lf 123154362793995) (lf 10000375941) (lf 10000375941)) (node (lf 3020201989) (lf 981879282806915112) (lf 3020201989) (lf 3020201989)) (node (lf 128106595147913) (lf 8486529214475047567450) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927727) (lf 828759099197227040) (lf 7449927727) (lf 7449927727))) (node (node (lf 1302663) (lf 981879282806915079) (lf 1302663) (lf 1302663)) (node (lf 130303739125925) (lf 819749695953223724) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564352197) (lf 882806691161735176) (lf 14564352197) (lf 14564352197)) (node (lf 17249018049) (lf 7969885243834116915238) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416458903) (lf 109960223178824) (lf 12416458903) (lf 12416458903)) (node (lf 20669825044) (lf 8265042165009354391606) (lf 20669825044) (lf 20669825044)) (node (lf 6510338139) (lf 7969786150348663422988) (lf 6510338139) (lf 6510338139)) (node (lf 3424553) (lf 1044957172628963398) (lf 3424553) (lf 3424553))) (node (node (lf 2214846491) (lf 1008892084880736284) (lf 2214846491) (lf 2214846491)) (node (lf 1153027619828400288) (lf 105558888251456) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1044961022799544484) (lf 6493992586751244533782) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3227993))) (node (node (node (lf 1122313) (lf 85767678558219) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 900822184887795752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198019) (lf 5682263782215928414216) (lf 13893198019) (lf 13893198019)) (node (lf 2023651) (lf 8191246169420499304480) (lf 2023651) (lf 2023651))) (node (node (lf 270353) (lf 100064618446902) (lf 270353) (lf 270353)) (node (lf 401455) (lf 8412580083304722071596) (lf 401455) (lf 401455)) (node (lf 103367511432038939215151174) (lf 1044953869933281288) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260681) (lf 909828291610361904) (lf 3260681) (lf 3260681))) (node (node (lf 972878685320429716) (lf 123154362794060) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1107986125593821334) (lf 9150566945342316298294) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338141) (lf 8191327223218675843084) (lf 6510338141) (lf 6510338141)) (lf 3309873)) (node (node (lf 1318945) (lf 819740899189112860) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 8486511185782886891584) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 891813891356016662) (lf 131407277777063) (lf 131407277777063)) (lf 3514795))))) (node (node (node (node (node (lf 90117) (lf 3539301) (lf 90117) (lf 90117)) (node (lf 10625756967207516225564) (lf 7084387479601361141788) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 97926681079912863791333380) (lf 109956934762568) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 8781532967083465801750) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9740205152083120300038) (lf 1026906483658555403) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 100617059360931) (lf 1026922976333217832) (lf 100617059360931) (lf 100617059360931)) (node (lf 6241755211) (lf 7969660047360073564168) (lf 6241755211) (lf 6241755211)) (node (lf 1728691) (lf 8191327234213792120864) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 1008906378532012043) (lf 10805715081) (lf 10805715081)) (node (lf 385063) (lf 8043681230626878980140) (lf 385063) (lf 385063)) (node (lf 66526963769431) (lf 5682263784414951669772) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 7305793455477668479024) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 126452897726540) (lf 50031738724379) (lf 50031738724379)) (node (lf 136352328261814) (lf 9150611981338590085174) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321753) (lf 6493929535256949604372) (lf 6510321753) (lf 6510321753)) (lf 3506485))) (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 15100813457) (lf 900805693153017884) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821735768226848774) (lf 9150593976835685220424) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136355080093896) (lf 7969732114849716273178) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 42334217805837) (lf 109960223064104) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994466657705893576714) (lf 1035937872303685672) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731143) (lf 6493974564656153624584) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 1044931881579446308) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 1026922976333217803) (lf 14161240211) (lf 14161240211)) (node (lf 4362477613) (lf 8265123224305089069100) (lf 4362477613) (lf 4362477613)) (node (lf 16711885001) (lf 6493929530858903093260) (lf 16711885001) (lf 16711885001)) (node (lf 3211543) (lf 1071964475802632260) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 1008926172627337306) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 9150485882748046737466) (lf 12684992669) (lf 12684992669)) (node (lf 6778806307) (lf 8191102047635353419796) (lf 6778806307) (lf 6778806307)) (lf 3522881))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 9150566931048665137180) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 1035947767908483158) (lf 48933166964745) (lf 48933166964745)) (node (lf 893005) (lf 7305649331493499338784) (lf 893005) (lf 893005))) (node (node (lf 647199) (lf 136348502523944) (lf 647199) (lf 647199)) (node (lf 59926403964965) (lf 1117012562409111592) (lf 59926403964965) (lf 59926403964965)) (node (lf 794697) (lf 1044926382142177288) (lf 794697) (lf 794697)) (node (lf 1121531562716496056) (lf 7305703377987562766374) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10256777044238822162438) (lf 1008911878707740736) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550856883) (lf 9150422830154240180278) (lf 12550856883) (lf 12550856883)) (node (lf 122060489244826) (lf 7453223273088327909388) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244321) (lf 7969885260326791331908) (lf 3244321) (lf 3244321))) (node (node (lf 103914654638235) (lf 1117018059967332363) (lf 103914654638235) (lf 103914654638235)) (node (lf 175926222913568) (lf 9150593969139103825978) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134568224772871192612) (lf 8191327227616722354196) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3244363))) (node (node (node (lf 13221798021) (lf 774704900767711243) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 837769590141796392) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874296258756) (lf 9150621011627589025888) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 131407076245678) (lf 8781442900588476366880) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695919) (lf 1026915279751708679) (lf 1695919) (lf 1695919)) (node (lf 103915460010125) (lf 9150404810258172526636) (lf 103915460010125) (lf 103915460010125)) (node (lf 14497235092) (lf 127555697967112) (lf 14497235092) (lf 14497235092)) (node (lf 3195139) (lf 1044957170481479718) (lf 3195139) (lf 3195139))) (node (node (lf 10805747849) (lf 1008916277022687304) (lf 10805747849) (lf 10805747849)) (node (lf 101717107957911) (lf 1008906378532192310) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376054815) (lf 909828289194442764) (lf 6376054815) (lf 6376054815)) (node (lf 3244331) (lf 1071984269159415896) (lf 3244331) (lf 3244331))) (node (node (lf 253979) (lf 7084324429206577840156) (lf 253979) (lf 253979)) (node (lf 5033746499) (lf 1116998268757835840) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 7305658333195195957270) (lf 56631493189671) (lf 56631493189671)) (lf 3391835)))) (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 10805829789) (lf 8043618171436002656284) (lf 10805829789) (lf 10805829789)) (node (lf 15369543875) (lf 1035937872303718472) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394310) (lf 8781541974282720559126) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 900799099506311300) (lf 1116978477548142603) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035927981061849222) (lf 105558217064488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167947789) (lf 6493929528659879837704) (lf 5167947789) (lf 5167947789)) (node (lf 8121147495) (lf 1071984265401319456) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 1035927976698888203) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 9150485875051465343020) (lf 11879702695) (lf 11879702695)) (node (lf 1549304248486510664) (lf 6272559594774731063308) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3162383) (lf 1044943977012838448) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 136348770959436) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103916399583387) (lf 864793388808405050) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345490649) (lf 7305604288900155785236) (lf 141302345490649) (lf 141302345490649)) (lf 3391803))) (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 9150485866255372320796) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 123151745466444) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906463915) (lf 7453250302382673575962) (lf 15906463915) (lf 15906463915))) (node (node (lf 95117487743109) (lf 9060401192) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745468587) (lf 123151745384488) (lf 11745468587) (lf 11745468587)) (node (lf 16040714443) (lf 1044923083607244808) (lf 16040714443) (lf 16040714443)) (node (lf 25233924184) (lf 999900283352629284) (lf 25233924184) (lf 25233924184))) (node (node (lf 1243008891726479364) (lf 900825487650652224) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 106114751783085) (lf 8486511174787770613804) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909905995) (lf 828747003226963980) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326231) (lf 127556637884486) (lf 3326231) (lf 3326231))) (node (node (lf 51129237069845) (lf 1117012562409111563) (lf 51129237069845) (lf 51129237069845)) (node (lf 532539) (lf 1026922976333365306) (lf 532539) (lf 532539)) (node (lf 15369789635) (lf 7969786154746709934100) (lf 15369789635) (lf 15369789635)) (lf 3227973))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 2751766563) (lf 9150620974244193681436) (lf 2751766563) (lf 2751766563)) (node (lf 5973286921) (lf 1117015860944044118) (lf 5973286921) (lf 5973286921)) (node (lf 7315497005) (lf 6494001599448057430048) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187975) (lf 837764092583575563) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786292748) (lf 1035953265466703912) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107619411) (lf 7231916385199915925512) (lf 6107619411) (lf 6107619411)) (node (lf 2105581) (lf 882806693175001126) (lf 2105581) (lf 2105581))) (node (node (lf 100615985488019) (lf 1026926274868150283) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824083) (lf 8043645207327418089526) (lf 12550824083) (lf 12550824083)) (node (lf 6241869901) (lf 1044926382410612748) (lf 6241869901) (lf 6241869901)) (node (lf 3309861) (lf 8191327254005001420868) (lf 3309861) (lf 3309861))) (node (node (lf 103914654638221) (lf 819740897712603164) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197695665) (lf 900825483691229248) (lf 141300197695665) (lf 141300197695665)) (node (lf 125909316706469) (lf 6493974572352735019030) (lf 125909316706469) (lf 125909316706469)) (lf 3178833))) (node (node (node (lf 188423) (lf 837755296490422283) (lf 188423) (lf 188423)) (node (lf 125355399856260) (lf 100061329932328) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044953874296258696) (lf 5903588682303826657288) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 202317522370608) (lf 999900283084193824) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 2214731789) (lf 1035922479140667403) (lf 2214731789) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 8043618180232095678508) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106587207) (lf 8191237149027105013768) (lf 48934106587207) (lf 48934106587207)) (node (lf 3318163) (lf 909828291207708714) (lf 3318163) (lf 3318163))) (node (node (lf 14564139157) (lf 1035937872303685643) (lf 14564139157) (lf 14564139157)) (node (lf 100617327796375) (lf 1008906378532274230) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160269373646) (lf 1071957875780075532) (lf 123160269373646) (lf 123160269373646)) (lf 3440941)) (node (node (lf 778271) (lf 8264916049926136627228) (lf 778271) (lf 778271)) (node (lf 15235326147) (lf 1035933474257289280) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219110) (lf 7231916392896497319958) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539291)))) (node (node (node (node (lf 548875) (lf 3457393) (lf 548875) (lf 548875)) (node (lf 15100813471) (lf 9150422815860589019164) (lf 15100813471) (lf 15100813471)) (node (lf 15369543813) (lf 1026930672914841672) (lf 15369543813) (lf 15369543813)) (node (lf 9076870068535266164902) (lf 1071984264730230806) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 352267) (lf 100064618266664) (lf 352267) (lf 352267)) (node (lf 22542605918217) (lf 1026926274868150312) (lf 22542605918217) (lf 22542605918217)) (node (lf 647243) (lf 8191029983444245594120) (lf 647243) (lf 647243)) (node (lf 974935) (lf 7969741127546529169444) (lf 974935) (lf 974935))) (node (node (lf 10134659219) (lf 900822184887795723) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 1026915279751970860) (lf 16040452263) (lf 16040452263)) (node (lf 16711950553) (lf 7305577262904345001996) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 8781623053369664536624) (lf 3293455) (lf 3293455))) (node (node (lf 120407060603027) (lf 125353386082390) (lf 120407060603027) (lf 120407060603027)) (node (lf 103366643761306) (lf 8486367067296275890234) (lf 103366643761306) (lf 103366643761306)) (node (lf 140752589668568) (lf 7305631310497920057364) (lf 140752589668568) (lf 140752589668568)) (lf 3162431))) (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 6644097059) (lf 1026906483658948636) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177416278150) (lf 1008926169741606988) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15235375275) (lf 891813891624452122) (lf 15235375275) (lf 15235375275))) (node (node (lf 702640716170477700) (lf 123154631229480) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745452195) (lf 119852807929896) (lf 11745452195) (lf 11745452195)) (node (lf 1071978770998051014) (lf 7305649318299359805448) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905775456441) (lf 8191246171619522560036) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312389) (lf 105562176585792) (lf 10537312389) (lf 10537312389)) (node (lf 97318457409680) (lf 9150620983040286703660) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765570287955624935450) (lf 8191048000041778364428) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277083) (lf 127556906319946) (lf 3277083) (lf 3277083))) (node (node (lf 51129237020685) (lf 1035951068658057312) (lf 51129237020685) (lf 51129237020685)) (node (lf 3959873583) (lf 1008908577555529786) (lf 3959873583) (lf 3959873583)) (node (lf 15504007331) (lf 127555698065428) (lf 15504007331) (lf 15504007331)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 105562176487435) (lf 10000343173) (lf 10000343173)) (node (lf 55528357437477) (lf 900814488306286632) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514274869385) (lf 8412724223781565628506) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 1044926383752790048) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 900814488306286603) (lf 1302667) (lf 1302667)) (node (lf 97318390292621) (lf 7084369473998944649260) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728659) (lf 8191147077034557440008) (lf 1728659) (lf 1728659)) (node (lf 909407) (lf 999900283486847014) (lf 909407) (lf 909407))) (node (node (lf 12416376981) (lf 1116998268757737483) (lf 12416376981) (lf 12416376981)) (node (lf 20669939748) (lf 900819986133090358) (lf 20669939748) (lf 20669939748)) (node (lf 6241755165) (lf 828759097855049740) (lf 6241755165) (lf 6241755165)) (node (lf 3260711) (lf 8191327255104513048646) (lf 3260711) (lf 3260711))) (node (node (lf 846763051944411276) (lf 85767007567900) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620096901296) (lf 8412616123096857378880) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 130307497435301) (lf 1044923084546768918) (lf 130307497435301) (lf 130307497435301)) (lf 3342673))) (node (node (node (lf 1237127) (lf 85770967285788) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 1035927976698888232) (lf 56628003282983) (lf 56628003282983)) (node (lf 12175202411205714526218) (lf 7305541231908302716936) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 811059) (lf 8191237162221244547104) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 864791193073483830) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 864785692227010604) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 8191246156226359771144) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 8781541985277836836906) (lf 3178761) (lf 3178761))) (node (node (lf 14564139145) (lf 9060401228) (lf 14564139145) (lf 14564139145)) (node (lf 1107986675685277846) (lf 8265123229802647207990) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123160269275294) (lf 1044943974596919308) (lf 123160269275294) (lf 123160269275294)) (lf 3178801)) (node (node (lf 10671579287) (lf 6863008536317934354460) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 8486484164185122619456) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643239) (lf 8191147084731138834454) (lf 128108608643239) (lf 128108608643239)) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 8265006121918684200988) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687899719) (lf 8412697192288196706376) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915977) (lf 7305631313796454940698) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1400971) (lf 102263909990440) (lf 1400971) (lf 1400971)) (node (lf 1333091880732508168) (lf 109956934729768) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5302214727) (lf 7305604282303086018568) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 7305703376888051138596) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 981886982408585274) (lf 10403111059) (lf 10403111059)) (node (lf 3288719401) (lf 1008900880974135340) (lf 3288719401) (lf 3288719401)) (node (lf 2040025) (lf 1044916486805815308) (lf 2040025) (lf 2040025)) (node (lf 3227925) (lf 891820490707484740) (lf 3227925) (lf 3227925))) (node (node (lf 120409073868947) (lf 136348502523990) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 8043681238323460374586) (lf 12685107373) (lf 12685107373)) (node (lf 140752589619360) (lf 7305649324896429572116) (lf 140752589619360) (lf 140752589619360)) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 1035913683047989276) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 1117015860944044108) (lf 48933166964805) (lf 48933166964805)) (node (lf 129757540335786) (lf 8191327230915257237530) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 253969) (lf 126452897726504) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 136347495612456) (lf 1417261) (lf 1417261)) (node (lf 6510190665) (lf 828753600028393480) (lf 6510190665) (lf 6510190665)) (node (lf 136904835801273) (lf 1044957170347261988) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1237015) (lf 105562445103168) (lf 1237015) (lf 1237015)) (node (lf 450611) (lf 8043618185729653817398) (lf 450611) (lf 450611)) (node (lf 122610245066907) (lf 7969714092754625363980) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490077) (lf 1071975470918910040) (lf 3490077) (lf 3490077))) (node (node (lf 10478164980977407000588) (lf 1035953267681312868) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 450591) (lf 8412697184591615311930) (lf 450591) (lf 450591)) (node (lf 55531981545509) (lf 7969885233938512265236) (lf 55531981545509) (lf 55531981545509)) (lf 3342663))) (node (node (node (lf 11074117765) (lf 136348502523915) (lf 11074117765) (lf 11074117765)) (node (lf 6778363941) (lf 1008900880973791272) (lf 6778363941) (lf 6778363941)) (node (lf 128107668906181) (lf 9150612001129799385178) (lf 128107668906181) (lf 128107668906181)) (node (lf 909391) (lf 7231916398394055458848) (lf 909391) (lf 909391))) (node (node (lf 1433735) (lf 981879285827190828) (lf 1433735) (lf 1433735)) (node (lf 97318390243469) (lf 8043600165833586163756) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564352149) (lf 891813890416492552) (lf 14564352149) (lf 14564352149)) (node (lf 17248821441) (lf 8191246172719034187814) (lf 17248821441) (lf 17248821441))) (node (node (lf 14563942551) (lf 109956934729739) (lf 14563942551) (lf 14563942551)) (node (lf 1499191) (lf 8412616117599299239990) (lf 1499191) (lf 1499191)) (node (lf 6510338135) (lf 8191147079233580695564) (lf 6510338135) (lf 6510338135)) (node (lf 3457321) (lf 8781650087062056714310) (lf 3457321) (lf 3457321))) (node (node (lf 2214846487) (lf 1026906483658653724) (lf 2214846487) (lf 2214846487)) (node (lf 9445602263833815416992) (lf 981890277923455040) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1062975421309026468) (lf 8191093041535610290198) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3277145))) (node (node (node (lf 40134926016521) (lf 981870486713761803) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811084653856798556166) (lf 102259682132008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698537163) (lf 5903624711100845686792) (lf 14698537163) (lf 14698537163)) (node (lf 2023635) (lf 1044943975939096608) (lf 2023635) (lf 2023635))) (node (node (lf 401425) (lf 100060658843659) (lf 401425) (lf 401425)) (node (lf 7449485359) (lf 8486367059599694495788) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 8781623031379431981064) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293449) (lf 972878686393663536) (lf 3293449) (lf 3293449))) (node (node (lf 972878684649324680) (lf 123151745384459) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953526455) (lf 8412724203990356328502) (lf 12953526455) (lf 12953526455)) (node (lf 53332690051105) (lf 1044953870201716748) (lf 53332690051105) (lf 53332690051105)) (lf 3375413)) (node (node (lf 53330676293661) (lf 8043600157037493141532) (lf 53330676293661) (lf 53330676293661)) (node (lf 42336097181763) (lf 9150593972437638709312) (lf 42336097181763) (lf 42336097181763)) (node (lf 135805324288199) (lf 972878684648833046) (lf 135805324288199) (lf 135805324288199)) (lf 3375461))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 155653) (lf 155653)) (node (lf 87046201075363972919820304) (lf 7379535384781250838556) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11953940559313576148996) (lf 981894675969966152) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805726941383) (lf 7969885235038023893014) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9731907717) (lf 1035913685262712860) (lf 9731907717) (lf 9731907717)) (node (lf 127005875298467) (lf 1035930175722176552) (lf 127005875298467) (lf 127005875298467)) (node (lf 5167996941) (lf 8191020976244990836744) (lf 5167996941) (lf 5167996941)) (node (lf 135255098540210) (lf 1044953871543894048) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 11879456905) (lf 1026920779659116598) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 8265042159511796252716) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882121) (lf 5903624713299868942348) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 7969876242132420296752) (lf 3260685) (lf 3260685))) (node (node (lf 85231410240267290920763402) (lf 126450682920971) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 9150620988537844842550) (lf 1531963) (lf 1531963)) (node (lf 6510321697) (lf 7305586274501646270484) (lf 6510321697) (lf 6510321697)) (lf 3522869))) (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 15101075617) (lf 8265042150715703230492) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821735768159698950) (lf 8486529204579442917448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080077512) (lf 8191093043734633545754) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 80999653353768227677749252) (lf 109960491499560) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994520702001000833034) (lf 1117002666804314152) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7449862223) (lf 828750301493461000) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161176) (lf 8781442902787499622436) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7748434236364146507923) (lf 1035930177937129530) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477609) (lf 8412697176895033917484) (lf 4362477609) (lf 4362477609)) (node (lf 1794139) (lf 7305586270103599759372) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 909835988728627270) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236565) (lf 1026940568519524363) (lf 18143888236565) (lf 18143888236565)) (node (lf 864795044787617948) (lf 102260353368122) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6913024035) (lf 828759098391920660) (lf 6913024035) (lf 6913024035)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 8412724189696705167388) (lf 15235113123) (lf 15235113123)) (node (lf 5973286981) (lf 1117012562409111638) (lf 5973286981) (lf 5973286981)) (node (lf 892973) (lf 7453223284083444187168) (lf 892973) (lf 892973))) (node (node (lf 647215) (lf 136347495235595) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 1026943867054456872) (lf 26941055082509) (lf 26941055082509)) (node (lf 598033) (lf 6494019600652427411464) (lf 598033) (lf 598033)) (node (lf 1153058409375531192) (lf 7969786164642314584102) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10256777044239291965446) (lf 1008911876090232843) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282388643) (lf 7379562420672666271798) (lf 12282388643) (lf 12282388643)) (node (lf 122060489179290) (lf 8191093036038052151308) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277089) (lf 8191246189211708604484) (lf 3277089) (lf 3277089))) (node (node (lf 86322065875085) (lf 1117019160485757030) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171377) (lf 8486529196882861523002) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603340847750348836) (lf 1044953870738587668) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3342667))) (node (node (node (lf 7231862348606289805445) (lf 819740903148535836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 94569074278532) (lf 864791188308672552) (lf 94569074278532) (lf 94569074278532)) (node (lf 972888033719779464) (lf 9150621013826612281444) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 909421) (lf 891813892027105312) (lf 909421) (lf 909421))) (node (node (lf 7600842271574581133446) (lf 1026915282100977708) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130303739076749) (lf 7084387488397454164012) (lf 130303739076749) (lf 130303739076749)) (node (lf 118761350267028) (lf 1071957875511640072) (lf 118761350267028) (lf 118761350267028)) (node (lf 3227907) (lf 7305703380186586021930) (lf 3227907) (lf 3227907))) (node (node (lf 12416458901) (lf 1026930675263766600) (lf 12416458901) (lf 12416458901)) (node (lf 101717107859607) (lf 1026920777310109750) (lf 101717107859607) (lf 101717107859607)) (node (lf 105784551419033653416149022) (lf 972878683977744396) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 1071984269562069086) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 7379472334386467536924) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 981890277923536960) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 8191102048734865047574) (lf 61029808136231) (lf 61029808136231)) (lf 3440987)))) (node (node (node (node (lf 548871) (lf 3375473) (lf 548871) (lf 548871)) (node (lf 106113677910173) (lf 8264979100320919928860) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369576645) (lf 1117002666804346952) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394278) (lf 8191327228716233981974) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1138699) (lf 94560953106439) (lf 1138699) (lf 1138699)) (node (lf 1035927981531652230) (lf 105558888153128) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6241755149) (lf 828744803935240200) (lf 6241755149) (lf 6241755149)) (node (lf 8121147479) (lf 6494001601647080685604) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 1116992772206690358) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 94563771973676) (lf 16040468655) (lf 16040468655)) (node (lf 12691900407449987498056) (lf 6493920523659648335884) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3211535) (lf 8781541988576371720240) (lf 3211535) (lf 3211535))) (node (node (lf 102815008792731) (lf 119855827861590) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816351084699) (lf 8043645209526441345082) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025179297) (lf 7969687075554907602964) (lf 123710025179297) (lf 123710025179297)) (lf 3440955))) (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 85767678951452) (lf 2885984291) (lf 2885984291)) (node (lf 927851487757353094) (lf 125351037157452) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040878283) (lf 7969759136447480545306) (lf 16040878283) (lf 16040878283))) (node (node (lf 95118293082253) (lf 119855827861544) (lf 95118293082253) (lf 95118293082253)) (node (lf 102815948431523) (lf 125351037075496) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 6272631650169745866760) (lf 14966972615) (lf 14966972615)) (node (lf 141303956300009) (lf 127555698196516) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10537312403) (lf 900825483422728203) (lf 10537312403) (lf 10537312403)) (node (lf 106114751766673) (lf 9150593961442522431532) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 7305604284502109274124) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 1071965575314260038) (lf 3162395) (lf 3162395))) (node (node (lf 18143888187405) (lf 1117012563684425818) (lf 18143888187405) (lf 18143888187405)) (node (lf 532535) (lf 1035930175722324026) (lf 532535) (lf 532535)) (node (lf 15369789603) (lf 1044931880505704468) (lf 15369789603) (lf 15369789603)) (lf 3260741))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 3020202019) (lf 819749693805658152) (lf 3020202019) (lf 3020202019)) (node (lf 12101460469257547055112) (lf 1035953265466703958) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1941733) (lf 828753601639006240) (lf 1941733) (lf 1941733))) (node (node (lf 1302673) (lf 864785690750451723) (lf 1302673) (lf 1302673)) (node (lf 11068532857727317475340) (lf 1117018059967332392) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839151123) (lf 7305703361494888349704) (lf 5839151123) (lf 5839151123)) (node (lf 2105533) (lf 891813892429758502) (lf 2105533) (lf 2105533))) (node (node (lf 819742003734659206) (lf 1035933476472012864) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 837769598262853778) (lf 8265006136212335362102) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241869853) (lf 828755799320117260) (lf 6241869853) (lf 6241869853)) (node (lf 3162407) (lf 1044953873959813188) (lf 3162407) (lf 3162407))) (node (node (lf 720662262378037388) (lf 837755296490520604) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197695649) (lf 900825484362317888) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307766132933) (lf 828750302432985110) (lf 130307766132933) (lf 130307766132933)) (lf 3211601))) (node (node (node (lf 319495) (lf 864776899422322716) (lf 319495) (lf 319495)) (node (lf 1026915284114751620) (lf 981884780365135912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874296242312) (lf 6051162634893771505672) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 974947) (lf 127555698163744) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 1116987273641295879) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 8264979109117012951084) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775721031) (lf 1044942874816839688) (lf 52232775721031) (lf 52232775721031)) (node (lf 3350935) (lf 972878685991010346) (lf 3350935) (lf 3350935))) (node (node (lf 12416458889) (lf 1117002667811340360) (lf 12416458889) (lf 12416458889)) (node (lf 135801968320663) (lf 1026920777310191670) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926708908190) (lf 7969876222341210996748) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457325)) (node (node (lf 10805829787) (lf 8412490002516081475612) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 1116998268757917760) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012120989734) (lf 7305703369191469744150) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3277151)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 10805813393) (lf 7379562406379015110684) (lf 10805813393) (lf 10805813393)) (node (lf 1026930679425286276) (lf 1035937872303800392) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870067985174806694) (lf 6051252716781923729434) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 614411) (lf 100059182333963) (lf 614411) (lf 614411)) (node (lf 26940786663433) (lf 1035933474257109032) (lf 26940786663433) (lf 26940786663433)) (node (lf 647239) (lf 5903651732698609958920) (lf 647239) (lf 647239)) (node (lf 974903) (lf 1044926384021225508) (lf 974903) (lf 974903))) (node (node (lf 10403094675) (lf 102259682131979) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 1035922479140929580) (lf 1450033) (lf 1450033)) (node (lf 1843417) (lf 7453151215494289850380) (lf 1843417) (lf 1843417)) (node (lf 3326223) (lf 1044957171152568368) (lf 3326223) (lf 3326223))) (node (node (lf 120409073885339) (lf 126452897726550) (lf 120409073885339) (lf 120409073885339)) (node (lf 846779546229620890) (lf 9150449853951027707962) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709958062240) (lf 7969714097152671875092) (lf 123709958062240) (lf 123709958062240)) (lf 3244351))) (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 1035913683047907356) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 1026940568519524428) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857723248842) (lf 999900282681540634) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 774698310208405636) (lf 125351036780551) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550791339) (lf 123151745466408) (lf 12550791339) (lf 12550791339)) (node (lf 647245) (lf 7969732104954111623176) (lf 647245) (lf 647245)) (node (lf 141303956185305) (lf 1044943976207532068) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1286293) (lf 105558217064459) (lf 1286293) (lf 1286293)) (node (lf 105564995960976) (lf 7379535399074901999670) (lf 105564995960976) (lf 105564995960976)) (node (lf 12765561280206010400794) (lf 6493974566855176880140) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3375389) (lf 1071967774337515594) (lf 3375389) (lf 3375389))) (node (node (lf 10477894764999764770828) (lf 1035951066443415563) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 483383) (lf 1035930175722405946) (lf 483383) (lf 483383)) (node (lf 1859779) (lf 7305793440084505690132) (lf 1859779) (lf 1859779)) (lf 3227975))) (node (node (node (lf 11074084997) (lf 109960223064075) (lf 11074084997) (lf 11074084997)) (node (lf 2751766533) (lf 94563100622888) (lf 2751766533) (lf 2751766533)) (node (lf 128107668906183) (lf 8486511200076538052698) (lf 128107668906183) (lf 128107668906183)) (node (lf 909415) (lf 828755800662294560) (lf 909415) (lf 909415))) (node (node (lf 1433739) (lf 94563100622859) (lf 1433739) (lf 1433739)) (node (lf 130304007577771) (lf 7379517379178834346028) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698569923) (lf 1044931879700398088) (lf 14698569923) (lf 14698569923)) (node (lf 210014640652382) (lf 127555698212902) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14563860629) (lf 109956263641095) (lf 14563860629) (lf 14563860629)) (node (lf 20669939732) (lf 900819986804178998) (lf 20669939732) (lf 20669939732)) (node (lf 1826911) (lf 7231916387398939181068) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 1044953874094030918) (lf 3309863) (lf 3309863))) (node (node (lf 846764701413179532) (lf 85767678656540) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1153027620096901280) (lf 8486403099391829803072) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1062977070778040516) (lf 6125057705276382412822) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3359063))) (node (node (node (lf 1368199) (lf 85767007469579) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 1116992771199516712) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175256455500821782538) (lf 7969624018563054534664) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 679987) (lf 8781532972581023940640) (lf 679987) (lf 679987))) (node (node (lf 139273) (lf 864791188308672523) (lf 139273) (lf 139273)) (node (lf 3288719403) (lf 8043645201829859950636) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 1044943974328483848) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 882806693846089776) (lf 3211529) (lf 3211529))) (node (node (lf 828750302433935496) (lf 119852807847947) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076626847213796245654) (lf 8412697182392592056374) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610177917086) (lf 8781541968785162420236) (lf 122610177917086) (lf 122610177917086)) (lf 3244337)) (node (node (lf 14966579355) (lf 7084369465202851627036) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 9150566950839874437184) (lf 15235375299) (lf 15235375299)) (node (lf 135805726957799) (lf 1044931880639922198) (lf 135805726957799) (lf 135805726957799)) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3424627) (lf 1106053) (lf 1106053)) (node (lf 123705863938193) (lf 8412580074508629049372) (lf 123705863938193) (lf 123705863938193)) (node (lf 47834057990211) (lf 9150566955237920948296) (lf 47834057990211) (lf 47834057990211)) (node (lf 136904835899593) (lf 7969714100451206758426) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1663115) (lf 105562176487464) (lf 1663115) (lf 1663115)) (node (lf 1333091880732491784) (lf 981894675969933352) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6375989323) (lf 7969687068957837836296) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 7453277329477995986980) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 981886979388424203) (lf 12013723795) (lf 12013723795)) (node (lf 4362477615) (lf 1026915279752052780) (lf 4362477615) (lf 4362477615)) (node (lf 136904298930377) (lf 8781316788803793485836) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277077) (lf 909834889216999492) (lf 3277077) (lf 3277077))) (node (node (lf 6862900449933387776138) (lf 136347495612427) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107357) (lf 8265042167208377647162) (lf 12685107357) (lf 12685107357)) (node (lf 1859683) (lf 8191093040436098662420) (lf 1859683) (lf 1859683)) (lf 3440961))) (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 1116978477548617756) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 1117018059967332428) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857051963562) (lf 8781650062872800903194) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 647185) (lf 126450682626059) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 1008926169741606952) (lf 26941055131685) (lf 26941055131685)) (node (lf 630857) (lf 7305658325498614562824) (lf 630857) (lf 630857)) (node (lf 1153058410315186392) (lf 828755801064947750) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 47832447049751) (lf 981890280943468608) (lf 47832447049751) (lf 47832447049751)) (node (lf 483379) (lf 8264979114614571089974) (lf 483379) (lf 483379)) (node (lf 122610245001371) (lf 8191075021639542636556) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522845) (lf 127558248497246) (lf 3522845) (lf 3522845))) (node (node (lf 10478164982626875768844) (lf 1035953265466703883) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11732417493144888000542) (lf 9150566947541339553850) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1603340847750594628) (lf 8191246162823429537812) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3490121))) (node (node (node (lf 13221601413) (lf 85770966990876) (lf 13221601413) (lf 13221601413)) (node (lf 6778298373) (lf 1026915279751708712) (lf 6778298373) (lf 6778298373)) (node (lf 119310502109321) (lf 9150621008329054142554) (lf 119310502109321) (lf 119310502109321)) (node (lf 909359) (lf 7305703374689027883040) (lf 909359) (lf 909359))) (node (node (lf 1695879) (lf 981879282806915083) (lf 1695879) (lf 1695879)) (node (lf 130304007577765) (lf 8264961094718503436332) (lf 130304007577765) (lf 130304007577765)) (node (lf 14161584277) (lf 909828288926007304) (lf 14161584277) (lf 14161584277)) (node (lf 141303889002688) (lf 1044943976341749798) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12416376969) (lf 109960491614280) (lf 12416376969) (lf 12416376969)) (node (lf 3691307031) (lf 8486403093894271664182) (lf 3691307031) (lf 3691307031)) (node (lf 53332690001951) (lf 1044931879968833548) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522857) (lf 1071984267951456326) (lf 3522857) (lf 3522857))) (node (node (lf 270367) (lf 1035913683047612444) (lf 270367) (lf 270367)) (node (lf 1597507) (lf 1008911876090331200) (lf 1597507) (lf 1597507)) (node (lf 1062977070777794724) (lf 1044925283570057238) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3293529))) (node (node (node (lf 9740061023700435124228) (lf 1008892084880637963) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120682653817520134) (lf 102260353220648) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504387) (lf 828743704423596040) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 8781541979780278698016) (lf 2023603) (lf 2023603))) (node (node (lf 9731940489) (lf 100064618528822) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 9150449846254446313516) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038389123694614) (lf 1044957168468213768) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326217) (lf 999900284157935664) (lf 3326217) (lf 3326217))) (node (node (lf 972878685320429704) (lf 123154631229516) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 136902151184567) (lf 8486511180285328752694) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338137) (lf 8781623033578455236620) (lf 6510338137) (lf 6510338137)) (lf 3391797)) (node (node (lf 53330676293649) (lf 8264961085922410414108) (lf 53330676293649) (lf 53330676293649)) (node (lf 55530505150531) (lf 8486529200181396406336) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805324288167) (lf 999900282413105174) (lf 135805324288167) (lf 135805324288167)) (lf 3391845))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 286725) (lf 286725)) (node (lf 10625756967207516225552) (lf 837755297698627612) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 11953940561512800755716) (lf 1008916274136842312) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805726941351) (lf 8191246163922941165590) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 13490004101) (lf 1035913683047514123) (lf 13490004101) (lf 13490004101)) (node (lf 819750800901554310) (lf 1116994970222805032) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 42336231399437) (lf 6051207670890045292552) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 8781623044573571514400) (lf 2023543) (lf 2023543))) (node (node (lf 11879587985) (lf 1026920777309929483) (lf 11879587985) (lf 11879587985)) (node (lf 909359) (lf 8412616112101741101100) (lf 909359) (lf 909359)) (node (lf 66526963769417) (lf 6051198665889813790732) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293453) (lf 7969885249331675054128) (lf 3293453) (lf 3293453))) (node (node (lf 85232590831888008332066826) (lf 136348502523980) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3959775259) (lf 7379562422871689527354) (lf 3959775259) (lf 3959775259)) (node (lf 6510288929) (lf 8191029990041315360788) (lf 6510288929) (lf 6510288929)) (lf 3424567))) (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 8265006124671624773776) (lf 8412616103305648078876) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 113812943986883) (lf 9150611991234194735176) (lf 113812943986883) (lf 113812943986883)) (node (lf 16040960227) (lf 828753601236353050) (lf 16040960227) (lf 16040960227))) (node (node (lf 81000833945388945089052676) (lf 9060319272) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10994520702000933650442) (lf 5771984936) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893198023) (lf 7305631303900850290696) (lf 13893198023) (lf 13893198023)) (node (lf 25233924214) (lf 891813892295540772) (lf 25233924214) (lf 25233924214))) (node (node (lf 1220629) (lf 1035930175722176523) (lf 1220629) (lf 1220629)) (node (lf 3288670225) (lf 9150566939844758159404) (lf 3288670225) (lf 3288670225)) (node (lf 52233044189259) (lf 8781325796003048243212) (lf 52233044189259) (lf 52233044189259)) (node (lf 3277079) (lf 972886383511928902) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236557) (lf 1035947767908483083) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362559543) (lf 981886979388571706) (lf 4362559543) (lf 4362559543)) (node (lf 15504023779) (lf 7231916391796985692180) (lf 15504023779) (lf 15504023779)) (lf 3178821))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 9150593952646429409308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899512329) (lf 1026943867054456918) (lf 4899512329) (lf 4899512329)) (node (lf 7315693645) (lf 8191093047033168429088) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370723245044590002182) (lf 819749699241558060) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068532859376786292772) (lf 1035951066443415592) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396644405983100600336) (lf 7305676339897124077576) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 893021) (lf 1044931881713664038) (lf 893021) (lf 893021))) (node (node (lf 84023517546408279781031942) (lf 1026926274868150279) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 864791189114060854) (lf 12282388627) (lf 12282388627)) (node (lf 120410617757850) (lf 828753600296828940) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326241) (lf 1044943978355015748) (lf 3326241) (lf 3326241))) (node (node (lf 103914386186381) (lf 1117019159478976523) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557171361) (lf 9150611983537613340730) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108474425541) (lf 5903651740395191353366) (lf 128108474425541) (lf 128108474425541)) (lf 3457357))) (node (node (node (lf 1105927) (lf 819740897712504843) (lf 1105927) (lf 1105927)) (node (lf 125355869642914) (lf 900819985864507432) (lf 125355869642914) (lf 125355869642914)) (node (lf 1044945627757707400) (lf 5460866824533992112136) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 909361) (lf 909828290536620064) (lf 909361) (lf 909361))) (node (node (lf 1187857) (lf 1026915279751708683) (lf 1187857) (lf 1187857)) (node (lf 6936768500368374268044) (lf 7379535393577343860780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14094467220) (lf 7305793433487435923464) (lf 14094467220) (lf 14094467220)) (node (lf 3260675) (lf 1044931881982099498) (lf 3260675) (lf 3260675))) (node (node (lf 12416360585) (lf 1026930675532202056) (lf 12416360585) (lf 12416360585)) (node (lf 135802102669479) (lf 1035927976699068470) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025195727) (lf 999900281742016524) (lf 123710025195727) (lf 123710025195727)) (lf 3375405)) (node (node (lf 253975) (lf 774704902915325980) (lf 253975) (lf 253975)) (node (lf 13624713411) (lf 1008911876090413120) (lf 13624713411) (lf 13624713411)) (node (lf 65427854647335) (lf 6494019608349008805910) (lf 65427854647335) (lf 65427854647335)) (lf 3473755)))) (node (node (node (node (lf 155659) (lf 3408241) (lf 155659) (lf 155659)) (node (lf 123705863954589) (lf 8412553052910864777244) (lf 123705863954589) (lf 123705863954589)) (node (lf 13490495621) (lf 981894675970048072) (lf 13490495621) (lf 13490495621)) (node (lf 8781695141208057757862) (lf 1044953870872805398) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 106507) (lf 94567060045864) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 981890277923356712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939107644646129676) (lf 7305586267904576503816) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121147447) (lf 828753601907441700) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 864793387331960843) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 981879282807177260) (lf 11745452199) (lf 11745452199)) (node (lf 1549304248956297288) (lf 828743704692031500) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3244303) (lf 8191327243009885143088) (lf 3244303) (lf 3244303))) (node (node (lf 120407194837147) (lf 123154362794070) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366643826858) (lf 8265006138411358617658) (lf 103366643826858) (lf 103366643826858)) (node (lf 141302345490593) (lf 828750302298767380) (lf 141302345490593) (lf 141302345490593)) (lf 3473723))) (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 981870486714155036) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 126450683002956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040878251) (lf 8191120065332397817882) (lf 16040878251) (lf 16040878251))) (node (node (lf 95118293049477) (lf 123154362794024) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611234467) (lf 126450682921000) (lf 11611234467) (lf 11611234467)) (node (lf 16040714439) (lf 6493992579054663139336) (lf 16040714439) (lf 16040714439)) (node (lf 141303956299993) (lf 1071957877390688292) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1220755) (lf 900825487919087680) (lf 1220755) (lf 1220755)) (node (lf 864788446912544912) (lf 8486529189186280128556) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765570287955625001034) (lf 7453178237092054122508) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3195163) (lf 972888582535184458) (lf 3195163) (lf 3195163))) (node (node (lf 51129505521685) (lf 1026943869403299936) (lf 51129505521685) (lf 51129505521685)) (node (lf 532527) (lf 1116994970222952506) (lf 532527) (lf 532527)) (node (lf 1892579) (lf 882806691967041556) (lf 1892579) (lf 1892579)) (lf 3342661))) (node (node (node (lf 4630683653) (lf 9060024331) (lf 4630683653) (lf 4630683653)) (node (lf 6778298403) (lf 837764092583575592) (lf 6778298403) (lf 6778298403)) (node (lf 119310502125765) (lf 1117018059967332438) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941677) (lf 7305658338692754096160) (lf 1941677) (lf 1941677))) (node (node (lf 1433745) (lf 900814488306286599) (lf 1433745) (lf 1433745)) (node (lf 11068532859376786243596) (lf 1117019159478976552) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1794259) (lf 7453277314084833198088) (lf 1794259) (lf 1794259)) (node (lf 1941693) (lf 909828290939273254) (lf 1941693) (lf 1941693))) (node (node (lf 10805764245) (lf 1035933474257109003) (lf 10805764245) (lf 10805764245)) (node (lf 3422855189) (lf 8412580088802280210486) (lf 3422855189) (lf 3422855189)) (node (lf 6510321741) (lf 7453250294686092181516) (lf 6510321741) (lf 6510321741)) (node (lf 3211559) (lf 1044957172494745668) (lf 3211559) (lf 3211559))) (node (node (lf 846764701413228692) (lf 864776894657396764) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 141300197630113) (lf 8043681241621995257920) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307766132901) (lf 7305631311597431685142) (lf 130307766132901) (lf 130307766132901)) (lf 3244369))) (node (node (node (lf 581639) (lf 864776894657298443) (lf 581639) (lf 581639)) (node (lf 125355869642884) (lf 1008906378532012072) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 6272523563778688778248) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 7305793446681575456800) (lf 974931) (lf 974931))) (node (node (lf 139277) (lf 1116987273641295883) (lf 139277) (lf 139277)) (node (lf 8707709974640019669132) (lf 7379562415175108132908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775720983) (lf 7453376393276635529224) (lf 52232775720983) (lf 52232775720983)) (node (lf 3482023) (lf 999900283755282474) (lf 3482023) (lf 3482023))) (node (node (lf 14563942537) (lf 1117002666804314123) (lf 14563942537) (lf 14563942537)) (node (lf 828762948696850582) (lf 1035927976699150390) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123160269373598) (lf 8781532961585907662860) (lf 123160269373598) (lf 123160269373598)) (lf 3506477)) (node (node (lf 10805829783) (lf 8486276978811053899804) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 8265123235300205346880) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777123) (lf 7453277321781414592534) (lf 131407277777123) (lf 131407277777123)) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3539313) (lf 548883) (lf 548883)) (node (lf 12953329821) (lf 864776895462899740) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 1117002666804428872) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 6272613645666841002010) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155211) (lf 102263641554984) (lf 1155211) (lf 1155211)) (node (lf 26940786647049) (lf 1116998268757737512) (lf 26940786647049) (lf 26940786647049)) (node (lf 778319) (lf 6493947543058389352456) (lf 778319) (lf 778319)) (node (lf 7986798679) (lf 828759099465662500) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 102263641784378) (lf 12013707411) (lf 12013707411)) (node (lf 26941189365801) (lf 1116987273641558060) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711885001) (lf 7969660049559096819724) (lf 16711885001) (lf 16711885001)) (node (lf 3178773) (lf 8781650074967428808752) (lf 3178773) (lf 3178773))) (node (node (lf 102815008776339) (lf 126450683002891) (lf 102815008776339) (lf 102815008776339)) (node (lf 102816283967642) (lf 900822185156345914) (lf 102816283967642) (lf 102816283967642)) (node (lf 1153045214564909216) (lf 8781370836397368541204) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3309887))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 1116978477548535836) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 1117012562409111628) (lf 1646665) (lf 1646665)) (node (lf 130857723248810) (lf 127555698114586) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 774704907479523466) (lf 125353386082344) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12550758563) (lf 125351037157416) (lf 12550758563) (lf 12550758563)) (node (lf 6510207049) (lf 1044925282630533128) (lf 6510207049) (lf 6510207049)) (node (lf 141303956185273) (lf 8191327236412815376420) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220741) (lf 105562176667712) (lf 1220741) (lf 1220741)) (node (lf 105564995944592) (lf 837769591349788726) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765570287405265141786) (lf 828750301761896460) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3391773) (lf 999917876880851032) (lf 3391773) (lf 3391773))) (node (node (lf 10478164982626875818004) (lf 1117015861950873696) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 483359) (lf 1116994970223034426) (lf 483359) (lf 483359)) (node (lf 1859747) (lf 7969876226739257507860) (lf 1859747) (lf 1859747)) (lf 3260743))) (node (node (node (lf 13221568645) (lf 9060401163) (lf 13221568645) (lf 13221568645)) (node (lf 6778331173) (lf 94563771711528) (lf 6778331173) (lf 6778331173)) (node (lf 119310502125705) (lf 9150593986731289870426) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927759) (lf 7305676353091263610912) (lf 7449927759) (lf 7449927759))) (node (node (lf 1695883) (lf 94563771711499) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 819749695282135084) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 8781442887394336833544) (lf 14698569875) (lf 14698569875)) (node (lf 17249018081) (lf 1071957877524906022) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805764233) (lf 109956934729735) (lf 10805764233) (lf 10805764233)) (node (lf 169328146415636) (lf 8043681236124437119030) (lf 169328146415636) (lf 169328146415636)) (node (lf 53332690034775) (lf 7305703363693911605260) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408169) (lf 8781623065464292442182) (lf 3408169) (lf 3408169))) (node (node (lf 1302559) (lf 981870486713860124) (lf 1302559) (lf 1302559)) (node (lf 1153027620096835744) (lf 9150485886046581620800) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1062977070778040484) (lf 6272631657866327261206) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3178841))) (node (node (node (lf 1630343) (lf 85770967367708) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 864793387331960872) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175256455500754599946) (lf 5534689829625983565832) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1666396739890462770) (lf 7969885240535582031904) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288604689) (lf 900819990092513334) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 8265006130714777223212) (lf 3288719399) (lf 3288719399)) (node (lf 65427317907479) (lf 8191327221019652587528) (lf 65427317907479) (lf 65427317907479)) (node (lf 3227913) (lf 891813893100847152) (lf 3227913) (lf 3227913))) (node (node (lf 972865490509791368) (lf 119856096297036) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1107986675685179542) (lf 8486484158687564480566) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1843297) (lf 1044946173620207628) (lf 1843297) (lf 1843297)) (lf 3260721)) (node (node (lf 14966579351) (lf 7379517370382741323804) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 8412724209487914467392) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 8781442895090918227990) (lf 131407277777095) (lf 131407277777095)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 123708011454621) (lf 9150449837458353291292) (lf 123708011454621) (lf 123708011454621)) (node (lf 98530627489893313900199942) (lf 8412724213885960978504) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080093924) (lf 6493992588950267789338) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1155085) (lf 105557411561483) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 1008916274136809512) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 6051252706886319079432) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 7969786163542802956324) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 1008908580172857402) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605737) (lf 1035922479141011500) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101272265) (lf 6051207673089068548108) (lf 15101272265) (lf 15101272265)) (node (lf 3326229) (lf 972885284000301124) (lf 3326229) (lf 3326229))) (node (node (lf 8043492070650799079562) (lf 1008926172358901850) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559213) (lf 8412616119798322495546) (lf 12953559213) (lf 12953559213)) (node (lf 6913040483) (lf 828753600833699860) (lf 6913040483) (lf 6913040483)) (lf 3473729))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 8265123215508996046876) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 1117019159478976588) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 6125057710773940551712) (lf 1941613) (lf 1941613))) (node (node (lf 385035) (lf 126453166161960) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 1026940568519524392) (lf 26941055131661) (lf 26941055131661)) (node (lf 794701) (lf 7969741112153366380552) (lf 794701) (lf 794701)) (node (lf 1153058410315186360) (lf 828759099599880230) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10256632915856606773254) (lf 981890277923356683) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 417827) (lf 8412553067204515938358) (lf 417827) (lf 417827)) (node (lf 120410684874907) (lf 8781370831999322030092) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178785) (lf 1071978769453793374) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397525) (lf 1117018059967332359) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 8412724206189379584058) (lf 1581121) (lf 1581121)) (node (lf 1603340847750594596) (lf 1044943975133790228) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3162443))) (node (node (node (lf 11074183301) (lf 85771235426332) (lf 11074183301) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 1035922479140667432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595131529) (lf 8486529217773582450784) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911055) (lf 7969786161343779700768) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433759) (lf 1008900883591462956) (lf 1433759) (lf 1433759)) (node (lf 103915728511117) (lf 8412535047308448284716) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564237461) (lf 972878683709308936) (lf 14564237461) (lf 14564237461)) (node (lf 3162371) (lf 8191327237512327004198) (lf 3162371) (lf 3162371))) (node (node (lf 14563860617) (lf 981894678989979720) (lf 14563860617) (lf 14563860617)) (node (lf 11437512780695877238806) (lf 9150485880549023481910) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087639) (lf 882806691430170636) (lf 6376087639) (lf 6376087639)) (node (lf 3162411) (lf 8191327257303536304202) (lf 3162411) (lf 3162411))) (node (node (lf 6375612447) (lf 1116978477548240924) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 1026926274868248640) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 6494001593950499291158) (lf 1892455) (lf 1892455)) (lf 3342681))) (node (node (node (lf 9740205138888510980100) (lf 1026906483658555399) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 88859811120685952419553286) (lf 981886979388424232) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 981897982089117834) (lf 7231790284410349322248) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 7969903254934091546656) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 981884780365135883) (lf 10805715085) (lf 10805715085)) (node (lf 385067) (lf 900814488574951468) (lf 385067) (lf 385067)) (node (lf 1777753) (lf 8781650052977196253192) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 127555698294832) (lf 3178765) (lf 3178765))) (node (node (lf 972878685320413320) (lf 125353386082380) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16711622839) (lf 9150593966940080570422) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018337) (lf 8781650055176219508748) (lf 53332690018337) (lf 53332690018337)) (lf 3424565)) (node (node (lf 10625612834976808796176) (lf 8412535038512355262492) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55530505183301) (lf 9150611986836148224064) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 127555698081814) (lf 128108608413863) (lf 128108608413863)) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p37768 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20bc39650eb811e03b41628049014943a6086813ea1cf0bbc872c1010669438e1bd8334a1c307bc07250df846a09aa86ec23504d1436e06680d10ae91d863b082a6a15f01c402a808a8e2312b430a40c78e22031a7cbc15d06f1280e22c808a8e9b1d3405449f393e60eb45014725861a0cd238ec80b0e391c3e03480c700d21c3c40f8725215e04fa295c3c103fd149e29585271f2d43663d886f28dd701a404a86eb2175435e3d287a3078542168428206a1ab0f8c23b501585fa4052869c7b30f8320c43e050d181360c2407250b780d242da819c06921a11ed6063903302811c2e063870b0e1e20bc40f86f30f6a434603f8009083d433e08090cd80ea0c2c07250cb888e131a861c1e30122430a864c0d101c60cca863c3c114291d561ae8754a18b12c42ba50c382220d7482a50c1807e02a285fc0d1066942ee249806907c642ea85ec0692177110421050b9818e1c3c37b8080a16f002403f47158e2a031a85ac2bb066542ce0348140a1630e9c0ff50af86b60a1a856c6f70f9d42ae38580c6a15309bc13d481b906e206c33b50a78756298a852c0690526010c03e47758dee1dd2851c7330105407e1df83348eab01a481c87ef0eaa09e400a8007203d40e603486fb0e5240e2811c0c72046081a813c01b018e409c37147658fde1d923d5c81f0f55428611b82ec8f771e643dd474d8e9a031a84fc05b05ae427611b82648e1b1c340634fa3818e131c7d1870aa13741dc1e1509982020cba84bd05703fd425603480e9014a01fc849c6f70e054246088813e85430e1c150508f8a92132c2ab8530a01f01d4807508381be420a846c0930541422e834908985321d6c4145087863e0f0a3c5c8370f15421681a8742a107033419a5081820e0cd283fc7d30f321c2283ec7650fde1c1a83dc30b066941e6112859aa0ef20943ce507580c6139a839c30b050d41c6353906f8d92208c41b8834a0db1e043adc8150eb541ae28a84e2a01f0c2c80750698d121a9a833c8450fc720dc3f150658c2e175a412c82710491c4e38980c6a0c70cf41aa5061867a0d4a808c0ff20211bb607e86eca0bf08d4132505d82e6059c271505b85461d8606390270ec11d7e417875ea0b308bc2f282808ea3207c3a850578e861bde40f86f6a09f01b414a904ea0ab01ac0639033028d1e264218788a0a70d4c828cffb0d4d413e020807c8e0320c43804f978cee1b247cb8818a09b3e0c3fd503d812601b4117903d0546412e3a7904990621d82823c06d207940c60ec81a7018e029c3a6c70b105e1bfa376c09700a202c2375c7bb018e1bb438a46e18e9a1d5437086eb0de61ee481850458e1e031a818d0310101410e1ef9041818e1084387903f903e1ed281ec22f04f540ee08886e8a07301f4002813ea06f40cc06346e98dd2031a81ac81f0e4940ce392881f0e1d1ba637487108ef31bac3bc503180121082808c09703924042390c82f0e4140be035804301e2404e03e8733818e404c379472790161cca374c6e90e4e04fa80dd01b0e9940b60f0813ea05718641355029905e1d32397c8310e5d1ec641787b0a04f20c438650258e7e0802811d0130e7d4086393880b0ea5407e09f807d203b1c8480dc82f0de540664188718a02f1bac3aa426f8eaa031c375871284cf099c011826e834302640d05015845e09e20d0c11b03411dce19480c70ee6404e417870aa0230164058500f846a0a1a409c66b0ddf1bbc4094f859f0a1a92806c07707ca10c2420c02500720992378c8410de220ce41986c8a0171034270500981320682803c4ad0ae940161bf86c09fd73fac3c45003847e090434250018a2e3ffe30d86bc86a309241a84ffd824e05da7fdc8230efb20dc3be4ff98d2e106c27c4ff7899e138a7fac69d0db20df43604ff39f7a00ea7f8c0e30ae53fbe10a8fed826a073a7f5c8430ef53efe1aa877f8d923efc3bf4fe98a02106c7ab47e190861f8240ec6770fca209c40e47d590861f527f3c7391fcb209c3bf4fe38a261b5c35e4fe1847208dc1ca4fdf895a3eda7cfc3ed1f3d3f7636b86c49fb70e6c1ca4fd9819a03442b64fd7895a07dc2b64793905e1e4a7eac39f0da13f4e21f8cf4885b01dc2164fd1801200140008495087e13c420f81411f9f1edc7e6c80b0e4d3f2e2178fc98be217ec3424fc781ae037401d4fc58c823f0e2e28fc18d921ffc7dfc82710713ef611c823b0d093eee03b84a708593ee603b86bd0d3610d26c3cdc31b0e13c46de4fb783e215b27dac69b0d853ece06580d9044d3ec628e86c49f5f0cd47d6c0df044d3eae31286210d361a127d4c071020a022a7d3c07108be022a7d2c10707920cd27d1c82f0f953e8618686629f3f0274253847e8adf1b6c368456b8ade03842b54f9d87461b427cdc3a10da13e6629786c90fc23e5e42188329f2b08f415c4f938d4e16fc7c8c8230ffb20dc3fe4f8f858e3e36364876d102a20ea7c5c6830cf607cc1b94f898a9214c27c3c1190246073a7c2c8211f07210c4204f818cf63dfe36b837f1efb14843604f7b8246067a7bcc67f0cf618443058313050d1aa634786a89eef1344269803a9eeb08f4187828e9ee715242ab8f71899614ba7b7cf6f0a0614145e84f6f979a141c5f34f6d9eda2d542838b6a9edb140c2828b589ed72fb45fd850117ad3da61918645058d3d9e25e84c31875) (ReplayFast.packedGroup 6 0x1b9a8f0c19503a5477e25d8984a3bb103427451b1826a221c8d891db8aa626124cbc5370abe265a8ecc2b11fb546c68d891d78d1241c28eac8250d4d474e2d48634929f0eb44a751d18122024c8cf51cf832a150a299c5590a6547363d487cca39704e427351c98b5a16ac01d51998aa246628e3c4cf0a8147160ca91c3899e150a8e0c6790bb5468604880930736468210ec39b11d5083e10e820f01c946fe1d0839d129e0e9c49351bd826a138a8ddc08f01260e841d1894f11d646e619182caa36f152c4c251b587361b428d9c511201546c63218984a35f0ac431b51ad8c8226f28d5c16b039d46a616682511179469e1cc86d0a34b0e7449351a385620e3a8d0c927233f0cf41c4519d859a094c45e519ba0de1a928cad1950e714666048808f03f606e28cbd08f0fca465641286a4a327025c07f80e4a3230084132518f87ca113c216513183fe44c4052518d80ba02ca8c5c05f04d5462638087b2a30f108486c8080a30b011c03580eb230220c48c1c7210dfd46060d680a4a2ff0be41e083bca2fb16bc31a517b808a10f42109179a1b201fa8bbc051016545d60f9811b033945ce28f8594a2e302948988200a2df04147d3c0571f4d45b60f3835d027d45ae2e8841508b6138a8b4c11503da06fc0ce516781de012c24580a8a2571934895516580aa118404550fb8b6e43ea8b1c5250ad9458601b8117023210d4300c6010c0a1a128afc5250ae94576267854687e30fc41f786848ec3024c17f83870ec1456e80d827aa2b308ac852901b04f1455e228842ea2ab125c3df5153878a1b428a8c03f088e122c03f914fa126029a8a6c5a90ba9452e2a486e6a2930c34199514788c205e2870c07321c145162cf85c2a2870c0482251418cc644fe2d7863aa27b161c263513b87be107a89cc64f05dd44de089814ca26b00dc21651338402029c898c7010e8144be2568434a25b12b4219512b8b5218ea894c5af0c21449e22585870106415c100512587ca448e256842ca0b300fc0749058a243122c053511f835204aa88ec5870401446e228842ca2333ef41355117828240868108280a22b050400dcfcd00350b962e886bb0c490b8e17282e30da1444e1f2842ca22300e420a510f8f7e1c5437987bb0102002420f510d82821c8438b414789ea051a812c7bf20493f867f08264a15742ac100510b87ca10d2884c02b04c9441e2ef8434a20b0e140c251039f7a09b2874c6f70101435625783e5085d432e0d1812aa1870f7c21050c18c9e0ba2175c7a30d910b9e17586cf05cd08ee132823b0c7542f632087f8a16707fc855d0310e853f4e0528fd30e0542a637b8082a12b1744133507d8c9e0bb282cc0a520fa0a8a81ec70320631c6c09543eb87d60fa4342502f80b60b9405a4fd38dee01f21bbc7c910710dbe1b7867d06ed1c3e03a870e8e9b023c3a64fcb80da42a27d7c0eb20613dbe03b8fca8dd7126c37546e180de1b827b5c1db205d0a8604982a0940703d48654843812a435241fc303218520f603790589077023c84a4837820e3eba41acf6f1ed520c60ed90e8905f01dc501482783b642ca40fc4952179205604790c090170bf481e480980be0992403c44b1fa50206034808080fb01a403e407f80d201fa041c06901050616048818484f301b413c40a9811e02a2151c0930545061e0488186831702440c5442180de1082052c08f014911ce04a8472883f01bc20f442580de1092211c06f08450626048818884fb01b413e428180da0a0213dc06d04f509fe036827e828f01ac0a3414180d605020a1c06b028505160358144827f01ac09f4471812a11c223ac09508e9029e04780a6854f024c1534477812a11da152c0930549201641388068f0f209c3c34759904e1d623ffc8270ffd1fe641b88348ed320dc3b44737906e1cda372c81f0dc91f6640f87d88e37207c38d47bf905e42aa36fc82f0dbd1e9641787be8f471e943d147858f4a1e123b8c7a50ee11d763d2875c8e7b1e9439e47f78ff21fda3f4c7f90fd11f263fc87c88f7b1fe43de473b8ff21cea400c81510111f1e40a87c68fe320544004677908619da3f7c84310091e663cc87f08fbf1e643ef47d38f321f4a3d7c7990f5d1d2e3f7874a8fdb202c3f647db90161f6a3a2c80b0e891b8e41886e28f5320c43d4474990621d22364c83f0d9120e641e86c8906b20d4364481990761b22373c8390d9119de40c867680371b9c00d46e58dca006a371c6e300351b7e36f801aa12f03c40349096a2030e1c0f182ff077940560369014a05b0444035902ca1fb076487e507380ea41ca800c69b200143fe0318fa688ff027423f40b9812e02e205ac09701690a1e03a8286851f01d4147428b80ea0a2a144c07505110a3603a828c8573026c15c4f9581363e52217c077085d0536039814c8167025c05940b1812e02c205bc097016d022e038808a9ef702647bd419f8132067a0cec099033910c603b8430886701dc2194fbb87da3eea7d4c0551f513dd603a8f748e331bd441887190255425e84b807ca1fb024408781a5030943ee2da803aa1f31e043b6c8150ed9413e079904ea1ef0be407b83c1065142460f1806d06ba424287ac5d1082910d603b8434a1e707c42ba50f1a06a1e52877c58d21db07c42b9479787360e4a1ecc7ef0f2d0f461ec86cd07a11f163cc87c48e5b)) (q (ReplayFast.packedGroup 6 0x142a977c07700ea01c465e8e919d220a5c7614dc9a5da037406c807700ea25842c38dc91d9a3b6c9778e4e9b93037406c807500e625642788de11bca3724977c56d02ca3fda976c07700ea01c421f844b19794bae267856ca57f185c30e92bea5d34b9c13a832512994b9e19288f2a5cb241413a89baa5c70a441498cd0a5c348049228352a5bf0f7c20052dd920209d44d952db8dea1ea420052d9920226cc13a88ae992701dc039807119ee324c2788cf2a5af0c9449b52d58c3a09aa969c99511fa09d445552d181ba03642b94f659dc63d642f28f64a59f3ca42f28f3ea59b01dc03a869b22514b2e32a86d4a5930efc96152c785223352962c195039d4b0e06d80cb06692396128825711c94b0614a82931d2d4afe47b827512d14af603b80752577169c30852b9852a3bda95bc01d005609aa819c6f90f6e1104819517f83ba45fa95ac2f71f954ace370827aa563048408b81cea55f0f7c21d841ea55b0c1413d50e9898e43a43e752ab804a00b401980391eee1392954c7ab0f854a9e257842ea54b17fc90a52a38cbe16bc30552a1861e0b54199529f87ce11fa29dc53b20114a768018286a5370e74368529980d607a43895297819603241f3806100754a5629e8f9ea5270bf41405291823e0532947c0fd01154a36209805f0bb54a2e1d181d103aa045480449b5873226d2944c07300e208940bb528780ea0a2401880e4a50b208c3fe85bca4fb191c93e52838db63f52940c4e909a2105293fc67306ad49f61ff85bca4f749ec3f885bf0cda19cc3538ffb06ad49ee3c0882906ae49e633886a6a4ef07440e7927580b202d292cc5a724b149ce2a485590a5d49c628a8ff6a4df017405c513f813a026c89f526d87a649ae18a866aa4d31ffc408526784ea3b52932c69b0d7f1b6435f5263824e0d5a930c6d90a361b0292fc40d08d1456e8ad8080a4bb3bc46b482bf1dfd496e3ea84faa4b318642ea525784a6171292ac09d01321512929c34d0d09363e331863c9b13363c6c481a71a1d4946411877d20c5493e3479070a49b0d54925c785105a1a92924c09701360bb417386512455491e28884e0a48b1fc43c0524386760d52920c097013204d40e950538676414a91fc251247b1dfc830523ba28218e291cc8230efa418291bc9ad246b027404c915ca467007c01882648bdf17bc342481390262062918c8190fe216f2917c2ed245b03540648334a457007c018826aa4530cf47df5227807e01fc8498814a44b025c04c821903a1488e37788189a7706a469d5221861e08f4144521fa03a04fa90ec30b2429486e02e80b4a433090c1228684a42f024c17a8712a42b08d4144515787ca455a909c5e508453a0618181eb208939ce740857d0b0e39ca740cf4b0b0239c273fce811ebe160473f4e818afa161c740521187920cc2907c107241b07c4072520b895e10ca904c3090665481e18482d1240b08dc15c52039ad2011c6d952018c82265a8ffc5c51f221a9a8fec485090234428fdc66b0dde20a28bcd179083d419e8338530a3f311fc31e51f7807e47d624280a6a3df07840888184a3b7013c09551bf821a044468147b580d61ed28ddc063236f174413551b180c600ea8d6c5b123531a7c34251a585ea08b415e82a2a343038c06882890046022a81bc1f302360532136c4a704d93e060ed90370289271e14f838e866f040405a4331866e033c19849bd9fca1e724dac343071d269e32a866a932f167c2df49858caa3b5a3f7c5eb0fde1fea4a7c5210b2d242e36c86d0910f04540ce421da362271c4a7821d0dae3e044c289b4843b253c39d890b043a221c048808f037207e47c089850b3626d24c2c73b0122023c10e8887121606ec09387e9012a14cc7fb89a6929f46c44e3851b129e46848d6494f9072242e10e91db110d0876485821d0c7e253c4d391b71071242e10e863f1f02253c4d38095011e1f243f4899709c226141fc854b091d087610e89bd2362271c32091a5136a1b5c4a789a7236e1b4440c876d237508768d289b52362271c36b8f81043a187435e869d121619348df86d0a34b0254048894f134e152429987e11f0246844de86411065468610e91b1138e1934206861d09c2467633f85d49f0346c428d89c6929f04d44a7496b899e13824a7d1b1138e146c7fb49278a263fda475c4b10cc522f61c086c084db0fb4217421d92d646c44e3821d0dae3e0210ec21d04da23aa3f3c6510da1087610e91f084db09b445e89bd09c2265c3f3876d233922f66a1821d929e049c0478093117a08743c0877b0eda1e248d088eb0c8a0944166421da0c60d64493825104394676324919c84db253c8d889c7011e024c4c284dd0c8647bc2a7854b0aa626d44d388870dae47cc475826d234a1d9c8d451a5a362271c36b8789234a350e32686d084db23ac0308095011e26f420a825b00720f9c1368547038a350a8f9c3a323e3193c368519d811e024c8ce51ef87f2023c04a89850c860ddc247494f929e25aa8efc33b0f0a0d4a4a7c4e3129e3e068ef89b4929f19ec8d889c70dae1b048d889c71f020e044a7890aa36346c48f6c82320d147ae33985bca36346c44da84bf130946c68d889850fc6265c2718511097a25aa4cbc091012a13242678997134d47a62af8536a3cf133c27351a5a3a246928f2c6c7011e024c8dc51e38c86) (q (ReplayFast.packedGroup 6 0x3640e586d10b1e15b270dc07100ee01cc647810d1c36326c0f0910d1b61386e023807100ee01cc647810d00ea32f406c8029033e068c09587171b7f1c848b64c7f89fe3fda1e2c26f00e201dc0398c8f078a33c42778c7f19e536c6023911e9b4304ac38d873098ff049c06e80d9046531ee1fc91e6878b14541e2499f835a44ca3dec67b09c513de02380eb1c35113633f84e6878b01c403b8073191e0f14678851b00e201dc1378cdb00e6323c1e28cf102e2329c3de858109ee049c4db844d07f2139c267855f133d1ef603b807100e6323c1e2826f024e037406c8cf30a16130c2b689b7099e1a3427383f9089b1a943de844c878b13bc28085050a1626da137cc7b04de01dc03883c5262a336a1e2c26f078a31fa63dc44718f50f160b583c499030b140544c7b80ee09bc2208f1b078a05ac6da4c778b4e17524c7c8290d5509be1e284df1902263c137807300e214540b8844118ee4cac63d4d9b8f8211ca6c2d301190b4b0c1e5c3cb22a532064c783c504de3214261807700e232046df8db1092e01cc6c280751b4210dc016801d02e2364c20a930b0ba221646cd82931ed536c603a807706063682642c4df0789320e32a85e898fb1e141ac498f878a01dc03884df18fa11046d848578d1a1a921e2c26f00ea01cc038802b078a4c84641932f131e1284642933119a2324465f80fb05ee10e427a8ce910ae4bec94c8cb5202e08ac148933386ba09e2998c43f131f01dc038855500e633c4647857d09de4cb44c7532fa64211042258077261a3b642aa807300563c1c7028447092e0a5417b8f4325f64c3c99681651cee160442c8f6aa65b05942ca53258d4e3fec1aa43c5878a320e03b8c830882112c6dd4c8380ee01c46418c80878b4c9499083c525854c96992932180ee4c84220844b1e4d3216220843f19094c96137932507964b0a992c5550da205942cb92c3264a110421f807300e232a4648932b8b024ca627a898ea64b10dc03b9325261a0e04980532580ee01cc0388ca719e2161c64784ef131d32160388cf884df09bc2208c84a647097c2dc8414a613192412d835925db49142e24c85990a4bb4984826f264a112c03b93231e4d411e17e9046a2b30a4c8ac53258db64c94220807725864c9e2258f06a64b110476c82f7052a4c6c07981e70ea94c6e03b807308963812137d30925da321403b807300e200ac98d9321264a33c476c8c8f19ea111467392fb196608ac99186db0b1e4b0c6538ccd01f20a4425c826ea64b4c84038931b005610fc67c8439092a33a497d8cb5264601d40388cbf045601cc64886db0b1e4b0c6548cd101f20a44137c2f703b6019c1ae83c104f2214c137532382ca166a990c07700e2336c21f8cdea63f1a7c1c152b585224ad298ec1db040d41468289242a63701dc0388cf7087e33ca98cc0db01960cca98bc19526270d0c1c853098a2a4bb2925d24b20c54bb69848c8509be4bb4220807126264c5621c8cd8a6274c240b58c84a6134bb422080dd01b201c4984857319ed4bb698a8c8526264bb403b816b25c94c56642931300ee01c40b58cdaa6274bb406e80d900ee4c247a992eba5d61382976c4c3190a01dc038802b09be3b6498492eca62319c41aa53098986142c4db8505131d4bb6678930d25f64c249874ed980ee01d49768ed8a61f112c758530d88963d52642c4c3086e01dc03a8071005a00746428da1190231fc6df930d082a17449848d9aa61b3214985c07700e2320422585151b7532162208c84a6130a4c45742339fee15d2118c233046219da642c07118fa321463d8171190710fc6414c8580e201cc0fc81770a2a01c49688c84a60f1edc81f8fcd208a003c0a052c78b4e175a661d2c719851ef63de882aa60b22240fd8950a607189431185a70bb54c0606d80cb0c4a19441994faf81223eba97fc59f0b794bf61818754a5f717448c546138efa0d62307c6130cf2183a97cc4431e554bde2e892b69c3706b49784d2d9a5a386c0d48d389a5b06b40d28d2ca5eb1a2436a525187c611c264ac82318f31df41a94c6ba4a21aaa634cc6918f6319c0d38c7898d331a463581a9192931a60d681a518d14bce12d86490b894bc681e80a6a5df4b9466d51878032001c8c352c5873a4b12285c51b0a154ba6022807f08061ea437a52578c92495a63fc07718fe11042238db498ff01dc0388c81087231fa972c441088e3c6a35fc69d06fa1afa96ec44119f945ee03b807119ee11047a9450ba5a2142c03a8071003a00ac67b8edf25ba0a4c79b8eb71ec20dfc8bd826a8a17142c96ec8af097e229a285c07700ea01cc28586d91fea0e049688ed30d823ca46fe869b25b9142e285807500e64afe1bf836e8a1701dc038801d0056142c95f846b0c3a186c13592e525d2095c06580db066a01dc0398e9b1bb24b7627892d2a57f142c06d80cb00ee01c400e802b257e09ac96e843f089632cc148833519994b7695f892b12c223dc4b285870676095c1a9877d0f364b5e19283c2a57f01dc038917b100e23dc13a89690d364af28bdc617257e130c96e4dd589e237526e4c3df22f5142e35180db019601dc03a807300e200740158dc908d61874135833525de142c6448cb909e24b5a285d2ef092a4bb403a807301ea4bc46ea84f10a161f6c81952f180ea01cc14b80431bbe01fc27886f90fb6) (ReplayFast.packedGroup 6 0x49861c09260906301ac418482f820a20ba40ac0e910293ec636b8fb0a3a719348e9453b83ea14ea727c5f31c9d4a3e028928e9f2b0c3c7ca530b8bca3872808c1950a861a0c1ca4e91896225be18880e48f9312b48c743778c7e0ddc9908095011e18fc985848f07f212fc3e4864f0d960244049896f0b3613a427081f12022133c7488d2f0c5634a2991c12709cd4c86365932112de164a990c7c9097e4c2a98dc25b059925be27f930b0c7e144428984bd12de256c346919a8f934c2c31f8095011e024c327864d11c226c412d82cd0ed61d9c3b78fe50fc21f2424783f92636139c0938358a637024404a84c9099e14d44d05319843e1662987c235050d4c2e326930aa61b3e34165530b93024c2c32788d4a61718fc049808f04b63e34166530186860dc297dc2570b7d4bde36592c989c219ec36052b58d261b52959c51112d54ab61298649132d4a9e185828ca53300d4010826a8e171c2c001801322f14a4e1b0828aa50b08d4145526988fe44aa90bc6410b7947362d4864d0bad45ee0628422a2ef407403f505f80aa417a8a9d13702fd43de15e90f69c3b461c9594d3b845e4a4a137c26f1a763872647c441191d44ce34f85a70c1544c60828334900f44c44038cf8a26311049864ed9807e3b6288fd2690cd514ee091853aa21b08ac1818278a21303f48bb50f585a21744865c23704d142360fa8886a09f03bc24c874ca0631a141f5902f8b6600ea6a4c6891a913f4e1f0848108e13e162fb92a69e8f1ad43684ed981d23f4a748c1bf1ef512e67488295097115c6254853d0ae139be737825104ae27b2737c9c904b6276a1fac09d00e60db41b590030d0a0fd401d4e5785620ba23f7c59f240219543f74e4f8cf219fc8018e4386160a2270dc401239a131a648c6470b7925e6345859f250a1a9a1e2c5e5255908ce4bc8233078a11040398071087e32426f1c6ff1b7f1e942394d25835a34926c2c1c1016535267c286d4933f011c4cf4d3984564ad2119c23312f3145425e84c312f134c629e819e991b42343b29216990b06b42b6c0eb226108ce1e28441046509be0d681a51a6108ce1e2843f04de049c039807102ee15b41e2826f092a323469c8c85046604340388067027e1ba4391808f000640646c28c74990b01c406d80fb190908ce137812701ba03640f4823322f534e6038807506ba32fa646c07500e232fc06d82f7190b3e94668456d80e232140398c8d078a15b427a807100e6323403a8cbb06de0d7447e456d8ada3214038932100ea01cc670858d098634e40388073191a01d41ae8cba990b11041e2485187c611ca383c07302f50fee0f484f502810f1638383c504de01cc03b8df9021a0fec64280f51a92163479481e9092e01cc03b8df900ea3b34033836f06060d7442886e89a931c1c03b80731bf201d476684c306ba34e61b78900990b09bc039870700e2049c0bd470787f60f1403b87071a724c9c69c8c8504de0f14020931b021a352476c904f0dea40646c2c0cb003a432c0594d4980ee4c34020843700ee3b6414a904f0dea1d2497b930f1a92112c6b84d49845600b400e82c5264534e60b883fa9a4b0b140524c8587f60f1403b81711909331e19183c2991f111c7a34c858896111c7a1470787924b0a372c1e725f9072e0e586d087f70f141378077191e39946638e5d07f64c641708c8487f701dc0398dcf021a01d472780411a7203a41fd86e50e06029415d84b71c861c6485246e587f601dc0398dcf021a010481843fb80ee34e407480731b9e043403a8e4f0082036c06c80cb0052068c696819d070a079c181835d22da1d54394829307b2390c1de83bf065e0aec1688e5700ea01dc727822f05fa03a4047843700ce00b400e908d0ec61d9437b86e50e0e429440a8e4307f639ec87a8e6e998f09bc03b8073191e373c08680751c9e0f148278dbf0de5323e6478cc703ba0f1413780f1008201dc03a8073098608043a186f70e3634948278cef1bc5349603b80731bda33be086812a998f15b421b826f078a323c2258cc7021a4b246774cc780ee01cc7028cc71c1133be078804103b642ca663c6bb1b09323e13781ad034601dc0658073003a323c0598d24991f068c13781ad00ee032c03a801d191e02cc6a44c8f83b609bc0d183c5089606b40788077086e323c6b08d731ae21aec6c28d5706060a543aa4c8f8196007405948598a2a166a2b6c26f024e01cc038817489730a4c74d44b7803a44221e2c07700e209bc66d83c50ada329c25b857700e201dc0398c8f03b604340a090350e86032c00e80f90402068c0d680b318e512de038807700e6323c1378cdb078a15b465381db021a050481a874301f2130c10081a3035a31cc07c807100ee01cc64781db021a05047e68075197a032c033801d01620aec25b8cc705a6130c25c8ccd10b20bdc06344b781f201c403b8073191e076c0868141206a1d0c391904900ea32f406c802901260bf411787b5211a12dc1c28201033a069464d4c7f835a03ac053456d80ee01c42b6817119e115b6038807700e613fc09380d9005231fc70d8c730ada326c0cf81c102ed15b60388077024e31fc70d8c7301960074059807100ee01cc647810d03c2050439190190e5e386c63984ff024e03740d1812b030e013c0268ce719664a7c677852d19e605dc065902f01ba)))) (q (q (ReplayFast.packedGroup 6 0x13fc8de54bf89fe138c0938fbea97b19fc2689426a05f16c481754bb832a0e429e1c55f278552de32494b6a787208c3f193c30a61263e4c785bea4b7496c41054b9864616141e154b784b61b9c2e1c7ff1fca0d641a981270ce6170c27354b587f213a28cbc503232d52ce1fc9436a9631da43cd54afa0fe131a4c7c7f1131d323617a8c8c8fdb031c3f68564a95b0eb45b954ab9556152c55e53e984ae4fa29dfc25b277d3e26930867b294119be3378f88a9530c9433554a78ff252963cd8cc68b870fe42e154a38d06528609a949f8a36138aa4ec3f9283150d62ac9434a6af096c9ab82cca9370944565530d86464c32a4cc2750bd545760ca915ca92f4e641288aa0a92b095ca49c33b25c152463ea8832a91f0fc421a548d86264a72a45c5d500c60992a44c6ef0f3d465e3469196a90f0c94577548586460c845475483864219aaa40d0190f6551fe1918812a8fb1f84298547b8ab64b2aa3cc32514b151de02e81d2a8eb0dfc3615453a8a6151aa39c691182951c6191866aa8df0c9477d51ab82e246aaa36c80f134d51aea338af7064a296aa33c32328cd51a611a8610a8cf0c8454854658ff2211436a546386260a1aa30c33b1f7d17662d385d8a8bf073c0e980ff016946a62d391a8a8bb1b243c283530ce2466aa2dcaa504a22c2aa2cc321058d009e04c802728a1515e74285811ec15156a26838e9fdf3fbc90d81d2a8a712a42b9519d89c21b2c8ce545187220e4c04d944ca89f026404d8392a89b0d241a5803aa89708540ea80fd02ed51262d68246a88f0c0c8ac5445a0321c32a21c54f0a922d82a20c68d0d1e2daaa1fc3f7007550f628d83810d8940ee035903aa877185c36154398db24002a1bc1350a3213a29dbc135276d507e2648675283d50d62ad8be4a8670ce41a954318c2e3152a17c51b09d150b61288352a56b157c95a542b8abe4bd2a14d1fb20d1509e308860d284b12bc2165423824e4932a10c55b0a063522a0fd37309cd50765b9854b16c5506e7de8264a6af4d5c3b554198a36501aa0bc5231f695056283906ea82709449cc54118d1e466aa07c79b0785503636c91a6a817096ca04c689281149ee093927aa81341a47c988230ce631e29a9c12709fe4d4c3555407826a13a2a02c8390e76161c0db53378aa24cda620c5591881500e2a785491869500612d825714b54ffe9ff854b0a9230ea9ffcc570a9e30da9fec13509cd4fee5bc83ad17e94fe634f85b30d094fde12d825714c14fd62658c50a7e7157c2ac8c4aa7cb19fc33d93e4a7e3071427353ef84ae297a9f6d3ed17ba152c5f753ed8a92153c5ed52738cea49ca9f5cc390a96314a9f4c25b14b14f9e50c854914354f961428614a7c703840cf53e18d020e3a9efc4cf09c23fdc1f393dd80c210529edc12724854f667dd860ea7af141462353d584a22b12523d3d5146e153c52353d58aa6154461d53d1a7a2490a9e9c51909c54f2e9e5854f0aa228ca9e8c1271fed4f3e2a78551142d4f362a989d8a79730e42a98a44a7931a7c81853c7899e4f16031805f09cd4f0e0c08390a7830d0c34e8684a77f3f949cc53bd86f64c029ddc343072d4ee632487f894a3096c12b8a50a76f085c0ea53b38f0a4eca9dac55f188d4ece3388352a763156c36a53af8d3a0df41b853ad883614143528829100217a29d5c59f0d163e4a9d4c33b0d3219da9d3d24506b14e0612d86a9a7021aa29d2c6490efd4e8e0fc83c2a7431a2c353539f80b602e29cec2250b2d4e6e12d939986760d4a808c39d202131f663e86c8a72f06042a153958146123a8efd1df0d914c4e1cc9312a72719ec2a15391846623da9c7c05b01654e2619d9388a71b49141ab538b87360e3a9c4c24906a54e1e12b8996a70b191c4bc5383868646b264acc9520d13f067e085bea7030cec64a537f8d3618529bed3530d494dee04e8f7709c2138c1f38131007531062ad8c40a6f30e7c4855377846625b2981c2331255177698185dca6631a3499853758c8241ba9b9c12706a94dc636b86d0a6df0c541e1509ba1361a929b6c67506a54dae10580e4a6d3418c7fdcffb20d14d9e9659365a686211a9b1c37326c307cc08d819ea6231fe437388231fca4c44353535f8c2e169c9ac535d8b3e19049184c778c2e31da652c6bb19494b2e34892caa6b7480433582910bd54d6634d860aa6af3f941ac53558ef60d4a231c52308c54d4e3098822a6a300941355153a2a605f29a7d20117814d3619682f09fd7467c7f59060978f0eac5e3534b8c2a183430d842ca693186c30653478f0a490a9a2c2630bb54d0e4129068a68307b40724f8180d63e0299fc6551a914cf61bd836ea6771904364533986120cd27f3cfe706b14cde0fd81b6a66b07b4113506fa0de1aaa998c503233543a607a90e8a2d7018c8b5517181d645c2893c0f5224d1d860f187609a4b03dc692499f81d6267a641c691190540ce07a9032a4f7190493d4e8180da3a02997c0f10401458625791608dd703d437552fb8c824bea72bc64f1cad36c60878db099030124640494f8432253a909c4a3242544860779120a303011c8c051e9899647a2299c5490a654546077915085430bfc150532b8936210a41ec301107920ee01f883aa52708fc94950f580c643d27e9c4931fa515c60fa8570a64f07d46984c7f808e31fa990c30d1f49) (ReplayFast.packedGroup 6 0x3c346fb8cd703ce13d4250870aaae30c9403b80730a16195478693291bed55be4d98943064a032c06d833500ea19547644f1980ee01d478c8f0b0bca3b1aab6c3ad128555ae2069258aad31824a8447ef8d221fba692c0471a4940ce24a9032a87b1b64a1e53198db64c6272bc39b1cad32060768c80929f1b5c4a7518181d64602aa4c6512a913dfe34e8f7e8dd301ac37455678db641e2983c06b260d45e6223804500fd209e81984411f9a209c00b800522f1559602a8ff2865b0cb419580e4aac7152c373556187f2491aaafc30d241d4e7628a939caabb07ec2a88588a69b02b49a6555b8c6e3e5430a5559aa6e0cca013c39d004d555e07e80b4aaab16ac20585d4aaa754c42a355518d0219e41b9554f8e5e1bd22b6c04703ba15b2303c6070d09553634f8610aa3b5134a8e554b899e134c804551d9eee547401d55498b5a09842eb554783da4022aa2c08b02ed550e09a9270aa83102c26884e6aa7f54fc5dc854b175154fe2a4854f174d54f604c809b072954ee36681d4aa630274a9855398ae20e42568c3ad07562b42a72c19329c954de184830d0c6d54d618482b8aa2316a42eb95112a67018c2ea512180964482a45c6810472522a8c8c035232154c61f3803aaa5f04340a043f387e611faa96c51509d10b8e2d482e2aa574fcc622855b18ad54a666f8efb052a3b42a93c37102c20de2a92c1c1038a05faa91cf372a431b4c79d551f831e150aa8ed4fd02620e74a8dc191024a056c0e755198d3e543c342551787562cd2a86cbc30ab62edaa7ac04100fd4b0632582cea14f54348538a64996353d465892c11d1d54561288298aa270944830437586ea047c34252ddaa1e0dc27acd2dd1eb154462d4863b213a175aa87c3452a1d325603a8c94aa0b07dc0be54f5aa0a53d2171c2e30c6d543e1a3803aaa1b0eb41da8a76aa1708cc451550986260a22a83c56b2a0615caa82c297052232eaa81c18f0416073aa80cce31dfe53fe14a8ed49ff3132c2af8ff8a9fb3ddc01d813109c553ee0ea81d304164022a7cc68306e12ce61d583ad167153de77d83c11cd153d675f92c1199153ce1a683ea8e1703d4037870aa9e3418453b54ed822e04643424b718d122dc2a73c6170d361842a71c4e302e207529b5c21526d5537e1bf8370a57b0cf419d8b3c9257247c2ad8916901748e483442e38c9e16a417185d704c21754031863b07ce202c255809d07464deca7386d10dba24ac2d4869b0cc24af4342803b022e4ac409081d30a8607c48c9492b9016193c2d4863b05c617542eb806304c24dec1f394e70956027433180db01be00ec0c9892aa6f70f9c82cc4ab08fd0b8e32790591016193c1d185d105c631dc36e86d085c716a4327863b0956198c1318261101616a4327863b0956027406d80df061a0b8c23e803b0326135c495c5730a850b8e32785a90c7611fc1f9864f07460bb42e882e329be1b42171c6dd05c5202e2d4864f0c7612ac04e83a30da241641308263101624ac2ea83e708fe4dec34f8661257a53b29bdc5d507ce12ac23f94e7013a198c06d803b0326150c2c5937a9257193c2d4863b095641649f8880b04c6098412486530ba2538c331925912553256039836e9257193c1d19371013a24ac9bb8c9508fa53b264ac47f07e646b419c94f1192a0d4c3c086ef0cd6190c1d58baea9e33254192835315862ac43c286430a961b2264acbe3097a2f5a495c09d192a11f4a768233125653be1d58910a9db0e8c107803b29da064c05681d0a517083c07280ad251553b6a7680e4992b11fc1f991ad06723252a76c18f0ad200eca72c4d70a85538e32785a90c7612ac1d186d120b21744131826126e2036c330862329c65392a75c613101d539623f83f3248d538e04e847d0076064c26b85430b1e53aa82cc3a305de0ba4056872490174fc432783a30da24dc42d4863b0956068c13082630706538c2ea83e708fe539ca72880b0cc20a1c82c54eb8262073a82cc2bb1daa3bc477f822f06060b6c8988d6920b2338aa73c4ab013a19ec26b803b01b64af4331480b8746193c18a82ed015a16a431d84ab05764fc49b886d104c2098ca7185d507ce11fc1c1809d29ca177c330828729ce3b547788ce3052a202aa73c0710116083c072856922e5538e255809d29c611f4a7384d70076036c11986630c3253a647b83b51221539e23e84ab013a16a4a7286610bea1a141a692b10052083aa72c4ab013a198c06d803b0326150c2c786a125621a12a71c4ab0b5211fc01b83f3069a1a142fa86a0a9c3190c83853f187460ac4a6d93f0a9bb130c25f8c04a7e353749f885a90c9e0ac431b863b095611fc1f983e70baa0e8c36886dd29bf1ad427054dd8c9e16a4158863b0c6e12ac23f83e707e653729b2c32510254bd69b292f4a9bb145427054d78ebe1cfa9f8c2b129ba0ac42d4864f0c7618dc25594d529ae1a0c1d1809d08fe00b41f38393031a039419593f105d953761d194db832a0e4aa6cc64f2505535e1d1838ea9ab0e8c056832d05d9534e256846aa9a31a344ac54cfa5da0d4aa03c3f9280d53360ca8546a9970b1476c54c98cf61382a63cefb0cce3cea7f6c39d1fd9531610c859aa6db1e149b6547da8fa20ca5b8c6930d2a2dc2a61c69b0dae14747ff50678d26157c26590670da911a61fc8468a97f0ceca5f9410a983)) (q (ReplayFast.packedGroup 6 0x9cc09393771e6e10340b2898713823a0c32393051f7e4cf419d890c8fef1a4c26785430302049c06c807700ea01cc01485031ea63b7c70684f324b6212c0d187f7033a0e1492683410606079c8b690f10779212e03a84cf0a8603640398029237a0674432834306f107f628584cf04e6049c016899b03fa21dc43094c118d507f626785430302049c03a80730aa2212c49b83ad03fa23f4439c33906f1212e99e88fd297e190c4b947838f0609ca3fbd195266d1e0e2ad84bf12e507f61d5835510c21e0c39d9336805b19ec3fb94a1005a3ecc13987f70a1607f427f807300e205f4359823329ce55b23fbc1fd005a09cc3fb8503126e09cc0fe87f70a0624ac1d689950d3e23f23fbc1fd005a19ec13987f729824c123fbc02d03fa1fdc7d9882b933609cc06e80d900ee01cc99485731ba213c473c47f783fa19eca6044fb8a324dda0fec02d03fa20ac28593770a32037406c85730a1609cc27d867b00ee01d40398f531dbe38349ad884b0fee5574434d1bd111120ae01681fd09f609ccabd899b0d3a0eb44d944fb84e62544415850a83fb00b427d81fd04e620ae2ad893689f707f4969827303fa13ec0fd82730aaa156c43444fb83fa20ac27d48698cf60eac430c877239e245a415c57904e513ee34386a5105a1e8c1e18669233507f6139802d0d0e037406c86a510423e0c439895f0d3e15cc0fe92cb129907f634386a503fa20ac3fb955d0d3e0d6c4108f830cf2036c065801d005635241d883ab075e194c27d88ad11b621a442e8943135e218246dc67b239e2492456c0db0196007401588ad1236236c4a189af863e094419782651d4113ee35288210faa208c3f184cb232e3dcc27d8091092640ea4afc2730d0e1a9441587f712be5574119802d0cf635e44d788f69af30eb44af41fd905a1e8c0fe80fb0785133608684cd09f526be03980710a3246f47d9886502ee0ceca11495f805a1a1c33d807300e223cc981833b0a3246f47d98ffd249921ce016887311cb24dc1d688fc90e71a7c99f899490e3065413bc39d072106de2378634805b21cc43881b711ca037406c85730cf6032c03b807500e601c4033802d005200744d7895f086e146476f8e0d19ee3d4c8de847f0166067c7af8d791c7602541f1849b007e03a40f0807f0de61ec439087bf084209dc816495f81ba03642b982730d461a1c03a807104661a946a4895f1046208418384cb232e1f8c3ea933d03c63dcc27d84f90d4223dc2ef835d0dd633024d7c9af29d314649c9c23312b126be03b80751dbe3d4cab989950d3e4f4c47e487391ca09cc28184ff12e621c44c685491256265434f88fd06761ef409386431f7d21c613988e50cf621c427f85030a0e25ac7fb8959081a04d499e8973132621cc4d788fc90e34e4c06e80d90ae606dc4728273267a03640398071005208cc6a48871033a085c09a81770a3253a2438c67b239e55dc9e9851910e215443329410a7a701d40398edf06ba3832492d2cb12494e4e06e80d90ae64e4a439c5510a9e21ca9cbc183211d33fe03b807119e6179467f5129826a4f4a495c23312b201dc03884ff12e61194119895907f210349c28992836f155413988e525a608ccab681b712560cf4343867b225255e4926512981b200a427f8ff72252150a0dbc273046655b4abd92d30aaa2394343867b239e21dc2a8933d13660cecabc9243249a1e0c2bf873b272e06da99ec07500e64cf2abdc55b04e555e609385191fed55de25f88f8aaeb194c6a455738bca352292dc35d24b6215aab8c07306ba37f2ab7c0f103fe415e82b807ea6b71a1c36a835d0bca243434f89c4a5a709cc2ad855913194b46119956c91cb09cc119935b0a161a7434d92d10db255b428b855b0cf6265445592d30ab226342a1896b136e1034327899311ca1fbaab6c55b12b1539e03b807108d54d6e13984bf130d4ca62ad899aa25304d40ce49b781b200a48d386d1074206724d9c55b11f926be32394be91b70374016891b11b60ac48fc49618a3255ca48fc77d067a507c33b49019976179466d48df88b6139a457c6551c1509ce13988ae8e1701dc03a80730d3e5534340837884e71c2c119896104e644a430c89af04ae19044d99409136d09ce4d989b70e1609cc329867d0d3e24041da8f19123e237c96cc39b234544a6385807700ea44a24d9c23312c21c2c03b8073003a00ac28589b30c3626bc13582571bba4ca475a49b38b4e01dc03a94e68e1709cc06e80db0cc509ce139870b136e142c11989612ada26cc32a807700e64b644d7861d1c264ca47ae52d984662584ab689b326b64b6412b87eea6b701d4039837d06dd21262cf8641108a211c42487fd100a1bbc9ad556d80ee01d430d860e8e1709cc38589b30d161a9c411877d0466258432a8f1911be55b48319061024e092412b89af081a1136328844d0bb555b646f891f073246be4a182b127c13c66190864528511c2e119896101ba036c06c80cb00ee01d400e802b0c1e18644d786410b5e18542b9869f12021c2ca1486d3076a247c4a1833304d2237c1298ea09287193c8d7470b92020c8446f864f0c6e0ac41da891e84e709cc03a80772ada16bc480869f0c2909ce4a183250196036c19a89b31e3255bc1399571136e188c34584370d4e20847c1870aaae710344b5470b80ee01cc03892cb0caa) (q (ReplayFast.packedGroup 6 0x154c50655878b5200dc158834b128644ac7ed84ab033611faac2c09b013a44aa9a2c65108264d12ac1c2b10736395cac0c2ef2aff0404059557d8aa21fe2900c6410cd53e467c89200aaf7056c1b9557981ea372263cc7fd18f219cc2e055778a7a3edaab9c64728115006086814284fb08ac149827ca0a71a3c82953d5a8024f54594557184ae277a8ffc64123fd55b63398352aabf1ec43eb555d832a4c4aaabc6412811436686c87f2aa9f0ac44da427b85ee09eaa83c7b10f4d53e60f3952ea9e703d48bc54ed81fa11aaa74c69f06f1539e32794bf8b5e18daa4cc25710151a6634c9498a8473b541ae8dfea81741b4a8a5405a9da00ea9e9c547211a15029e4c2ad1fb544460119110a6fb095ca04535b8ca2175a99fc4b12abd4cf625884a922f94cdea8793c899874cdc6618cb6a66f4cdc14a82931d454cde74a82971d8d4ca62c08204a61701a407982f5018d4c1601c80310056008c1ce94548eeb421414b8774a15704340ed90aaa5530f8423992a908054abe02895569a57018427047498d1e1a9a2d0d305255e34aa1fec2c501da0064004874f0e021d240528c8104be154c32085a107fa48c2982c1ad1a554b8633d94f897272e4c1da8b50a5a7128c98552d181d202026cac1dd01f21c526c6cead1dfe0a4476a466f8ab23e0c3f0866f0da934de69b8d129b17345c6c681a71b2934de6c981a71b1534ae69b81a51a554abe0d48e18a527095c1288adea10b010c842526d808601fa3bbc7450eed496e146828906ce400a926c0330829492e0888140a3173ef48c551958222061a159c661056618da8c1d0db01c944f61d081d0a23b486415c510d895214f494f50f189524a7a85cc23d0bf20a22848c525033d1dd63ba8328a0470be48115085852e01f283dc4f10a1141961f1849b0841408601f807e9ffb19143208b068b2f1b6c28a817f0b2e05dc271837b1f6707dc9484f5f80423d7a7b9c1f5033934a604980911a513d7e01b84149db700e401b94f29d07076c842813e8f5f4e3497947098f5e1c2273cc05504d60994728c6510ba9383632793709c0f1b5c2cd4de581f244726edc5a720c9374611e830f050d370e082907a9b7b129c1f684349b470c3485f8fa09af310fc89e44f38c9a13ca67fc31305193306254847e99271914a0549c18caa265c3fe880f24d926ce5df83b516f526be7bb84e0935308441e8499388fa15024c6c78520c125ce1bd821707a125b62a687f892bf154c8eb477381f6125c3b949598aa641ba495c0632a61249636681352a0d246e2968e26922f179479548db83da0672456c069217121de801828a90d317fc8ab48618082043c0d280f1030e553c03f485ba52610d4a47803906ce0a2a425c1e909de54ba415c4a1255d1fd624a84f1255d1fce24d83e3083d1e0e08781d9030d091615c82450c6919de2bf81df265d178608d9326828f07a40a3450b98fe460c41844f38b5218da0fec0f3010106de12b92e0803700b400d81b703fa09cc27984ff0466156c6a486530a1513ee206865124b113ce279802d003606dc0fe84fb09fe037406c857304e605ac0b8855b2aea08cc03a807300e2156c6a486771bca394466085e11b4519de03b80730bca33fc73c8e071b7a17860788831008245da279c02d003606dc0fe84ff04e6215c41082330d1a037406c857300ee01cc19d855b1a92194c28584f306ba179470344f380ee01d40398edb1bca178427986768a1701dc03a85190a1625a227dc27301ba03642b984fb09fe09cc06e80d90ae601dc03a80730ab635247948ed30ca655cc1b789090a1716bc30a44fb80ea156c41542318b5e250a0fed4e9003506de00d84fb003609cc285852325a1006e0db80dd01b215cc139807700ea01cc00d86890f061aac41081fd0ab63d4c76f8e0d1b0e4f4c18184f32ae604340f3813f046240820fec01b0f0606dc06e80d90ae607f4119807700ea01cc7a98edf1c1a370c6a495730946108c08681e70f6e3f340a04783803609cc11981b700ee01c428189591fee26342a48465081a25cc4c985898c8e475a00dc27301ba03642b9801b0b12156c285937700ee01cc038801d0056119420689c1118609ac12b8eb309e2376a2c4c1b70b11006e0db80dd01b215cc00d85898f06266a00dc27300ee01d4039807100ce156c349850b19263d4c76f8e0d1b0e216c02084f3021a05dc0fc8ff7135215242c487f50fe61f8c1188f73211e0f8c00d90908f07142c0fecff725a506de01681fd25a6142c0db8783133520aeab88ed28f071e0c47e87f78d12049c828478380ea01cc64a83790686245c1d5837b126d06de0fe92d30a16037406c85730f0626a406e80d90ae61fdc26582730a921a4c2858127026a20ac486833b24863efc3bd863f1f061f8433b86d51ee6167432981b68fef01dc03987f71bf920ae28580dd01b215cc139816506f64c144158e828fef3cdc2788f288f07324c3498273024e036403b807500e600a42818f531dbe3834279925b0f06068c0cf8e3b205a1ca480b937d052644323c1c69304e6140c03a8edf00e6383403b8f5309e6496c09380d9005204d40cf8e3b03c2044481687230e5e492c0c241fd81ba03642b9878303fa142c267854312d600b413987f710d2142c0c08273024e068c2a8884b0a0225b420689871382191ca02484b8a16) (ReplayFast.packedGroup 6 0x343c14b8d0d0792109642d8d0480f7344c27a8d1d0bbe075c1ad81450e561eecb2f842500f6004c00b83070dd159967e78144acc7037cb138288acc3341c14b91399a3644e4686565f89ea108ab2dc35b1ba2342c180809301be0a1c11a8d0700460a340eb80cd1a1e596c04595f502e610dc6898d170946597627880f92b65596e6338f6b1a36128c2ff8d1290b7346c63380f103ae037c034885b06b64c3c1438dd1051a341c120823f1a16177c2ff85fd0bf21a146898d1d0946583c6e486f71a2249b422184d91a2d216e68d8c6701e20384b2b8d07052e343468791391a3a3e0468985ff10b544e606680df0bf2452419a9221073e44e27c0c1d7060e128c7c084f51a3207d468191bf2cb302443744f81a60e3e0404980131a1610942ef9220acaf346c63380f101be08d495292151a26177c2fc8d1d094637248dd8d10acab37440498d0aaca70b44199565186b60a1ab27c0f5115959362ff8d1aac9714e48fc564989e204fc68b81db02e23412871c1050616438c6875647846a46dab22c30b243a0a34b058d06ac87041c870564186d658fe7bb8684ac7b124c1f08472ac770f04103563986163434b1bc3132bd958d60f3806b06ba445c82290550ea200541405117801e004488b563387821efc39f871307b20d6c1b2917f220234041c28d030dd25704085961aa037406c040562dac62039c0828c67020e3414b168d09019e58d46899633051158d60838d05020a319c0ed806901ce110493686f72c1d58ce01c80d1086958c624984952c5f34546de8d12ac5b076c14992fcac5713d4afc562983d2077c6808d0502ae580c63356278bf2346ab12c4590bfe46842175623803e02740648d151a36022c22c84771a2558862ef8662ac3f01c408280e4ac3b341496e835b00d201e4073817f06ca0dec684830303ba1efc8ac80931a0e342c1688330ab9f3464ae784ed2c22345ab0dc1a30339573e68c95cf0f624b74073841f00260024687807f06ca1bdc7408d08ac33077417c87beac1f024c17f9044a5bb4b74b08960f2c2f05646875615892a124c24c8d131a2a584e68e95d51b7958460b08d0ea5bb05740398495092612646898d151a3a02741f68dbd1f761a7c304808725b9583e248817f06d20d8c68d84950932344c68e85f7291d583613c901b0105582e14996079a1e0d9468451b187d646c280fc075210a01f4683803d046a011401d83eb1a2111deb0280f903f20f8c0378493012a407c68690b92c0e1f0c82281d703b607646808d03092611dc29293612ba6068280fc1dd22de47f408295dd01f201bc24980950b0e35e43e587d10f7e1d14179901f040d58263318d1cac0f581c0ed95c91a01581e85c806f012a124c07c87bf0f960f8c81f84210bbe576c07c84931a2e35e48fe866708be568468e95e5819e034433150b985e60bd417b82fb1a16342485c8d1cabc70bdc24a806f01f612c42558d191a2a0254af18d0503be411481f95e52c0b10fcaee55e58fe613d42768d0102be345aaf1c095092a01bcaf395e5207e41140f495e2ac07579c68680fb052e010c04086f30f6257fc68e84b10956346468a87f309ea13b4680960182b6345aaffc6671a1957f60818c672bce0a5c02195eaabf708f411a839b227157e60a68d00abef126468e55f5abee008cafa808aabef0344af995f588b2346aaf9c039085957c684095ef8792343aaf6c6671a3957963f995e309e25792af5c0f5010157a60b68d0eabcf110421f8c672bcb05bc68b55e382ae3402af0c3651a1d577e22995a0abbb345caedc1731a1d576607d8305052a575e22092d2a2b7000c008915aabab17dc68d47558eaa3402ae9c39d03a9572eae58d0eaba3488468555cf9a1e57360ae816118ce110c68b55cb82b234140ec90371a0557260ae8d0e8bdf17d42f755c788a23e12ae2c3a3015a0752443c4e3237a221a674c439088233a272ac5870afa391a6c4c5811ca916862d08d8897272e4c5a783b517212e4e1d683ab167d2d065c983ad15cb0eac5a04ad195a22b4c1da8ae4ab872d341da8b8eab8303c40ff4d1f9a3e0b0415e8d229a3f347c15f8dd8ab7f02cc17355bd8916120468a5569895e55a43048039086956ee0ed84f1028956e608686e8a44f03a491355b7895e10d2adad221243a0bbaad9c7b5260e56c600b841eab5f084c2ca548ba916099aad6c3ab2b570eb459e55a982420672a8bc3ad2a2d569e5288a92a8e7192c16650b18d2651ca0c2c1110e061bfc38290350e5a1d1481690b103095696220843919d9568e08295a180ae022a6d0cda1030d362e04e809b01320e5c341854684df09bc6c548b9ab0a22e289ec097013244f24d1c51123b925f64d1897d0a9225da4d1c54b0a9e268aacfc51109c55246a4884f8ab3b025c04d86cb0d9a0bbaa9ec3992a7948de2a59236ab37193c89f5599806610d2acbc67d0d02182aacac335249134de32892829a5b026c04c83431fb531be6968d3698db31bcaca8c6d057a31c2acac2bf058232ba6c7c0d701aa027404d8d8eab27069c1004cc5a07e10823cbc09b01321e5a656c399072531be6378cad058a3312ac8c33505cd563e01c803706993dce2a38f730a815636363937c941b28345dc8551141528362a6854914194f9e9f385510a9a2fbaac5c39b03360ab4a2a419b8076066ca2855898a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x177c8b68d0906164a9c19a8333073e56d4328861f06fa343a8b6c5df0bca34742588fa094fb4c1c20f42e5a246346c0ebc025105e3434af48d0501ee0fb468a809507ca3444ade84932bb6345c2c38445098e2554b0c87ca817f01ec17982fb2c3e343203dc0bf18ce01ec21b80cd1a1e05cc68b95a1088a344205fc07b05ca344c070844b088e29f468b407b82960b94689807b1a1202fc24c84970926347468c8d1503ee07d41f68d011a060d740eb8c67205a3f3468d86f92b8e446e8bc8d1083af02fc2498d1505ca344c0eb8d170ef3115c7dd41d780f6342405f84971a3207dc680835d03e234140fa91bf0296161c8bb8e82817f052c3bc911b18ce02fc9098d0500f6342403681d70606031c3a2916d1a0207dc68c8581040e45de06680df077e0f0419a8d0ca2db01ec684806d029602fc0eb8303208a1d441ae8281002a1ba205fc14b05ca344c03d8d0901c2025404880bf1a2a340c1f681f303ea340468c963509de10b422b8d16a237052c03d8d0922360244001800f1a0607cc680917722d9446e68d807b1a120c0c07082e51a26446c68e85f722ae34440a5807b1a1201b40eb95f5a08a4dbe37b9178a237052c1728d1300f6342403681d701c20c1482286f722f234441f2911aa427052c03d8d0903ae07bc0f6936f1a01052e07a80f902951de62ef82e51a261de463395e91a0a484c22984571a22345c2c382e51a2636f468a95bd07c2131cad7cd9b0f99484e1728d1301c210ca3bcc77900f644e61818d088ef3177c1728d1301c21de468890b5a2ae346a3bcc07b1a1201b40eb804522f21de437982750e421efc048800f1a0604fc0f98d0085cb01ec684806d03ae038406f8495216a34040f981f703de340c68c8d050606024407c9045207e44e4633844124260b942768d172b5e3474b10842107be346c22d8d10ab5f44e4633844100f6342403690b51a0207bc68280f9092a07cc681809103ae0c0c82286f7207e179470ec07f00121082172c07b1a1242d4680830303ae07cc681809103de341407c806d2272319c2208495208a40fcad782e50bca57d468e42e59c3a108414983df1a0e343c68d82e51a2157d607080df2c41484e03d8d09216a340418181d703e6340c04881ef1a0a03e4036913918ce110424a9045207e038406f9212a27342d4680913902be56ba89dc439227556be85a8d0103de34140fb8d190b02345c2ca843f09da304289cc495216a34040f98d030122075c03d8d0900da07bc68280f90606411481f81f71a32038406f84372272345c27692138846484c87bc5df2c1142d624a807b1a12075c87b8d0501f242d427a8d1903ea4dbe68191bf06060d74b2c513988c2346a85ad0f71a0a125407c882718ce42d4aee50f7892a01ec68495e903da07c46338d031a3203d427a883ea16b125403d8d0909e242d468295e903da319c68180f5107d42d6278843f0b0e42d439587df0a1142d603d8d0906ba56ea7c0d5c918cd12962508d13094a127468e8d1507da3e1253ed18f1a21216e3188d0a8ef301ec684806d03ae404c0488d0303e61d52212c5af0c621832161c6311a2906f607b80f302973414af48c6680f706f403d8c672bc2109203dc14b037a07bc68280f103e6340c03d80cd01be01f437986fb0ebe1de416182871ba208a411a8d0b1a0e43dc15090b51a190b0eaf081bc829706f406f80d901a6010c0228d071a2208d414482870d3e0dac0a591b0837b0b0c0de43978bfe0a220decd0114fa06f2161d5db10b506f668281f11a3206f4b3182118da634720decd0503da340c03d80e101be0364069823f046a08f46838d0b072e0e1c109936b04222a044e68a770aa206f439e873b0d921e841618a4f26de0b9a53ecc6700f603c453e8d1d2cc608d411e8d071a16010c03e86fb0ef243dc89c4a7d98ce126453e80432cae341a53ec07b2cb603c40eb8a7d00fa003c90f4a7d80d201ec0eb80f1060e404a42dc4252bd205e41b0836710b60fc4b05485babd205e468b8d011a0a01ec68984f110b634642bf95af1569216e689842506c201ec53e823d2cc6216c68e4a7d83ea340c53e8d0a884b01ec06f82871ba208fcafa8d0b1a2610946808d0f02e6345c2788f8103ea340c53ec397070e29f27c0c07b1ba2037c143823f2bea344c2128d011a1e05cc68b84f12bd2341468c857f0b2a2ad2212cd0b03e607dc0af8d03072e346468b838709da29f203dc4251a02572403d44259f02109403d56258e561eec2114f8181be0a1c01c807b1f02582eb128d1a9f03037c14696271a26037c1438023019a01ec0458dd11a16024c0eb8d1d09460c0468d84372bd23414230965d1a2d10962128d1b0bf217fc68e8d1310b70d6caf48d0501f23e02212c0cd01be0a24146802300720d6c0458d1b2bd234142308fa72c4a345c6888d132b763f3c3fa407b83ae037c633807b242a48841468d072cc2342c1ad960b1a3a024c1808d0110b63414b1880f503da46fc374407b9a36319c03481d7019a037c2ef85f90bfe17f468e8d13094601ec68081f303de340c6828307012203c46e4870d1a22412421282871ba208a468582a105760c841998d0c884b036406982852c160dac0a591b11a0d01ee68d85f91a3a17fc68984a318ce599c03d8d1903e21092b33cc67019a037c14382351a0e0a5c686833518ce) (ReplayFast.packedGroup 6 0x33140f484f52c0a41541618210998b3314684835b006a390eb1c8286998b210c680835d03fa344c6628d1d0bca210c68081e909ea5814085814b222e4152662c8431a0207a40fe8d1309ea5814085814b0f6a0b0e04980950586342a0c5c18b1a12210c68081e1012207f468996050216052c24a835d0dd1062e01a818b198a06f47218d0c998b06040c5911b006a3314883511b83fa344c4218029005e00d403d84910946128468e8d1906260a3c0728347024a135c86d418b8296346c2fc8d1d0be6062c0fe8d130946441e4218d01012207847c0c10b2c0a1ba20c5c1fd1a26347425188431a020784048806b2c0a042c01b803506b6441c68681bd050e374438680e31a161cbc1c3818b0a4a47e20fec1fd108634047c0835d1a113e06b268037086a210c68096050216124425684a71a3234540f4809502961ed40a588431a0201ac24884ad1a3207a4b0284a71a2a02543df86f3006e13bc2188d17089e115c688917918cd07f60fe84ad1a32210c680849103d2052c0859605094e345404a86e883fb00dc0fe842c8c13001c14041fd9f023f3437c95cd18ce07f468486091a1a06f48bc8d111edf21a468d4609806a3dbc185860883fb57346338f811f9a1be43949017086e58140fe911b1a1a02f47b755cd9f021cac3e984372bd2114c22b8d051a22345c2c395db2c1634347b793072bed446e68d845122354846908808083fb0a540fe9211800e09e27c0c8431a023e0406181e11a0604840918f6f1a1a00dc21a86012bd93e064218d01021604fa7b7c8431a0201acb0280371ede0c2c1848d091a16079c0498f81029641127b7c8431a0258140858037005200bc03d80e52c3e039c0838c671a0a076c09f86e91f9a024400186f91a0601fc0908123086e3dbc68d4609893234743048288a20f0c2c01a96509f031d448838d3a998b0d6c1454843806e331468e92112c5e210c6628d1d061a34341898d091f02046c68183111a160e1c11781bd2c0a343c0ae8c672b9a020c379875f054d3e0614a8f80a423331468e811f023a592a662d6271086046c6818091023e0474b0286671a1a0c2cb188cc52b92319c68d92111f92344a908cd0900da128c38680f124223412662d6311086199c686830b1a1201b408d8d032c4e0244b02962d0e1a57246878c6701e23312b18c11b1a06210c3338d0d0612342c1c3830b1a1208bcb029644ac4f046c0f18d02abeb34542ef8dbc908757d4684806d0236340c048960503c6589c0a59631092212bc25884ab0e2a344c68c8d150f8a14b44215631ac4e047c08e96312c9717bc68d5645a0920a9ab18c6632c4d58beadb8d12ac4f052c68e96272c5e1b4c68c562fac5a00dc8978d131a1e57d468485e500da046c68180912c0a078c82286f7207e0574ae68e1d18cd58b6251849f2c5d589e68e95f51a1201b408d96270cf2126468e8d0303c60244b028037004200a401a80c70e4e1d143698d192c5a12a499e863d0d9e193ca2882b8ac5b078c0858029005e01ec07285750ae614942bb8223031634141d58206ac4f047c08e85af0d0957d6af095f4ac0b0c1c68e91392c4e44e41798035051157d601a8286aba31104b028c668c0f180c30355af83d2077c68096171a0947f60348497029657d2852c039086a36f42188d15095a34642488d1b08aa11642288d1718ce34448fe857d07c256bc501482f8ca608a401185df0b6657441ad869f050a1834684882f060a0a0463390290de6052c8bc90a51a22341c2e884512221574601a807b02994f9630f8d1aa37f0d149f293f8a12f076c0858005237e586c84b556983ce01ac0a5962d07d61bcc37b87b10e4204fc00780172c423474ab48d13092a207cb0785df2ba10fae0a591791a220fac03f84370882344c68d85ff086158b60f3806b0296000c0048005008604fc683872b206a48743dd85df103e344c3048d1d2c4312641839044ac2701b468580930de61efcaf8cd0f2087079c68081dd198b056468241fd852a07f2233c6550b0207e42aa8d13092a346c2308d170b2a13b432e899120850fd66888d1307be1254037809d086e052c03d84a92be23474b098d0507ea01c408290cd21a2342468585e503ba3314b0743f5813a12a4af88d1d1a26344403d8c6708ce58842ef85e51a12487418590cd1c9e341c0329221254e0a246858035007258b4b2583f51a01588624a814b1b91584e68984951a22052c03d95e9020e319c8668d090bca3722af8cd131a220c34b0995f11a09584e03d84a9061a587c633849500de052c3188d0b0126077417f95f4ac17161c0a5960b1a2601bc24a86671a3a18c4685809303ba408e1e09022ac17199cb0956098bee36f2aedc14b1a2a56f424984c6a60f12bc03d830d2c3e007c4178d1aa42703c403f52118ca6343c7d292110612539a85bc1eb0882052c251806f0602024c06387bf0e2a3f3437987bb242642dc2f28d09243a4a9c683835b00860204b228d0109ea56c40a350b781260c04251806f02961c543dd87bf0de6110485b521380de052c38a87bb0f7e1bcc22085df216f42dc40f5043829601bcaf4916f1a0a34440ef843920850ede1858333057612a48b68d1521761ecc82492131a160c0437583b70549484e18582bb0952345485d87b32092484c16a933ca42748841448d0b045245de18082a2a2db)) (q (ReplayFast.packedGroup 6 0x319c220814b00ca01a418282dd0526341c68783c91a0a07741fa8d0b2c26583c81f8e1c85bb02fc633814b2bad0b566e8900f05dd0a86071830f0666124407180bf18ce01a4091807b05760edc36782d505ba342c6838093045a0a4c6848d0f1f4a34140ea80f103ba0db417f871320e61d94afd82a110d10ede07183ca861f019468980bf18ce0c3c8a487250956345485d87bb0dfa0c240218d0705ba0eda187c4911a2602fc633806502961104370918701c634741e28d09061e34542548d19216e342c95083cb866a0ede1e58d0e861f12446898065017e319c220814b230e1b8468e83c51a12346c23783b709650c2622095ea85a3111cade83e12bd604f66df86f280cb346c03287251a3a1e5468485e51a26177c09e826d1a2a02fc63382d1201a3442168c49f008a111cade92a90b72188209ecd1b00ca1c9468e84511a22177c6de8499029602fc6338d152b7a0f84239936f0f8501963ca8d090bbe346c05f8c6700ca45241998d1d01c60bcc18485e51a26455c6888045027a1884136912a827b02fc633843702961264b099213027901963ca8d090bbe346c03d832b0df60c3c689807700ca342c04982fd05a23464256959901c90b462288d11017e319cad791fc80cb346c2288077017e048c03d82d121a2019421390a51f8d0c3e37d84370f2a34240a582bb0bbe346c05f8c670bca12548b68d1d1a320c3c9f2874b1a1618c41688d151a0e0a4c02180810de61ec43f984ed0a46345a3a5cd19029602fc633806901260bf411781eb20b50c3e24a8417086e052c15d8d1b017e319c2dc825f1a0e17441688d1108ca342c1ef80931d0240fc687830f083d1bee3ca8d0906560aec2ef8d1b017e319c31085b91136344c2f284411a3a097c68382d11f4212ac895425f852608ac02195eb04be1d2c37d489b9a36177c310807b04da226c53e84af1a3929f632991d2913701dc0728033085d1e562ef8d1b2442342c44d8d1d0f2a344c05f8c67216e45b468c489b8616452419a839f0c9e56d23cac30b072d09f613e8043203511de8018288817f02fc68d44679a1a341c1fac3092ca5075e19982bb22ed02fe2338d1d017e344c22c81d71f0902fe05f8d0d2172572468095e91a0a052caee8013892a076c21f84f107ea004cad94467817e57fa1fac43f0f290b9622c85ff234210ca05fd5e91a0a588c1728d1d017e343a172d5e91a0a01ec983889b1a2611dc68a40bfabd23414b1180bf22de57a468284591a26119c23b8d1907ea345205fd16f1a22572468081731a2e02fc27884ef1a260b9468c40bf9a2e1114af48d050b0e12640a595c91a02076c608859505ca344c23b83df14fa345425480be913712ac186961e90d30674681479583b613c453e4793892a10e4861418b9a2634240c58d070f2657b20c5c2f700de052c24880d1024601ec3338d1d095612c468a8d19012a0f8cae8818b0e261efc82290170de640fc68d841f2c5613b41ad8d1724224594633418b83be07a46828d012bd2062c63387f30f761bf4041479385ee0c542558d1509623464ae8809502961244af18c670086580c45681df1a09129618a8d1d095634542588d19012a01bc0a58491046a08f46838d0b05ea58a4389876523490e5e68d90a5072d0db6687836d1f0234321b6c2ff053e024c0ee80f106b601d4034812300f60c541b682971a1e346c6839633046a12443c9886900fe129468880630f2921a62488075024600f40228d110f2b54c44348d150936344a3c9c3c10de61e543c9838522fd129621b843d094a344c68c85ff22591e56091807b0de61be43c9874522025704b0d8d0286db07741ad8d0d037a048c03d83c10f2a0db4687836506ce0d84680901f212e487a3cacd0b0132340c9dd838711350db60ee835b037a048c1c2834322fe1e541ec86f72072407c1b68d00a1c74a9c854cd0f1f030d6c1b2836706c255a46804cc5852a06f485447559a02079c3aa48438b52176a187c4f502c23402161c1dd2c75084618985f9250d07f61f295c6831713b4b00413dabde3412091c03703fa344c0c58d0302461244250849b1a32331468a412382463e04682412383fa344caf3830f1a3a048caf48c6710863404b02806b027a052c16181e7221d048e1878d1d024634241088d19005200bc7c08d052bd24cfc63382951a193e061878d1d0586052c09e88431a02581408581db0f690c3e09e88431a02048c684814b2c0a07f468985e52c6904f60a581fd1a26210c68084f11a2e048c68482111a32062c681810b061e076c09e8d052bd2163488d8c67222e347468a85e507c6207c3db8fcd2c92343a187c8431a02048c684835d061e210c680960502161ba41088d190316340c014802f00f6025468a84a90a7a460a187c2111a32062c681807b01c60c3c04a8d150e1f14f42ba430f90863e04680412384223464091830f1a16024cb02830b1a1a06f44218d0100d6079c38a87c50e1e038c03d85748e1f062c68181fd1a26149429e932b1a29048e0a5818b1a06048c09088431a02581408580350e1e319caf48d0503b6438c68e860705860a3c1ad86e8a1c700d414390e32bfd1c3e4218d01029658140858035220e079c387511b896243ba88bc4a92aed441e1088d190316340c01b80951a2a41562548cc58a7a11fa108c14b03fa344c08588431a02) (q (ReplayFast.packedGroup 6 0x60403784a323d202541f184730f861f1481f8715098a10821dbc3970cf619f41b1823d076e2c8ca60839d0cfa1aac1e2854b16210ede33e83b706c50f1626593c2876f0e748d143978cf619f41b1839d05a21a1c1cb88230efa0e3c1588b1b28262ad21cbd4c10d490d8e1b1867b22520da65ce84bd17510d8e1da82d0861f1dfca09423d873a08f2168c67b22520b4216ec64f29ce0ba4329926a85a31a7c13f42a18492473213fcb5904f312f45b1423f88520fda11ed1cf2a7253320ebc65308de474a0dec64f056218ea0a5c6810cf20dc2091c49703d61efa05fc3a107ad01ee07c915480cb0174a98403d8cc612ac31d401582020b4c9044011802244e400880c5017e319c17c8d0d2152048a008d615007a340403280e701a202fc633806903ce0044686807b1a120d748ac8d1b002a341a03dc0111a1a01ec091c0bf18ce403c683804300ca438c01e8d0103ce039c03490731ba2346c11f8d0b0bfa583c37b83ea802301ec05f8c6700220a5c14a814b1a0e08d4684401180ca039c05f8c67007a34040f3801125fa3422008c07b017e319c00880431a0e08d47214109819e0a1a008c03d1a02079c05f8c6700d20194073901300f600f46808065019e024c00180111a16042468382370296048c379902926664c3c684414b80ca033c05f8c67052a0a1c684412380ca039c05f807d18cd042603d803d1a0202fc6338297021234241ae88948213595403dc07b1a1204240de8d110246024c685823d012a345403280cb1256341c007835b007a34040f380e7017e319c0a581d71a1908462c6911683af04fc80e9084837b0424007800306b600f468081e700ca039c05f8c67088e487c03f4109807a34040f3806501ce033c05f8c6700d21efc82286f3207e052c0848d0d1a22084414b8d1b1a0e4a9490a8d130bbe1e4a084c03d1a02079c05f8c6700d2019407387bf0de6034406580c90246052c68681091a1e0d841b3818b1a0e57f47b78d12831708d48d8414b817e42a4633407b86b600f468081e700ca039c06880bf18ce01a497e9159052a341c68d8d0d002b01ec3df90450dd21bcc3a88005002a45e403f82811a2211042ef91571a2501ee032803d1a02039c05f8c670126003c685813f21ea3f3468886f922f100f6091807b029a581c0a58d0d007a344c091807b029a019407380d1017e319c14a81090882088c04186f30ae6573a0a5c065007a344c091807b029a4b741ad80d1019e052c684818b0bca43da0c5c06501ce02fc633830322b2341c0838d0503ba01a46e48d111a3643d41878d0a8297048c03d95e1029900f6b08812300f6053403280d1017e00f468e814b1a1a041c0bf836906c65754a47403d807a052c686403d817e319c68b844b024601ec0a6806501ce034406580c9020e05fc1b483632c3a523c1f886f3105e00ec01e807e829702fc03283152c2e0422032c18b1a260a8403284ad07890196150806503ce3402032c1d70316344c032814b1a120bdc05f8c67052a048c03d814d06b606f4379902904f209fc00385df1b7a442c68a82d11a2106f60c58d13017e319c032814b1a120a540de82110106344421b91128543075c0c58d1300ca052c68482f7017e319c14a81bd054234440228447115a456c04a95f48543075c0c58d1300ca052c68482f7017e319c14a81bd00d20f941509045012a345416e85df22b60db621b8fba85bb062c68980951a2a129c85a42a18316344c150842d0316344c03284af2bd90a8605f8c6700ca052c68484371989084602284472bd5075e032814b1a120bdc0de80bf18ce0a543aa812300f64b740a6418b882e01940a58d0905ee02fc6338295037a01ecaec818b0882125468e81d71a16026c18880e500e634040f3884f00d2428a0ebc14b1a1208bc0498495017e319c220806505ee0a540de8069214602fc633844100ca052c68482f7052a06f4b0681e7076d052e03296371a3601940a585f92bd9052e0a58d1300ca0c5403d95ff0512129494340659a1a346c10880651a120c2c0a5c5ff072d0196686821100ee01ec0eb80650932124c68e8d15061a027407240659a1a01941508d0b05fa052c05f8c6700d257c404990450ea234ec3898765045e0ed415341d78542342c11782fd017e319c0a58d0d042201a40718491095a12bc68c8d1d03d6024c389876503ad0a8605f8c6705420a4c23342a182963434108807700ca01ec16e90d10542124425684a7095e341c68c8d151a3a08ac04a830503d63f2a16ecd0f02963434108807700ca346c05f8c6700d201ec685809305fa411c3a8901706da0b740728491095a1c4c1e2c1eb1a310b7604e82dd117d0db66858093029602fc6338069061a3474821962085bb17c42fb863c85430fd468642118542344c032807b05ba34541088d0b013643448668d0900e6340405f8c6703ce0c0c37542119a26019405f8c6705ba345485d87b9202e084468482fd1a760db437583b786b6572c6804211853e0b741508d1b00f6393c108863c85bb344c24a80bf18ce052c1508069024601ec04e90cd1a120b741db8d0b0e4a343c68e90432c1e1d4441e835b06ba57e21dbc07b2586434216ec2a100f602748668d091a26019416e8d1d061a03940398d0110b60db624a80bf18ce052c0348d0f20860d74187d60f0ea234ea16ec495017e) (ReplayFast.packedGroup 6 0x1a929a5c399071d374e0ef81e91ba54cde2be945682130424045533380e2014ca02532b9812154c513531b825a073248bcf41122e3b52985c16302de3fda983c09305ea411297ec6cb2989434e8b690d30fe541b6836829ca5bb0ac4279508d8a76423427152d1a5a230f43258b30a5a319243238b16a587095c68352ad8c8620ca954c3f10c29091e15785b7048d4a862cf92168b7b4dd432084ff0b794a1e1f284e0a49b040c85745e98ce617a2871c64721c5007e00f924ca4ff1864963526b9d523bec1488ed0a43f03bc90f5251870605e283bd07720d1492e3208643175549163208d4893eb19848be49f38d460e0a3bbc9f513e50ca607b83290eee081a4fac3ab076a27d290fc48509261d32908c979177d48365d48551140d47f65e18551142547ee07580a8a3f319045564c4786060bfc75e428f9eea0a3c18984f291b7423446d859489f3132c27c4b1b8a323eec21684ad238e038ca12851b0a2a13fc340867d0d06105c8fc86350c9e18f48e9863f223a0d0c58d93ff188e3d9c6114c47988e132c5b891fa988f130c60b4b1ba3fa2c6c2618b0118264e045aa4b1b96362dac9c08c46a3fb1a3426586a510421f5427cc55f09f147ee2ab9490a3f314642168fbb095a471c28a91fb23f230628fdc519085a3eec25691c70a2a47728fcd1c729b9478e55e855b1565477626184bd1865473e0978137007546860a493369e8707647a1519b8c8a51c2430c1d910c1461e250965e802703e4009518383b605128bfc693276145e6049930a8b2f08942cb517787424d328b6c49b24a14596240963ca10b1464842515b8db64e7245ec6d911791d561bf8754a277125489d50cf812e433a159c5b3056545660749020a2af00fc968482b89da20aa3c1c1a50f0526a61bd89a8804f00cc01348bf839222fa633c1bf18cd4536326914c9a53023c69441a183e606828aac0712ac90dd61a38374a2931a349d651398d364d2a88fc5152acd446e09a94e2a21f192498d51078c924d5a013c01f004d44061a293f8a1ef303c2ad8c1892df18d431d84af12dd43d607f918c9b0b03fc6c24ff380be3fca7a1c0eb2b2533a60f0924a99cf01741f38414876f0edc21f8ce8876f0edc222844b19cd0ede1db8f42a1d7144c36b85928b7b20643fc87f110461a9c33686710b7a3efc1fc812709c9438e373919b0ffe19b493e50d78a324772802c51b200943361fc8c90a1871a6c9af92bb258e0c4c98750b9860a0a0285bc667078542d6236910b08d542a60668572a14b1eec3c950a386fe394a84bc4cf294142262679128a10b04dc20784e4a0e748841c7505b850a091a823c5131fe9410e10c90389093195442492caa073144c703501f8a263dfc80ed291226e138a80dc6db0b35404e20484e09f9704d40bf4fa58a2a46f27c6c54d030651f27c2d1fb0d4d3e0628a8594917b1a6c45e4f6f8b3e1a62771c6450dcd3aee28993de9ca7186ca0b4c818c2e1afa48fc64528b11d3e3418343068a0674aa943fd92f20fe49d08823123e2082094c291045601b4024808f0e9e0ff438086e321d632041a085530c8604a47df4e4f8146154c7c682ce905f0c844174e49873a0654a2f4d218c7618d418886629a3f024c82d4d039a06347c6904adf9c922b541da8ae714a6392456a8adf1baf0eb45774adf95be4734583825707023ab256fce4f0f021fc456f86171bae3ff412b85c51ca6346a740c2b7048d394e1fc8aff0a9e152c5828b030a2625aa56fce490c4216e4326940d15be2bba727ce4927b62b52724ce4915de392e34e9260932f4e9c4cb4e499efe2c1428d813513ca15447248a53064a36fc3218afe9c930dfc1df8a53066251ba721c55113c938fe19290d69c3b17343104de7864a3bfa6ebc6170c362c1a56fcadf075a2b5256fc61d075a2b7a6dfc7f90b0e503a421c64d1085352612b8d1a9a3b012c2008709014d346e40c86c90fe21e1468b4d198c92096c3fe877d1a2f55b42df4d1584ae295a689d37d14f1344628188569a1f07dc2b94d0d83aa07341ce954a9a1704e426f943e904f12544134d0983b60802683c33d299d34162fc8cfe9a07027c68f8dd7058a379a1f8c3f1085902de07f80b681871b6c8d340bd8a121f5c3ec87b10e86107c06180bd04013406250857f09da107caaf850899e3074402c81ce998b017c02d81d29947032406982269943193c9bc4c9f822a067a633c11503da067a45fc0ff113701640594895aaea1852434cb391691216e61b864b164d213e9bd863a8ad315a4a8f46e184ae1b841ac483d907a213c65182931c95213e14b8291194120f67208c9f052a38fa417c6450caa447c95647c58c9e0ac41cd82ee8f731ff43be927f0b7d1e563ca8e490b023aea3cac7950526394c2c08ee28f2b32ac2c08cfc8eff1a9c19290888eab148c34e86c28e97154c36446fb8746073a370d2450b8117f62a991e2898b19049be44b3a91219aa252cb2d097e2c5a24fc09d09524832233c6cb0d9e0f4a1fac6430c8230d21f5c39907a90f2e33d868306e50eeea848636876f33a42238cf0831701d40c54397a1f20d4a1b1c6510bb50b4633d94c10bbe19ec33e868705a20d8c1cb83b7077608f4619938118a61934ab584bd18310f2632984f287770e74265855f29821aac6a4882310420f141dd83b90fc61f542a5839109f2)))) (q (q (ReplayFast.packedGroup 6 0x365e15883929b27133c7bd4d91a2ea4ef481b4d758d0a0e3488e4d6f8d0219f43418611291a565a383c0710e0d0c4631a863b06224472647cc8f2b4a33d26b6c4c3097e2e5a6abce970d763a7a6aacfbb23a534f630e840d0a2e467435e4d278d3a4012691c10302de568427446038cf6145c80545f38b5a08d42eb456d890a2052285c05301150b9604c934085b335a40d68e6c828b161c74441099f7645f2062c055046a39e404580cf01a2485406282e5222651ba062c07100aa08d473c81090116032406792150d3e031430185f928de09ac2e9963f2aaa543a062c23500aa39e4084808b019e48542ef80e701a203347d4924d251e505c0629647028a355416c850b0be615b43338dea8adb15b43338d228be7349c2b68e028a17125421f835b002613c48c38423207e1f3c28584c70be65542285c4ff0aee142c69e856d1ce517ce33384c71cb6122c69a450b89fe4baa16cce79251e3ea416c8d750cce355a16cc0551cf2022c0679215046a0424a0b81451aaa3ea4b23924d05b2373c705850b0b0e199c2f94d5589fe015473c82350212022cb2380c9255517ce6f68f0302a2122c4cf8da88a170b640ee80551cf2022c067921500e2032411a8109282e17cc34f924d2c82373a16cce791f52493416c8e7d0cce397216cc0551cf24a3c11a81090116033c90a94172c8e03141ad80e70a160b646e081671e590b6673c928f00aa022c073823502120d6c0628fa9019e4854a0b96470a16076c035808f09321efc37f82d90cce36a216cc0551cf208d4084808b019e4854a0b964702ce417c15d91671e35051616c814502ce05a4793414585b239e494781451ae205cc6b0414585b2051406280551cf2022c11a810906b6039c926808f1aaa364c73e810d0932365a6aac2d9028a01ac02a8e79251e08d4084808b019e4854a0b9647018a0d6c07381db0a1637046da84990916012c9e6874c8a17076c047810d0a161ba424c8f4885b3015473c82350212022c0679215282e591c0a280c500aa39e404580cf242a08d408485df01ce3ea4926928f05b235546b687930f6e3f346b7816702d235926b7c35b002220c43338d3e9adb355473c928f1ada05cc6af4d55846a39e402a8109249a022c07380cf242a177c0628145092a0d6c047856d1aaa05a40b98d6f1b2204346cbc1e70dd135be24a81db0dd204346d74d55892a0d6c73881db0dd204346db81671e3d15b63c9836b0f6616e438090dd0576459a16cc05505b205a47898e5f1ab23c140ed808f0872410216cc35b04d616e416c80111a6a35546dc883085b31254047836b1cb6369c0ed95b8828b015473c808b019e485411a8109282e177c7d4924d251e051416c856d1b96348c6f8816904d6360c2e881ad1bd644848c487928adb015473c808b019e485411a8109282e051416c85df251e09ac2dc85d10cce349c701836b8916012c21c83df0f26541c20142d99cf23ea40ae815f298d05169e681451c0a05cc6fc41459cf23ea4926928f02a205740af94f71b7635c473b81ad0ad9031602a8e79046a04241ad8fa9249a4a3c062905f0576051416c8d6f02be0be478342d985b20bec6ba8f571cfa46140b48dc085b33c1c72e8d5702d250fa0a2ce791f52031477280550116033c90a8071019208d408494170be6417c16c869f01a20334926824909fe0dac86f8617028a18d4b1f950f08fa15d42ca830720fe3d6a6b7ce0b05f637b21b5ce79018a015404580cf242a01c406482350212505c2f9869f2c7e0dac1838e0a828b03241a1963e818b417c06080551cf2022c0679215046a0424a0b85df06b649347798307018a0514743816904d6365c2e8810d1cea36e409f41459cf24a3c02a808b046a042415d80cf242a177c0a2816702d23cea0a2c35b04d617440a29185106235bc6dcd0a50e5505160088db926ae1e4a062c0c501820d6c27881450e561eec21f84229de70c1c73c8fa905f237dc0ae8f009dcb3bcc78683011dc93bce17a82fb1de54f6e27893db0289461e0f484f52cca461aa47c0fb291d34be04780951a5d40ee048903a8a7314e425483f29e933d242458d74aaa339d42458d3e9cc7398c789548f81f23972a02c4a3084541fe277857d1896202c5d940a989261214263907f01514f9628884e8a5ab3ddc273504187be4102731d4051cc53c2627884ef1e1140ae3338f069cf34f9411a902b25aa51bc11a805500e24a14144814904d603548e48e78a5ab40ac9f2823525aa4a14aa88167291d554681592d5250a08d49f2948f02e639e433f84e4a91f554473c52d5a056523a820c06f09464102815c23500aa40ac96a82352a124884279861ea55701c40a88149255600eaa8fc04f080940ae02a902aa9c713b46fc54dd8d0a524626b9490a99f086437d549189aa00eaa47d3e5046a51be02a826b0b4e39e2815c235205551660ed813ea87f46146d45417846a44cc135540580263c329fcca6106462a5a8fac047035247d29f2c055046a103413553db894658929e6c2bb20bd4f0e02a826aa777005c20253b18b3607c42c953ad8b5227d4690539d837a12ac4a1538180b609aa9bdc54f27994dd611782fd054542a606890a8a6df193c2db82af0c6d371e0f381e303ba371a83ec39b056241f2092c4d702494d5e8c491669d23026c748534d8b3e095c2e05239a472) (q (ReplayFast.packedGroup 6 0x21940588905121a0f6c12b927a816300a4039c3a10db6350a002c707000a01cc4868029073e1b6c47c864326fa1b44328890480e7080c352400581b6032c03a8071066612dc658807500e2036c0658333096e082400e81a301621c1c01486db0aee10dc039802b0da2469c4db83c7057220f46e3870b00520efc039807118da340c0788e83040e001482b470b80520dec46343db8e1600a2104c3db04111c2e28f928887b7089401442098d9e18fc06d80cb06661c1c01486db07b6080c486895f11f1080e1bd80288177082405d82028e0f147c0149289024e04d4457898711120cec321885c8d4b147c2b045758a4215822b1c5150ac300a40398071044a05f2234c2931bbd0de67f185130f7903761ce931681b3125420f40778a4a11fa033c0b5039900b63288f9c805315d403b807100520dfc03380d9005a1c1c06e88c3116e22ec320861f08d225e206ec02b003a15d4014802d04d603641bf80db019601d403883350c3e330a016c70b06f2036c06c80dd00ce00b428f866300ee01cc2b088bb11564d9c32a856309da13bc70545618e160de4033802d0a3e036c06c80dd0cc6032c19a86870ac201dc03983250d4e20b43d186a5132a4b5c32a83af03f2398c6fb46a58e160de434385610d4e20b43d188230efa019c016851f0cf2036403980710d4a4b5c0fc8177024e0d64124825111d210341b1470b80ce15d40148379005a147c06c837f118627144cd86a581b2158406d80cb064a0cd435247078a32019a1bcc067005201d403983790d061b8e28c900a84e7103442141478ffa1df4ab692fa81b300a42b0807500e653a41a180d90756225a06cc561064a01d4014807700e653a4015801d0aea019c385861904d6036c065833506860ce41bf85610036147c06c825706a63a6c6ec8e9f0f0a13c44169069133503661d5892080cf00a4119856100ea01cc03394e9068653ba033c57500520dfc11988a300ce188c119825712ca0944468824900ea01cc9ad86810cf20de2033c57500520dfc9bb823306b6007401580d90e1625a49d088230ffa1df41a9906106720cfc1a0891100ce473496c826480cf08cc451885500ee01d4039807100ce0074015896504d64d3475a8cb71d2a377402283df12921b8c391814681b315d4014837f26ee08cc311869f01b20d4c3c2882d29a21a9a06cc07500e621ca014c89d005215d406c870680534adc01482730e0f01dc038851924bd09ce014857501b318741c140298aea27cc038851900ee00a41fc846480531c1c4a8802900e201cc28c8177024e220406d80cb066a09cc06c4881910225fc19d8c9510bb154c7df42738052254438385750a320e0c47982728dc3167c370427384e62214a4a885c84e715840fd8e0704e5036603a8071107a217446188a7116e23cc2a9935d117500a62ba88fd12a215d40b280d90196089c4d18029110a260c4dd88bb0aa64912014c9510aea059406c80cb044e41ac341870703f205c47fb89a327ca0fe4014819f111e1e6c3fe8c9525fe22044bf85530ff13256320864312fd223e2b08cc707860c941d3888f23b2225a4a8c07300e2146409a81770432006a484c5191a1a46f247ec38311e7186c96648e5874619449b8485389ea37c2383c707070615d2383c01b2986242444988fd0a3e036c065833525ce1a9606e80db00ee01cc32a86630d4915d62ba88f301b2032c03980710a321c1c0be8135044d15d603a807306de23942ba807311e6147c383812700ea0dbc346807700e211941fc840d264a1a9c339833b104623e448287fd192115d62ba8853192a24324a6c1df040125262f292f4927b163496249378a22006a479cc95113922be3479050913b08cc42988f68aeb32542ba45bd8b7a3a9a2bac8530aea4e42436c69b0d8115d62ba861b01b6037433180cb066a214c48488930caa4b9c7804853875a1582352cdf71e1a13c4789457590a608cc2ba88f68ac34c0c2b080db019601d4038801d00561a944a888530c3a227419a826b1961214e7d8801a8d4b1a944a6856101b6032c03a807300e2227419a93a11962208c124877d27320dbc47946a58d4a158406d80cb00ea01c444e83352a011a9606d80cb003a00ac30c889d066a09ac2b0807500e232c22dec5e51d5d15d603a80732845158e03b80730ac5158600d89372606147c2ba886d12a2037406d807700e616f42b085df0caa198c2b1cf5709ea38422b0c5610ac61a244a686a50ca622ba352c07700e61a9470784f51ea91a964a686a510521bbc981885300ee01d4038861912922274900832708ca0fe48ff8d3912670a5c65f48afa60601dc03a80710c1e227430c89490c821b4ca148cfb052a3b822dec57510da254434486a510423e0c2de486da606037406d807700e6530c28e894d0cc61a4432a89371eae384427a8dbb1ec515d698180dd01b601dc03989370aea2544a618dc1129a198c27684ef115d15d627f89370aea1a4c35388211f0616f42af893d265a49c22dec6a300ee01d497a92cb0ca625342d7931f0c2915d627f8db910da4c0c06e80d90aaa15d46e08951099e25ac20689331292154c2de4dc1926e4c0c06e80db2986253433186550d2601dc0398dbb1eba13c47094dbb8c3a2524424889c9b7313fc0398071043236de09a81769b6b1a0ca488daf856e0e526d3c06128ed) (ReplayFast.packedGroup 6 0x46862888dcaa33b04d437d40878d961b341744067a4a205fc81b808701121bec033433785b60cda7c6c4cb0abe3e3283fc55320fd464e2a48a30a313276c2a98aaca30f2d942a989fea2eb1a343478b6ca27b2224809c51909c6146480989489ef731047bd48a3a0c24e6459f4197873600dc01088f311460aa40cb80e4a1f743ec2a8855316c544769bd8aab0aa2274a442d469110943ee4fc854f13f943de5ef85531439439e4ee8553155d437e1d1951aa1bb30842a78c0a9f973f2c17450d184a22a6a2cbc6a30b2d42968019426a137049c8354f5b9eb63fda84cc5530a9a2d8283fc54d186941e65df854f17553fce2e58ff2a05f4884817505f80b6017c0ea50578b4e4aec1f29426a037102c80d46f18a9e1bc48bf4b158c8a190c58a4125825a0492820c6db1f3540c64449010a05f0a2418582e8a037169c2098f12a02325248354cbf81c212c42c98cbf0b310eee91083baa0171034a1b50058d9a41ca7f9c4d90d093f2e9c782ec9f63104c47c4fad81a203841134e758a323fdc73a896a9f2f102445d426980720094134447787424eda1e5c3cb08ed3dee9da8c52848b091431c4f798a2a41e27bbc17502f2139c28c95a09c7706a471d4f5b899e4f4a7abc3a103a93d2602e81d49e3b133c3424f13911223f2779c40f08da014c2744ee59f2e0dc22d8c5b30b613b862b981f50a8d16c633f85b11292138a76fc4d1250d3a560fc909a9d230ba49c082ec9a5734ac2714e8984323f2a741c34326c64c4a73ec683116e39e620791ca921304d44844e4f8c96393a73ac409129139ce0fc817e9ce3190cab14e63850a5532092c1930249396e26784e7081e10242d788fc9c1704c401d49b78a924cc24b3c39b235d165e4b38ffd0b2e382c4db91d7192627924dbd1d71926384c4db854f15fd384e28a8dca9bbb06c416749e593ca154c57f496792ce41a441185971c1619043fc864f2506342a4b3cd131c16259c32780c292cf0e6410b8135227a4b140e781d51c0606440578e1325e9165e5ad8d131c1641a4411877d0b2e525c5834597a0d2208c3be8b5b06760d4c1248689264a049c4b38a2716b61f149478597183e154467d924e92cf259c32782b129aa377461282310cbe1984072818d195937764108f832596155480893191bba306a709c65310e5382e7058e131c2241a4411877d0c820eb450a9243249e049c2a8854d17a249c45e74e139c26382c68990691cb6208c3f183ad179e324c577839d05621c1c1c9846f030247a45e64e5b832a0e741d68c931b2e2bba709ce0b1c230eb45e9452f8a5e4712705cb5b0c82382c4fb91d70aa62d4a705cb5b1a2638448e2855525ea324c7058ad49c2319045ab91d70a962d4a705c6530caa08c45ae4e0588fa18d2701d0f70ab2157c6084df9875a2f5a689cd1317460ed45af4dc18a2a37026e7c12724e1344e6898df9076a373a6fcc3b516b5344e5cf86411a252e765ce854f172d37762ac8c1e817f1b6c10f80be9b9f52645334dcb843e406a6e3c65f0cc203926ddd5171b762d126e0c21903aa073c94781a102ed36eea8b8db9876a2e1a6dac65f2546129c8be486590ca45f26afc55120e10ff62cf868b07f9350e44484e29a7328542a88bd09a17342c2a98551180d342e512854f1441340e0678fac99f7190c3208c08997f14541134c95831a0cb2636cff709c6134ca7d49f38cce33924ddc9bb090a12046af49bb9e3a122c6b140299fee138c27484d309a210544dd805d0051271612d8a529377369c20a49b799262c124d7c2af0c7526a687382e893370c8c7c24995ab1e0fc24c9c67f0d064aa24c3c5152989260e3469070800b00146da497f800a4b524b7c0051d210b9600282e492d30014a6e4965800a52424a8c0051fe5252600291ce927b00148d04937800a25ba3a7c0050e9d24ae0028d0a893f001424f4921800a40ba032c00500c9244600291b0921b00144954905800a562a47ec0052a31066e002819a91f300148e448f7800a26ba479c00528a90cb6002832c91d3001499f48d1800a4daa463c0052a39230e002953091770014a7e48b7800a543a455c0052515229e002944c91470014a28489d800a40c244bc00521a1224e002920e911f00148c9420f800a083a072c00501c900ee002803a911300147bb4885800a3de2440c1fb25ad21ce119894290cb3eec30a485d84ae167c19d93a926a921562d7955a907b037c066833313511c2e1cd8d968e0f0ac49f081bc8d4b104c94684e6817302e4937805909cd158e267839d032a45742b1862b072515d626785410a2a4f7a2b1c005073a0654a66929b08fa163c67894508ac354dc84c452f927a3fda25bc39d29b50f6e407919a87ab0014a48899300750f261ce91e0878f1a14119c00521f508961918a528413193c8da4203998e52248cd40cb853e0f22014d54703a9006e0839338800b00140148381000a15d400d4005800a032a06dc6db044a0f52065c8c3019624dca8540cb8052006c2b0928906f6049c457889281633c9c76885e51e7501c63239562800b00149bb800527260014346801b005201c42b1859706f6049c119905111ed01d6240852e80573adc67b82931dbd0016002801a803b193c31b4005805200141bd80290db600741cf91f0803b036c065807500e20074015833304ca32c2002c707000a))) (q (ReplayFast.packedGroup 6 0x213a194c2f907820ca212fc25f10860e2ca2a8843081a541a2fac2af26de44ac32f847e84bf1a8c421838b04be51542fa8dbb098652222fac38b1086102c2d493452b0a17d401a90308beb1a8c1c5825f239a188c9aa937f1086102c2d493450c9a561401d82af26de50fc2fa86cd0a2a164c2aa8894aa3356148185455a40201743e2425f8576473442185b9086e116c22f838326fe3aa4768825f19bd4e4e685906e93f32e5c2618ba892d316a4ac288a72a1e25a21c5d1cd29a61864421937f0d460e0c19893931962568406689f9099e104c32694550dba4f3436883a5071654642795393a39a534c30c86a3298a4e4ca2a93b493f3534c8e6833126fe1a8c1c18619108627e465895a100ae034494f94550dba474c3269519074a1b42a8cc843081647342d49585114e543c44485ee93f353148eb89f9075a285aa2ac8430b525614205841320625154a87c3492a1d545e0bf817b03de053295bc6450c864adc57f54d3a39a210c35194d2a72b154c9ca5511a4420a0c4d44e05815a02bc6e38e04aa1f47349bf8e80939f154c4e7550b8c8e192456b53b98d1241a483888232a164ee43238a54a8ab2b443bb8b8b0c965152a85ca5d0c962ab2906d5892419541e43485051b7553f6157884ea7f353f49fc550581920354aca53758136025c06480d52b21405680a904ba0964dd205bc0b70b3532f625c8cbd05223332432c5af10c953f619294fc85930c84164433780b60cdaa55c64318712aa655494aaa9fb0c8457e54f78c8619045ef51f98c8647e2a77d4ef1486152c51b54ef8aa6153461b54e98c8a190452e54dd8c324d52a6dc67f0c6953568e6884329a710343114aa98a92153c55454d18646293aa66c88920d546be3228643162d29168d78a44a98b19143218a54a8ff1914a3f50b5a9a642d2928c4bd24a152f65258553187d0fde1fb803a9463130c25e8a30a95b0abca1f4965917e166a02cd20100b21f12184c04306110fde4b283f69c0b18e404d82331c0a00eaa4bc68d0d163132a4ad2cd2336285aa34d23528d152462cf85eaa91b12c46905489ab5a570aa3bd4ad17dd4f7e9ef8f5aa8df141c588546984663c7286ac26d21aa18d2a2ac95f1715514e271867b2979514605794faa6c74d8c63a544d83de4072313c5b70c4d3f1ea82915293eb16bc4fa92050c752e2e5c583b5075a2e225c5cb3707562d1a59ccd8f09cd189e1198627013618e2317c19509aa11f42a34627846618bc31380d51f8d21a643483b516722e2a1fbc47d07ed510e1f684271a4150feac082e89ecf3d9c9d454238c86190461e4d8f8cfe363c444541d8dae1b02a0bc55118654f8601b93e0a7d7038469053e188fa3dca7e3c5b50c723f1c33153d38c560e529e6d4530a854ef632286430c822c4a9dbd37b16a54a76185929ca583028c9604e7b888239ea67cd29f1a4133b667c8445089633b29dac4c3097a2aaa7a6c55b153d33e67a6844719f14ea660684bf1845478614991e0a7272a64552895f13a1338e6718f38a6c7112c2208d70a67f4cfc9b153919f76482c8e9537f9ba23414279537b897e2d629aed35d197521b636c886ca6ef3eeca12863ca6d73c842458d68a6c73c9c2208cdea6bb11047665357807a18da9aacfbb0bee474a9a6c4790c6933ae675843919e54b8e08395589d2718e47d0803d0b6a3f1a31cc6370c7202741194cb58b5e4dfc7dd863c926724cc9718cb5052a3a7a499cec512663a4a758ccb508823ac2160ce8f1a8e0b0475e435d9bfa0d7476953418bf60fc2008c041007e004297cc0f1040d338e97c8ce2910b19fc33d8884a5df338c2238f20a5cb4b94977533f889610fc66d4f639ec6199c788531599c6110479552e5a5ca4c52654c757053932966558ca519514ce6192832314a94ca690d90db0b294c7e2a7854b0aa628fa966d2cd0aa6152c4f452cd93ce15345874a17a59a2f6c2a68a16a62f2eac2a98a0ea50304d49404ddd8d8e421c18f82511bb94c0e2a6854b146146b68d6892111f947ae4b5812707f247ac99252eb84920b324fcd09913f2152c4fd49fd93fa15345b9444da5d6113297fd443283948be04d8097245d31ee0938c7aa5d7098c4bf52e78136025c17752d5a51e32ea969c24920a5085610a95c4a59b154c2a58a18a577153c83852b78a0a2c324bed23512f92916629854d14894aae947916f05e14aa636e8f9ca1af435c951c6cd130d4a0610c83a303aa02bc7d285152501435e10c81350a2a435c0e784e9206e104ca259544a517095c9cc528988c2115422d8cc91dee55e477a528786422bca93dc58525ad49be09c813111f1497e2618b10a4a3130c61c52158a9e493a8fac1af198d464e8c98a2e832f10c41f784e0805f00bc0cb4e898a2a3a228e7c0ef23e913e634984f890931a444244d7981f235e273ac0f9239d209e07888269a5f48d473a470787361c1a495c0911a5d136e26d892a909f213c31b474f868e1d3a0c2c1e30309430e30b90c2a41f03dcb0c407b83be01ea6c5c3032c6909f6149827c910f552c443419b9b16066a900c64f2b051dd60798774a3c30c149694d79892a35e28e7c1df26512416326951085c7193c17147978f2e2412479d44f11e5472e79084391e55264e33d8992a393500c9f5420f841e073a8d8c4dd0d0946be2a485511481019e28f821900cd) (q (ReplayFast.packedGroup 6 0x139c15784d328a22222616c3c5079e416c4b4906910461df40029079175630e48318127000a085c8ce8cad185a06048cb8c34a0f31a2483c854f29c141e61e789690d12001483c854b18a6133c8949251183d41e6a559070a0b70f3c1e2899b9cae1f1404b899a9dcb2ea4a4c8aaa879f00144b483cf188241a44118dc18fc61df49e591d72956190c5198bab20c6049c6568c35272e30b2656cff70a32130c604405985624804a2a8059004a479c64a868127150f3e4b483c5079e31063208c40992b06f49ce847e9883475c9be911c879f1a2400293cb20e20014a55945500b2479c62083cf25e92c3634494e096070dec1f5499b85621c1c6568967095632524b4d4d907890f3e3298966878b266c1e7800519263b9482d83c514aa2c44a4c8ae9262655740c08b0c878b00147728c93078a370452d43c5800a416c1d093bd192641a441187fd2b1a526412b87b90b8a049c1fc83ff23ce139c341896916022b9c1e28b02a0b73b9483c905a961b2c3c8cb8b0c9dcb384c6498ee514aa41e69de937c9dcb324c3238b2912be2722594c64726f925a628c8968960f16bc78e499b879e00144cd8b29000a4ef483488230efa1da43448e131dca0944a899071160e41e2594c005079e266c83488230efa1da434493bd20e246241289513262e2c1e4da829f123d266e589899b16522c4c28893bd1b96472a4cdcb13097a2c1a1e7d11f000a266c1e794e91926296c52a921514990f3e002911f133641a4411877d079e4df24cdcee520d2208c3be90df13362c4a86fd06910461df43448b290c964aec9ea939916f52ca6594854f21bd472e4af89eca2ef0c8416750dfa77a475a82dd11d27713b965628aad1b83153c9dc499ba8262d9247ec16709d10f3e945950a850b323c0b991ca800b001413fc3cf29a609fc2d3836326ea0a122fac1351b810a162d393450816213c2fa901a84ff534c13f8284909f48d426788fc906b086499481d4850b0014a69869f0b4e0f3c351864d239a5614421901b08264d5401a82b3068a440414291bf1d0251a48d884d90ca6197c42792b723ae266c41a83ab2a7d266e82d92cd142e1a244cd484fa9a6169c00288432b0a406c1a282851d02104c34f803528d20f3c8e69355237e197c329910109b246c432682b306621aac4118829104a1df43778ee520de213ca4a905b91a2261c994953a9dcb531477289329edb0c94a68484fa0de54fc427951315513d5ea88902e815303bc0544f4982663d22789c6450c862bc22b3c56708f6471a6d0c94923cd2d1e29c8634966f12e465e8cb293f319fc93784e68eeb26d498992210ee925a61bd8135042e11dc957817e8507133c1414895804204e4a7d4775a6c20dba2eec34520b5176617c8774879f001442185a908165614209837b29a63c4c47e82bd850a4b82141c8872799097e1419356800b097c32680051086177444a82bd1f3a103435186dd20d227e44119369024e17641e792ff0ff10f3e326917710861034ac291cd0d46085c1e786228bb3190ca8342bd8bb2103459b9069057a0e841d58b47097e2d3215ec82310521df43c586ef20c2418c0938fef0302467c14f84f30ca619ac15e8968966f2cdc59e8b350a9e50524fccb37097e2cf244ac8432b0a0e749f8889513f131ae6359061233e013408781e31b4125a656b84bd15a90f3645388bb111200ec26f90de800b001412f93f10bba0f344b4484f909e153c2a48b0e800b001432685dd079a097c35186dd253625a2002c0050bba0f34a628aed9552475a4fcc413081622ec01d84df03223fba002c25f0bba0f340028969876a2a0425f8a7a800b0e844219585032a18bc6d388a7000a08f244ac5a92a1d0f36347825f239a210c9bf840d21ae1a9c411877d282622541e68968909f2c8cab18b10879b47343518843081a188c2d486a710461e2c209840b2b0a19341d193f1005a4aac2fa884f0dba0f3444488bb00760a7c26f92b10df61a140c082d1233e12fc4fc496992d2554a44ac6a304be435c8e68843081a188c9bf95850c9a22541d1802d25561b748bb83cd026a0f3a44ac68f0d4e208c3be941310861034351825f21ae4734311889512d312fca8e48959086104c20582d112d20ed457643cf87463d5c37d9503032638146e3936e879b0f3c1e68cb084ff103413f45dda1ae097a2ecc6450c862b5a12fc27304bd09fe30c85d884bf51bc44a8f6d112a09fc12f946f249e19441cf86a30bba104ca1f82b12726141ca2e524f8d1e1a9c411877d112a13fca378643249e4f4498f4895a8de2254a08950796c6130c5a95411912a09fc12f94110ca20e7c35185dd082650fc26182b128bb0ed45cb5411912a09fc328825f073e1a8c2ee8413287e51bc9c9c2b1076a2ea244ad46f27262254aa853938c8651bc25e8d0b2821225632184bb272509fea37945d04fe141c9db85071a162254927427fa8de541ca2e953104fd554625e8b58aa631a3c35388230efa504ca8d9550a8bb51bca98945d2a0d5546aa885071a16493c56a555193d62b745888553249d517635588230efa5174aa89553960a12f4588555189864e4aa2ec251282643eca2e5531a8de546c32186452a3b130c57f551b8c8619145885507a8de531488e906f249e29bc2838a66a8df447c12f515b8aaa456a44ac6430c8a51bc57f438b8562) (ReplayFast.packedGroup 6 0x11fa73dc26304c200ea008c01100fd32ae73d8caa99eb3c2c67a82951db9181e25c8f0686c31a147de81211219020e078808285230c4c92d86070bf20d846b7427b80de025424d9044825308ac094829104f5294652895a704a22be2a0bc6cd0d960cc4841889705dd338630b935a99bb095c4e24c9999ba33842968c98a09b4134965509ba1363efa616d12b185a48128a2c25b228926564ca842ca82b04d4951821903a9504609a952ca80f44448dd43bb8bee482a076c0ed260d097e910825f07754f4e8308f09849200126f9c51b294219ec36144078912101a6eac4930902280a644c7210f6213d425095b107f5321e78784b99e1237cc2768dec88d311a425c8c87052232f42788c88990f32cc2788c86897312e414b82951ba911a69e984f11bb211a464549e3864a278a2ccc59907e14a1e9438a5706462a32943c325250d42fe07190bea7c3374495382e689cb222427253d3997a3a6a634cc69088231ba9e8c69d28394f368898f26a4bf12f492f53b98c9a4c7a46fc8df09c51c46258871085fb01b417e53ad864a0c8c52e4599895a1662745ce8b0cce39829c9c2ad28913dde9be9369248d177615685dc9e8b18646de8d2f2b6e474a17ec22f05fa347a00dc2ef00360bc24fcc40d13f2175210ac6232a923d14328955526d200ec0978149042e08547bb537f8a2e3fd28a3c4e1081625220bad14702e93d163118263239928c65188a2499d733ac22084471e894df632885ad04c2176a9b4c67f268a22229aad3310cca50828cbcfbd232d40c628a90311112102c2705351a25a36f421883ef0a814d3e2a98c3ca66f15e4965531f8b524d5a981c4cf278e506a911c6450caa488a95dc61d0ea94ade3229223a446520a49bc4a7126d3ec67d889f8a4df171c4fc46a5899e19342d48f1d1a7a1a9445b4e93aa6e3a4a92ac61f1d4549461989250906b4a8caa18834a4a318947514f8b9f16552a3bac7750d3e3a0a7bec6d71ef9493e693851b0d3a1b343659261293e13a488884d30d062224488805d00ae0bc4177801b02fd48c62dc93d50a9215449f490891cdd0f2e34e83cb06dd486609c8da709cd4856631854f187d0fde8f38139026208cc1fb52018c8247121f5c3432af60faa8f5c32328d9471634b86552389413682692a0a397195437851c58ab651928cbd219287d464e618841b187d348e98f8d22a2bb30fc25d8c28a293371c3064d239a4632fca0b50e3855e373a7cbc1f50e1d3a063279437211244a4207867f29fa222244ac0af11290fcea73863b0cbe0fca10ac135042923de7cb88f6906b1444a1b81351069396e15b838e9bbb523431a4dcfa9ca0f526b9c2b726ad352e12491fe9a5f10a4a214c4191120f1a594c98f12a10a1614284ff05ba092443f86410d121a9c41187fd280e17124c7c03926a10a1616e82490d461aac41187fd0b7228e443f8641131e1714327859d07f204d423b943709d2479c16b85970c4a0a147cf863a943b28744634b138a5e0654317915d0272229c9e94a3984ce0b722e0c3f90b8128ce6a585e51ae5287615b88f2941f0a7c1c449fd8ca608c24afc9fd0aa2257a4f6c9ed0a9215344f549ed964615444f4495f8a9227ea43fc2a70ecb0924aab42a790fe1d94002858905ba0a9c5ef8a3320d20eac98b882d0f46208c3b489cd162637748c4487f8b12001416e82a717be0eb45b2476585ba00142c482a717be0eb45b291d707562ca45d542a7943a00142c48b0d12be154c51c868d0d4e20b43d188290dde208c3b4887f1106190c5078385139a27b4191919b198e123426084b50cba077416791b90e2609343b282a697130d2472d495f92be28742c48005075a27fa50ec2dd000a162450e895f8c86257a594c9cd2779283e1d58a0e960f103c27449ef8cae17aa4ebc4cf220234ba2c4c589188119b63368c7b2621162634486410b12016428a8e808b1319048eb858905ba275cac689e5875629ea4ebca171712273e6e79368939b0d0c96c458993ae273432385890aa6152c64989cf12f20d0c02c89e913de1a7c58349cf9926152c2a9854f07f20ffc02c89e913d64acc4f249cd8c8e273c9be85890756154c4e649cf96520b744e785889edf19547b749d7898a275a828c5251f3d275e4eb8a6905ba2a2c6498a5500b20e9c53d49d78b1244742a9854b1396275c3478dcf20a119b6838866d2461437e1a18f1ca0f3141c871505ba3ce2ee281dc65310c93a0683488230ffa3a048f58ff69dcb19548a44e81a0d2475c4118d192599158e2b191c49cb716dc7404d3d899e4f82691d31f232530b63268c2c8bbb16cc2ee4cbf8a924c0a301c6031a79136e09884da938319044e04cad81a232fa014c3a3005131ae91a8e5a87ab49541ea4c3983c240ea616c0e32759298e0b18d2292d3190496148db822a236a3dcc555266d0ff612b9052879f0cec19e8a62878b0c8472742dda0b625a41e781a320d220a437788230f161df434483c5073e30b43208c6b097e1ee4a4c906307fa41c455781271552152416e47b98c9e3e74ace87fd14f6095c9d585c50f7230e45d64c6ba0b630b432083c5079e25a40d1906910521bbc411878b0efa20941cf8ee5195a526483183fd1ce2049c5638abd05bb0b747fb829f09fe31aa656c64f1f3a56743fe8a8104ae17143dc934f18730fe409382dd23ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x882199c0db2a9e28e2110d05f04c9036e4da82b5068654f4aa7839906f620f419986d112b6036c4b983d10eea088423d80e481b74c4c1cc834306f6036caa789b5056a0ccc4ad857108ce41cc0a592e106de0df400a92e307aa5574a9d952b02aa530479b43d5936a0ad4aa7834306660e6415b846720e60dec98980db12b615c41be836f02364b843ba83d5210a3d9a199c37b0665256e1cc834308ce41cc1bd814b25c2553c6ee8d210a8243244b9877488cf26d434f846706f63a0c4b9801508ed255e09c888890cb4fdc43244678b5e1a7c86f43338d96119c199822116052196566825116611fbe32191ca8ef71a6ca1d47138c8a520a29bc6530da6474c237853687d71b249d9907086fb1a7436c837d07d63fd235fc6c128764012305c55b017d0f169f8945510850ee62d386170d36509c98780e3062610b49af43278caa30a2112c24905b9080e19082752816504a05fc203179a089460983b9017e1b643268f9a817f0ee41018bcd044a304c1938c15182e4d9c2aa80bf1602188caa4914d239a53640318dcf1c0502fe1938c1520d220847c186552162080c5e686451f0a475c99b8315017e30421dcca2315360ee45808251078a300a1dcc327144642c41018bcd0c161b6436d8c1718220ee46af460b844a304c32882031faa2f32101c327182a195430583ad16aa0eac5cc834325b22c0419186452336080ca3f880f0ed23da4167829f03620e3c1ce8a228c170eb45aa83ab173243444e68b00844b08945cc833d064e30540db8a9a844b08945e68327182a2a6c41783ad160227345aa42259536095c2dc8327182a08943f7862104ea1afc5aa43d9931e3252193c60b179a0c9c65083d88c17182c1d58b988c17182c1d68b548c170d0c96c83d8864f0c9c11243db8c92520a1ecca9b16020c9c60986490c16194c68c880f29050ef668c83da864f0c9c1dcc64318050c9e3bd8617182e0c9c9a18810864f182c32983b90ef62a6c30b8c171e322c043288ffb077617e41ad85a70bbe256c4ab866b062a0c9418d8327179a0e7c97a81eb092e1c4c82283d9207e0ef42119061049232f495583628ef7169c3bd8b010ca255242ea83b912ba406a3bdca9b0772191434f860b0ca60c841288f19182e32045e683ab17320d0c60183c514460e743bd8837938e3e3a3bdc54f1fc630421dcc60b0ca6256c4ab8b55106e2c043228a9b06420944a0987810ef61e143b68f83059e1a5436a86c9077207ac24b848d0af203bc7d1483796aa20dc30b8c170e92208c3be9389106e185c0028c16906f19445aa85a70c164d6c2ea95490492414c60b869b28c6415a305c60b182e20dc58088651926304a432c83716021934279829f181e1a7c4328a9b04e20944190891f2a2a1d643b54c0f906e2c045aa8c0f10461df4a098a9a981f182c60b874916a920de1188b99106e0ed45aa48378c16305c41b823117324dbc60782491015303e4ae901b10852836468931a906f0894305c60b160208c45cc83ab19422f32305ca9b0c16304c4a1829f106d250e12b891f0ed63f943ff942d0ce64bea41bca9b0c16304c2d7863d180649142a5854f181e3aec60847558c9e539c388cdd110c9182e6aa935e844b305c54d8c130b2e18941ad906910521bbc11286530caa30542d7869f0c1a182c1388fbb22fa193c580832104a6422a112c64112b6255c97a866b03d6125c07d82f9064a1c4c1ec94990779042627684f51c1d00a628d81090e22507426780292002186c366875518da348c5c99245214d00a6267871109a60424aa3851b283a328c26886830cfe19ec11280291f5a0fc465990f302b205b45c98fad106e250c12482e71ba244e43298e1104ae4ed24a1c8370ad6250c7018641076e346c1fc8d071419250e4a1924d1b761ddca4488690a02361c71d936299670dfc9274cad888200424a1cd9d1d4235147128eb301f6023c0f182f91b6201bc24a9444844b250c879816d283a146c38881f9044a13a24a1d41d02121c4428d84cf0d0619ec1bf8d27195a1b345318c6d1f5a0fc499f41098e22146ca0e8ca3099e19ec4a1837f1a4e1b0c72986cb14c6493c2748cad267e07f40844cad84ce0cc42b58e031dfa3aac66e8e3e928732b433f8943285e32cc267867f2002186c36593591f3e45f2659c7110a3650740fc8a63044b0cc4267856b07f208946698f7b196638fe9d6942099a74ef426793b504ae17147e288031c7e4fb2659ccd308963c3a112d3bd044a32ca656cca3283a1c4428d8653195a3ac434190010d9a13a42078e5b11113ac66598e119c223ac41d68b529d63191c1d68b590de22d52708cbcb179a2f4432386f0996738445ad4cad886e43cc0b684d1284a1c4428d941d099e15ac40383b70bf24c84a038eb1196610dc879941d0a361344a1287110d064b6465650f38a36134c5319516995b05b413393d519593ac649993b49967112c21f857d19e532b6758844b087e32ca388c4cf21d619ec36b82191efe19fc87984a9195a1c446e8863ca8432a4c1908af8844b33742e288030ffe1e8c1128bcb1ce22f3a112d2d7044a0f0aa0ecca30a36062e268867b0cfe180c30b942709a61a0c35e84e90d96062c6ed4ca38136027489580d7099e43cc8758ca3248250643669001003d506e0818fa6a7c72f5c92dc3ab17453b76420919127c6) (ReplayFast.packedGroup 6 0x33406780d10b0239344478d47020632ec01f8069020e3afc2be8ed1092e304407388150e0640fc37b8c6522ae0c2418d874d0aba44ec2118ecb0bbe174422d862083fb160472681071d7e033406780d1111e351c0818cbb092e30441f1848503fa15b438186ff207e1e943f9855708e107f62428c1108e61f0c37b832122ad020676984971822020476681fd1a8e30547268103020e32ec75f803f01da3b3c2428c6301520c5c87440ed820632ec0838ebf0aca125c60880e701da131c3e6870117922052076c1071d7e040c65d84971822034424586311d963af494f80ed09af1e643b140ed857e0bd41f3806f0546469411480191d1e243426b8c6d01da07940f48e2702363782636d03f0dee107c63284f522d6053c6f04c158aca023c03784971822039c0ef8c6d00f6411438687cb170a41242638cbb090a122c0828ecf1d963afc02b8ed508be3052636cc6d1976041417c8ebe994718c47674c6d8aca125c60880e7170a1f3c26384851d9e18c462345659dae199c75f8105020e01bc32e85649733149494f4b8598221e6637b91588acb39340478c1100f61bcc5c241fd81023b3476981011d7e15940fe86eb8cce3b5a0fececf01fa32ec769867703fa3b2a33bcdd50f9a1f048b241fd9d9e03fc72681df02023afc07e8cbb0cee3af417a81fd0dd519de02e8ecf020203f465d867706120b5c86585d112090c2665d8cb106123a3a33bc6f30f6207f485d456581fe39340ef81011d7e01bc24b80e70aca1bdc98386018cce19da2b2c0ff1c9a077c0808ebf00de125c07386671dae18c475e93070c0240fc2b2460181fe393407e8cbb18220024909456582023afc3338ed701fa32ec40f81fd8bbe5792040ced30aca07f476786011a8e04040408ebe8c033b4c2b281fd1d9e180465d81051d7e0bec17a867797323b5a300c1fd1d9e020475f810703fa3b3c24b8c1101ce034472687990df21bf43a287d3098e122c7cf8ecb0cba36f48c78ed70c023b4429f8677034e389a3cccc1122b107f624b8c110f321f3c3e686f70f8207f475f8101020a2e146a341fd85f607f2632d4ff22ad07f676a8ed703fa459476547999822039c26384850902351c76581011d7e0bec63245659da600346a380fd020203fc65d8ebf0aca199c0408ed71daa3b3c0fe8dd51d95159665d8e4d1822039c03487cf0f961bdc03d800300fd02063338ed72c123b52006ced3092e304407380d1011e00346f0806b03d21efc38a87cb0f32131c24584851d963b3c7cf85250aca13bc8c78ed0801b023c769849701ce034406780c9001a3934081964319763afc03481230101319676b81fd1da9020601f8c1101ce1bcc3e58081098e199ca7f848b1dae07f47654c63997601a404784971822039c24284c702461f2a006c08f1da6125c63187a500f600346328ecf090a11ca632c069197602247dd4c639822039c37987cb098e122c2428ecb1d9e3eec229902119753046068843718223b44222843f1d96444c7664c5d9b3e31466018ece98233b546088437077630440688ed718a2463c7654c51888e32ec0828c178cce3afa608c43701ce4d74766810501fa040c037849508723afc6a38e4d1d963b540478c110e02214476b82fb187d21460828ebf00de12540818e4d01fa351c60886ff0f4a1d7c3808057182e31444288ece98a3041475f81031c9a03f46a3808f01ce18c475e82f5187f1c340ed8c2982be378260bc4851d9e30561f38631082a3af42e891a51d1d304602b8c13090a3b3c1f38c1116a9304e63f81691b3d304620a8d250ba23a3a607d0cb1d79300e0d181a71c4e04546984c01a64e389a5e6d22717930afc5ccc6311d792e168ac8cba96ab137c6cf4b338be6518a079c73f01e6161c192820696031aec7834acf8d3a537a525c64f07460bc486080af21c5288e13383311d45261e128831f0d8e203c40b87690efa1e8c167942d06b2421c1a084f692e71e6ca5c43d78d361af2154c2a907ae52f44c38bc907360ac43278973160216a40678531aa6e3f2a154cacf055230041eb8a4b16660c7c1288e4f187d0f5e5aa8c5d07ae152c61f43d7930e2f241eb86450c82288c59943d7930e2f241ce82a918020eb45c28343072206045aa8c5d10661f849fa83d70a612d564c38bc90552300406e83ad1709288e9f88c648e170654385498785520eac60043d78abe3142154ca23130e2f24154839f0c9e0ac44b38707095657947d08fca8553085c5118b550656261c5e482a9073e4c141eb86cb05d2417c9f8826a96ab261c5e48a231607193c96c82b10d024d5a580c65105624c7a4c3c987076a2e12511ca2314962ccc4c38b85187e028c5678a9b8c8a504c12887810eda45da511ce13166630fc3259215130e2e143738fe528262b3a4c3c9870db6288c10b837b0742036c09a81cf1f1644a47b34987930e318c25f8c3e930f261c511cc3f0c86036c5e494bd247a092488f8c63144609cc8ae4a23a97a25ce6329245159d2576128891e92b72b1425f8aac907b03c48124775a27e371a234c3ad14cd119e234893287ab2ac41288b1686fb480c79980a91ad10dbe0499142866714942b54221834e35a210dc21b01c9036e06d89b5056e553c11082dd278e0992110c9b5056e119c06d83330b521934aa7931305ba4644110819f1dba4faa110c399042e)) (q (ReplayFast.packedGroup 6 0x3f4a003c04900020a947268003019a03f46a38007034e06b47138d9f0242067c0b4896a8093000476582a51c9a077460880e70346012471380a9020a03f475f8d470096122c89087050e8a0f441e082f9126208145e58faf0b0e125476884571d9902a60d180011d960a9472681dd182232ec022915100cb55bc6a3810107823afa024c1a300023b2c00182a51c9a0774340867d0d06039c0678049197601a4a7991510dee351c0808423015a3afc6ba92951d7a3b3c24993068093068c003c0011d960a9472681dd01ce041407e8ebf1a8e448438287450a5500061528e4d1822039c0328cbb020a03f475f8d4700023b443e4845d1d9a01bc24a8007009205a46cf81cd008e07f405284330dfd01261528e4d00ca32ec07e8d4700023b44003845d020a304475f8e4d07a2431a003c1ad16a900060328cbb01fa351c0828ebf00060a9472681dd1822039c06685870092068c0d381551c4e3b3c0fe95a9092602a41c2838d0002001c6468ebc8093019465d80fd1a8e0a9472681dd1bca1d1c3e980f300920f941f38ecd1d9e12146bc40f3854a39340ee8de50e821c042c38065197603f46a381051d7e039c8b880a7058612141f38ece809303f46a380030cfa1a0c0648049008e3a3c6cf811722a90196152807901e601940be4155835a11ca088c4f1104d01961528e4d01e637840ed807900d2000c07387c91d9a12540c4810100ba3afc08886f7260e3af41218155012a02447678e2702420192088c07900060c240888239236d055603c82a51c9a1f24766818902023afc24a80f31bc2076c03483c1241e1cfc18d92f881e701e403482a51c9a000c60880e7019a04740a6834501e6367c0bf80410f9201fc76686f3092a062408080651d7e3b3c04a920e81e7000c066811d029a0d141a182a51c9a055494b8ed11d9e025424980f303463d6c86d40f383ba449c6f280f30e863afc5c281011a8d0a961528ecb0192034406788931d7e03344478d47020632ec001867d0d0630448ac86f30ebe0e1c2428ecf07ce415471382c3107606a46cf811700c200ec4a882431d1e469475e42c38006033c06482bb058a0afc7478ebd0472018c45382b8854b032406880cf11263afc066888f1a8e040c65d80030cfa1a0c60880e709160a947139151244e06a415d82c51b3e3a3c08b805f12a2440c1ee85b925d10a9606680cf01a2223c6a3848b0192224c75f81031976304491381fd80061a0433e8683019e0aec15f8d751d79044665d8c1122b2020c6a381012a01020665d803f1d7e023c0018c1101ce22b4a7f8cb1047246ea001c0811d9a12541528d4703fa3b440888cbb01fe39340808ebf18220b0c9098083000603ce03481dd241e03ca161c2a51a8e07f476880ff1c9a161c0808ebf01ce1be43a282c28103020476580d107ca135e21683a988a23b52040c1fd1da2044465d82a51a8e03fc726858702023afc04083f9084653cc37e87d30cce375476b8ecf07da3eec89785f708d90a9626b8ecb054a03240688081019e0ea472688931d7e044465d8c1122b2489c37982bf0f4a3af43338ed70c62459476744d7854a03240688081019e0ea472688931d7e044465d83879822489c15d82c5057e3a3c75e80632196174476a42a58192034404080cf075239344498ebf0dd602042428ecf09163b2c1f390551c4e032406880cf075239344498ebf022232ec60886311d7a0bd415f838709ae0a921d4c111197600fc0fe8ed1010230442c392130dea1be437e87010e8a1f4c7a18e270aca3b2c3b1848507511d8e60880e7019a31fc05384c71b3e124c6284565822232ec0fe8ed1007e304490986fd0fa61bd438085870102033424591211baa31fc62e44739806367a088c1111d9a041475f86671dae3b5422c83ba822303f46a3808f020639340828ebf03fa3b4404080e708e63b2c2b284851d9e0f9c87890550a4a389c0d381d90f561e0c0c38d9f02221d8a3d5c49500de161c393872d018e1cfc18e82048acb12540818e4d01fa351c0fe8ed1010230446bc87cf0f9a40fc3e0870118fe367c2b28009083e1e66278876382a237822b2c0fd1a8e040c7268c7f1b3e039c06680a70aca068c0d385250abb327c71344738206393407e8d471822122c0258d790f9e1eac96f41fd810207f476684731a8e15743cc8ecb09161d8a3ccc55d08ba041475f81fd1d9a199c76b88511da91d8e0818e4d092a304407390a90aee131c3e687011825157623981fd1d9a0204068818921de39320c4cd47197600fc24a8c1101ce2e1438187310e861f0c3e791590de615747658189098e3d0c24286019c4e0ea68868ece8313023c24a806f01ce15dc7ec85250aca1214767853d1c4e069c0ec81ff03120ea43df456581ce033463f80a722da31722aed1590dea1ea401f848b25bd11ce0fe8c1101ce03f465d84231d9611cc03f804116a911ce37981fd01fe108c7658e4d02023afc766849500de304476a845b08670f0490783d11259108e07f8e4d02023afc07e8cbb1d9a12540378c1101ce011403f86f30dee1e943338ed703ba583c8b28ca31d7907f604080d103fa3b5218dc577215107f622a9341225902060688ed3010215f476881fd1d9a3b5422a83bb0866264c7e441fd9da612fc0fe8ecf019a033c06885811c9a223c6a381071d7e0c6c15f86008637) (q (ReplayFast.packedGroup 6 0x31c768843f0f32044e05f845f1da901860638ed107ca044c65d845302a2378408b8061017d044e15c8d4702260f9400384851d9e129c26b4007818e3b4422591590dfa1f4c37c874501d204d40418577098e125c24c84931da63b5c7679327013a2f347138ebf1e86001c726411382260ae46a3411387ca0ea40898de1022a389c0f0810b018e3b440418577022e050481a8fcd0e861be47a18e4d02c632ec22591588573000409a889a854b04d4041857702aa53cc8568a02831303a48ac81890df23b4c3a2894c840f0784390872d0f7e40b41d991ee840b114c89241fda2b203a48a741e58e7e0c6410341b58f621c8420f80170281062607c91590dea1be4380874523ee3d0c30041558002122c083c89b1a8d020e09380c71da2020c0aa8ecd0312378403081e5197603d408383e503fa04d40be8a2503f2045c28487d70fb61c8437c8ce922b249b47f381b4822f13bc08b41fd82aa3b3408383e5018e3b44041857d022f448c769410783ca32ec0638ed1010605547668ecb12d6045ca7986fd0fa6375408341e5810600042854061800211142258ecb197601840454189818e3b440c4844b02a232ea0c4c0c71da2020c0aa8ecd03ca3b4c2be81351f7606220f2d12512d63f5a0c4cecf1da6471c60c9361123505560638ed1087e020c05f84ed09e23b4c6f08137025e04d40a781f7226e39342c389630ad625ac267874f235a30842b984b11309020e0638ed11daa0554765896b03123b3423287990105062622c8cbb29e61bf43e981171baa3e7c7674083818e05544b58ecb1daa10dc76880831d9a116465d94f30df21f6c08b8508810705547658437018e3b4420b913b08ca1edc3ed85090b0e020a0aaced5086e031c768800109ba102422f845119763b340608d472252226a060d1590df21bf43a287d3018213b42788ed31bc2053c72685871e8635e4713848520aa3b3a060d1590df21f6c3798721014a142476785870afa3934769814f20aa03046f04123881a453208bc5870afa39347ef8ed2818f146406341079f763b3a063c4df1d96031c76681691f7632ec080cecf01e7111c02280eda9e612041f092da818f137c765800108720f7c09a8169113632ec6a3804529e6122c96d40a588860292060cce91c4d029686c91588107058c72640818cb23b5a032c30d09564382024d22b165100360ad8de0800f126424b8ed711d23b4a001c48b1a3900060038d4701fa32ec0808ebf00023b4c0068e4d03be160460880e700923af400182bb05ae32c4194404980d2077c2c0849722f24c1c3a286f7040e0c940414003800e351c07e8cbb00d2040475f80011da6003472681df0b02125c00186810cfa1a0c07380cf1aea389c0489022800f0004769800d1c9a077c2c084971822039c02484c70fa21d1410080651b3e00347268007019a068c0d3855c8093122c0248eca80cb0004769800d1c9a160424b8c1101ce011c0d680a91d960124a5780a68093001c068848500c900360008ed30006034406680cf111e041c6a38ebf001a367c024873101020aec15f81fd1d7a389c0f28243057206a408791048103012438180cd019e03444478d47020632ec00391670ada3b2c032d29f1d9d012606680cf01a2223c6a38103170a32ea006c0cd019e03444478d47020632ec01f8107000e000476980030cfa1a0c60880c9022e319c71381e5001a012411c895107ba0194a80826b04ca16e42e882bb1d96122c8b387090805019606680cf01a2223c6a3808f020632ec01f81071d7e0004769849718220be4b274049819a033c068888f1a8e023c0818cbb007e041c75f80011da6125c6088cb11d1e455cb2782c50dea0bec17a87011dae3af42b68ca2801b041c75f80cd019e03444478d47020632ec608805f00c232c47478ecb22ae0b148499166800f000429291c3000e068c0008ed3092e000c0668121033a0e340f58ebd001a351c07e810101fe32ec75f8e4d22f216041e0874525f10036001800703460484066819d071a3af40008ed303d6125c073800d1d7e041465d8069170a583a006c003000e068c09080cd033a0e3475e8093188e000476981eb01ce0c5415f800d1976040c7268581009258ea006c0011da6125c00186810cfa1a0c60880e700f201a401f964f243e1d346588ecf09160d84765400780023b4c24b8c1101ce001c6a380651c9a040c0838cbb1d7e00342be8ed10102056c6f080a5232a030471340a5807e01a404787310e4e1bdc38280c722ae0c5c05240c1820e3afc0818cbb182207f441d4081800207ac769400d80ca393408180071a8e00047698081018200346318ecd01da3b3a040c0e7182200047698497000e351c0328e4d0206041c75f80a91d960be404040a9891652bc890406580023b4c0ef8581000e351c07382010093000476981df0b02023c24b8c1101ce1cfc3a387d3098e1b4c2428ed71d9e18c4623800d0f7e01bc766400780023b4c24b8c1101ce03f408080ff19763afc72680690b020f441e082f91cea1cfc219812322e62512000cc11054a39340ee80011d96001c65d94f3008a1bd4380804922420192024d0db0092351c00180011d96001c2118cbb29e61bcc3d285251fa63b3c1f68b1b12d501260008ecb054a001c65d94f30de61e940248e4d000603340d381551c4e3b3c090819f0a4a) (ReplayFast.packedGroup 6 0x44e0088ecb29e61be43a2849500de042c0068e4d01f202740038d9f0002020c07282f302261c3c7134113812207640d2883c8217003472680f900023b4c0ef858101d208040d180b3004a11fc008800723cd03a60088ecb014e1d0c37b94f3197603a43bc8ecc81d3004476587430dee53cc65d903f1da6030489d40bd80223b2c21b84391f763b32006c0a7001a3b347dd84551da90036053800d092a029c07480111d9602f465d94f30de61c8437b80f500d200041fd8ed30b1a15c424f8e2705e602440f0904481d3001c6cf810d001902f60b780a68023029c0038d9f017a351c0c48ecd00ca03bc0d681a91c9a389c0b78cbb26ba0044379815b1bc232241088ed2817b029c28c80012436017405983e719ce00b40038d9f017a32ec02081a3014e0624766809d088203d403f86f30dea1ec480c812b0216005c086810f0076207c6f08e272a92177c0f9814d0d6a3a2410a86dc817b017400080a708ba022a053c007058603a46a380a700a2000405981171da63b4476684ed014e001c6cf80bd1c4e043c0d181151d960a9408940a7822e3b4c23780a6822f14e407bc00709c502f60748d47000202f476980f703464c9c01080b281ef3b4405e8ed3095214f494f8ecb000e367c07b8de1021a476c38b87b10fea045a07bc0bd1da603a46a385e12a4a03a46a38051017a3b4c29e81a1023607d404e92af218a21ca05ec0e91a8e3b4423780071b3e15f405381190282070472681df017a03e41008743206a1f644258de103e6046c152814f013a000407b80e4828303a46a3846f2212029a08cc0e91a8e11bc05381a32211029e65d80f5014d03de1798051255e00ec15d82ab04524dbc75e82a329ae03da05ec57f07ba0f9c1f68ecb1d9a10ec27680bc81d303a40ea8e4c81d3001c6cf80e91c4e06a403240e988de05040aa8ed30a7a32ec76881191d9a110c25480e9000e367c03281a3036617847db82b91bc10466237814102aa3b4c65d83ed06da04620a0c1e305823b2c2538ed1000e367c032848b0352389c0ab8de102824a54769414181de125c277814085830004aef41e39da23b3421f81e2857f212c7e7882a83c73b3476880071b3e019407781a3035206cc71381571bc20ae488b8ed30afa078a15cc57703c63b4c29e9327006e33020f1c4f1092a32243e587d7098e2c3428641d5800e367c0c2c1ad00c9055665d80e9014f3b4476780071b3e32ec020844b00fe1bcc37c87b10fb6053c0538ecb10560b0c766414f8afa3b3c2538ecd09da1422053c0071fee4a7a032c1e302aa018c0ea8cbb00ca3afc05395011db20aec17240a780ca3afc0ea8cbb03c6055403180071b3e029c0878e27021a37842e8814f10760aec15f8c0e829f32ec0318099086e4d7422583e51da210c481b84d9127901960ea81e3030a0aec032843726ba0f94864842c80cb075465d81e302aa018c0038d9f014e043c7138099021a3784005810b01de011c00081fd22b2121437b8ecf07ce230c82a82371da63af424b814f1c9a019476b81eb06dd07560f18155000243fc76a41559daa05540f180011f4d05560aa82c1030b32ec0038d9f014e04346f0810f1c4e078c04f883b086e4d7422583e51da210c4216903702b61a7c86490bf1b220e8c0ea40a7800e367c02380a71da2061415282b919761c648ac42e5857e427475e42c18576027c000815524120b0215cc1e30002577c15c42c39fee3e7a15cc1e3014e3b440c282a5000e367c0238ecd02561c5c38f872d0fbe0ae476984ed0afa142215cc3e7000e367c82a90f11c4e14943c1930b1c990a9621f836d1d99061607780071b3e011c767848525e1029e07780071b3e011c0538cbb030a3b3c81e91f6830b029c65d81e301de001c6cf8047013e062476687191959029e07780071b3e05bc726815f1bc20a9476780a7008e42aa053c0ef0aee160476985711c4e12fc0038d9f008e061405342a5890a13da0f1c0071b3e011c7659151224232ec381871b054a111476881e302550a9676580070006367a0f1c0071b3e04346144003a2421c0c38d80ef23b6005c0014119a2b23e7c82a85250232389a0c4c44f1f75058e1f284d916361a120aaccbb1d1e3afc65894ca829f001c6cf81ad0b0206220a0c08f000e367c000810d03d21ed4a9782f30e460b943808c7f1c9904660038d9f0352043c379872d03c6061a08bcf9f1d9903de1868ebf01ee14aa08ac82b2902476a083cde1018f04341fd40c189da13d46148ed08107001c6cf81f703e207d46f08e4d1c4e06946844061812a124c2408fa2800f020c063806101823b340038de112d6053c2ca81f7200d001e0838cbb000e030476680611d960a9424c91611dad041e00380c11d9a04540608ecd0106031c0b18595095a44d2003c13b01823b3403080c70106001c0838cbb09c219ec3418595095a0fc408ac4591da9041e063807902f9001e0308ecb026a00040aa81631976001c08340c180c23b2c0638ed1026a020c2bb843b09c204640608de109e241ec3eb87b10e4232243f98ce91da6300476740c181060184063896b1d963b4421d81350aee00040a793611c9a389c0a88cbb008a03c403f86f90e8a3d0c083406180c204d400080c1006e0f9c767918d1a8e121400381151975030676681151976031c768843f057203046a341159d9a)))) (q (q (ReplayFast.packedGroup 6 0x10dc0038d9f002232ec020800d01da3b3a005c00d1d9e002c7658011197653cc33b86f30dea15dc3d280bd1fa61564769400b802232ec000800b1c9a0f94216942501c612442568ed71da6013c768844b0afa025c333821721023afa027c00107ca013c2169425001639340ad8001095a3b4c76b84911bc202040328c16810307a40088cbb01ea3b5c034800d1d9e02540038d9f1d7a0dbc18086f70e1a53d43e0855f097a11d2032c001095a3b4c6f081e9002232ec07a8ed700d20034767809500ca1bdcb104065800212b47698de103d2004465d80f5000e367c020806929ea0c1c25e90c9002a0aec8278d46809f000476a80111976403405f85fb0be2112c0b18ed0802300041608011000e13a2008c00b02de3932000c0650002002c726800703de004494884e280233b340328ed10002002c726804f02ae32ec22180071b3e010407a807f0de61bd438087a500223b2c0a480810016393400081ef1d9a003476780071b3e473c2428e27212245b204bc00b1c9a003476780071b3e010407a867700fe3b2c37e87d3098e1214040d0f51a8d01960058e4d02b60002027c00b1c9a00040ad804f1976068c04080651a8e01740088eca8103013c65d8ecd1da2110c07b8001023e001c6cf80410346002c726800d1d9e3b341f1806f012a01946a380970382389c08780f5002201fc76586f307d21b7c114803a809f002c726815700033b340058e4d1bc2013c00084f102de3b42000c001001a3b3c76683e3093602046f0800729f2367a040cd9b0e45013e65d800126ba001c6cf8041001a3b3c76683e3093603d409e807e8023003408040019bc2001c6cf810d001a3b3c76683e300de002c7268095000212142408d471d96017487a921b1b0a068c71381e1002203d407d8cbb1d7e05bc16982db1da23af474784f11fa208b488a401183c2001c6cf810d1d9a002c726800d1d9e004439190350e5e09ec0c382f30a5a3b4c0f8888f09623b5c17d83011d7e0b4c75e401183c2001c6cf800d1d9e3b3424d806f0016393404a952f09e23b440b78cbb26ba010403f82070de5002e0038d9f0002002c0ef81d501f216046a380c11d9646340d182010e8640d40278ecd0022041a027c00b0b0203e40ea8d4701823b2c000918d0346017405a804f012e15540fc800d000e367c1f28415238e1bec0408de12156010496a40818342046c45383cd1cf64e4a008cecd01024d7421f80108103003476783e30dee40fc07c80071b3e036404094f51975030602781d51a8e002c2c0800d1d9e19dc96a404f8016160407c800d1d9e12740038d9f086e0304765804f07c2120470d40c181820ea476640c1886e07546a3800b03be0034767800107c60304765810b1da213b406c87b70e8a044c6f240c1801a3b3c1f1800b0b0203e424e84810cee131c65d87cf010240fc06c4083890e267a040c0c1001500460af8ed080170034767849300223b4c04080e51dae07740088ed11da600347678095000e367c000800b197601040789213022a1be4623874512de161c041400b81ca3b5c0088ed303f2001c00080f90016045c623811912dd002e769800d1d9e01ac005806f1bc23b341028ecb090203a208cc1f702f1045e0088ed1000207546a38051022e068c059411783ba003476780950f7e1cfc6f240e581ca07546a3411580d20452072c0111da6020418381dd001a3b3c04a80071b3e039465d8069008203c408ac733242503960728ecb060e00447688ed3040a3b3403781dd001a3b3c04a800101f2161c812811383464632074c00d1d9e0f840038d9f009e10043d387ad0f4a1c74238812b0a4a068c0d293611c4d03960088007296902067688437088a10fc76591251d990046769801101d202040ea935d251e351a040c0071b3e3b4c0898cbb008203c403f86f30e5a1c840068ecf00223b3424d806f012a07546a380e51bc204340ed813f0f7e02040fa8e27076643f2072ced303aa351c0088ecd000e367c0898cbb008203c403f86f303ee0774040c097001a3b3c24d83e30f621084037809500021efc17980e509620202089c11301d20004ad04113801a3b3c0088ecd09360f8c765811702261bd408a842100de0254a7980f9197630fc2ef82f30cb223ac76b41179d96003476780111d9a126c0038d9f0aee03e42408677098e32ec3e687d10e021d1463f8d472212068c0af8d091bc104560068ecf00223b3424d87b3207e1f3c089857701f212042634113801a3b3c05ec7c1017903a608580e902163b2c0068ecf0aee19dc65d84611da9042e22d8ed481d33b2c0068ecf1daa118465d94f30de61e9405ec3331fa500460068ecf0f923b2c1f084930902004422b8cbb027a53ca053cee10ad50046256842d07de001c3e484e6801b001c6cf800d1c9a00440c28d468023003472680111d9603e40538491094e12a42558ecd1da603a476b81df0b0208040d19109197619546e440a78216003472680a7000e367c05e81131d9a3e7c7dd92950a4a115c71388611975044e08580a7022632ec88492af074604542c591f0822b044c65d92af2212042c00680070ae21bea089c49500223b2c1ef806f021615540068e4d01f2001c6cf804f08de53cc6e486f30f621cb489d8697022615dc2c285711c4e024408781d9034a061c87e86df1ee2132c19e85a51039) (q (ReplayFast.packedGroup 6 0xd6c2ef86a7105a1e8c21b806109fe011403e845109d101f61ad8ccd1dee03d41b2827d1d85018621b806100cb147c9ea9231266101862ef8cd11e0e03d42ff827d1d89011652884ff274605da00cc6530c82117c2308459003236a477b902b009a05b40ae85031cba523c6f68043a15606bc373401980323bd4782815d09e237aa00cc5bb0f261edc7e68019008a057477d80431b4901166f88d83008713ac1a7881a803313c46d594c7106205b472f40118d4e208c3fe8e971d4617147c983830b460d6c0088caf02e611640ae8e9f002f3a6c2788dd88023177c24c80f51b9253cc74d86f30bfe40a485c8e8c801f003413383311c7e00440328625001e005c1c1835b003239040b2815902da36646ec8caf00861a3428184f10d4e3a6c41684510f460f0c9f28bf68087010421b94011f9a1be407a807e803300340078e3f14a241dc1e140179c7e099c1988e971cb229441e1879b0f3a1df441286a70ce24dcc1338e9709fe005c9ea8ff7277a500c3fc401784ce0864153400f80ca189421b861f0bbe004471f800d04ce0cc403e809700860e0c0078caf008a484c37986f50f6240a43d480171bb20d940a98e8d1b320c0c14080192a3e3a64228881f1d35005e21b92130dea1ea4379872128b256ec00b8e9b08a2101474c4045808a010474c8d9908a2054c74d81111bb1003e007825504b22972007c437008607e42ef84ff001e05dc1b280a124261be43a281dd04ce0182050c267197208ac0ee830305021d4c3a280619bca068c153400f801e039c07580f124ea31c2007c4370086054c2ef800f00c202846458cd7199a17e4add84f119721ca4395822b202e1eec8bd82808143177c909827d0de61c8405085f91e1a56ec6fb40a19bbe56ec76140618bbe17dc2ff8cd704fa3b22007c4370086054c2ef800f1916076c9ed8ccd08a2332c0ed806b03f210dc2ff842b1972161c24c830527aa018461c9173199e3e5c64b400f82a610dc2ef921304fa1bcc37a86f70e421ea400780b5014217fc6ef8ec12306101c3328982816b128cadd8dc91bd5028690986f50f521bcc3908f031bda4eeca2c400f8e4210dc034815308a202846f681db28b2003cb1040a18e421ec432985df20ca56ec6f7809d07ce46fc4a4404383f2177c27f82671d2e05f40bf8cc9008603c4909827d0de600043d885f90bfe3c0477b94050946108483284ed1b920f7477c8efd1dea027409b8fc709ba24f204bc1f909fe0d6c1c187f702fd01f603286250c3e177c71f833108be116403e8ef51dee0dac9578d5280fb0194312845f002213fc47e4065802238fc006826706623a8c77f8a5107060d6c032809700fa02d46fa80c102ce02846d640c184ce3bfc05a81f909fe05dc05ec135054d02d61b2815d1985028612a81f90bbe13fc09d810d106205dc391872900f2406480b80a1016a1a9c414875b04960a6c1818280816b177c34680b50c8a2c7205ac6c910261d7424c80f91b160a6a03ec35b1dfe099c75184ff14ba53a412c807d19aa059c0ae8dad1bea0434418872320322adc3469071014306bc095407d83f20d6c77f807901e2013c03e81771bea1bcc09381db0e42460c09f868d06824c9204bc3311c7e3bfc1c1835b04ce3a8c528800d078639843ce816502b205b44128dad1bea3354353804d021a1a340a18fcd0df2025c07a807c812f0cc471f800d04ce3a8c52883c30f3a2094353868d0103094458e406584ce3a8c03283c30f3a2094353868b29362cba032c35b1dfe019466a816702ba36b46fa883103b640d43a18081159653a43459071035e3792040ceff19aa059c6d6815d1bea099c7518251230a4abc6ae406583f23bfc1338ea309fe01e403480f1009e05dc6fa812703b6019413892211dce024c17f8081045a0944597868b27424c944148d1f0ce620044f74081959653a47b5868b0cae3e12032c07919861b94763404f86b60d94a238ec6802338fc19880111dfe3bec28c8624802338fc00686ab105a1e8c0088a5107860cc41c1835b009e1894788816b02c205cc6d68df519aa20c407890350e864ef483781af0b0a3422027c4370d5620b43d183c303ba20a4377875b10461da49de906f0cd6161424c830700ca4794027806d2a2a22d2027c0f9009d019607c88e311ce013e38a90250fa6256426340119c7e099c19892510a323a7a006c33104ce4fe4432925124aa4b4400680111a364fe41988e9707060d6c21b85df009e298457e88ef11da051c3ab879b101e0a7414c92d70cd603c418181dd0cb6588408a87510c11013e9fc83311d2e0e0c1ad84370bbe019454b8d19009e1d5c814829d0de603d4a7994f5261101962bb843700ca23044628d19077a1e6c663865d0cb6077407c8d95204a1f4c2a984c680cb147c74f857706b610dc2ef850f0fba405c027cd1912861d5c69d829880234fe4133886524a200342bb843725a22cc456689c3137e2ffc008934f106a2922008c6c91f1e4adc3d1875d0ee20bfc24c8cc7053a0b3c07a81dd107a028408a400d8662099c9fc88651d2e494421b838324aa4b4403286c90022013c3d1875d0ee21e145988acd18c2331c14e82cf06b212fc0fd800c80cb275c9ff404f90ca4b4468d4011952e49145ff400d808207f2005c3cf06a9001e3dc814528ad00060058001000e0ea476540078016) (ReplayFast.packedGroup 6 0xb0e1d188948583192c9ca42b98b66398a152c5a719c10a8e3278e0485434a8c2fa42958c9e0e2a149c64523710a062da8d2e84fb16bc313427ba6fa113212ed54304325044a0a85152651092e125806720862a6425f8a9e84970974533824b153e08ac54489d103f602fc1d58a7906863d34349855104f6191496c8a5284f71b24a3287a3216d097611583ad1511092e1158a8900ce3dfc234422b8456019c45e8aa3017e274412e8a9f0aa2092c8e2425d80ce095636c8f78849f4f1c20a424b8c862a62115c51b00cf2a940338249000a08044e2822b1512092c1d58a78849727345528067049200142cb4067954a2a64033822d8c860faa033caa5153208ac544957304020014452854b153a1a2440581e914f2019c529422b954a0b74124822b101629e2115caa505ba092406d905314cd08a630b83b910821944aaa422197ae0c8c58542158c863032108c39d071d081e1d0890a840b08041038b53042a27dc1088b5f000a41a441188250efa0812108d37b042a27dc10886d70c2e2d7432a8a67256e00b456a42158c86154c8eb87f916be211430b8b5d259612fc2aa90eb16b1081e5a98a67040e27dc108864323ae2d7c82193b68423153c86b8b58840f2d4c32185530ff21e6c10381270422475c5af4211a87a0de45a2888116b1081e5a986430aa61b9c7f282a106b108161249061166a0e74738835906a62d5c0938339032a0f2484f8394840308541008b5b0422309c1028c1f040e273c5cf42159836084461386890d4e20947388c08842308045ad821117a6411c60f8205897e3022100c215076a2e7c102878519f60802102c21117a60d6c2cb8c272486049c28d88bd24c23fdc05f911f184a19f45228c1f040a471210ac21117a60d6c2cb8f89184d084610883ad16b5084610a8f7f0421085610a8207184d084667d8c1f042a0d0c10888390fd208840fd8a2701ba09dc60d8181211e02fa110c7f90f364b5c55042118422307a10ac3ab173d08462a78c08840f0d0c3448207040a41c2103c343265621c460d854b1811081696c8ffc84034cac36441fd8b5206f4ac3890c83eb193c95441d392ae074a0f7c59f108a211c3fe8805254210e464140618d761a6c3268db500c107a6353882310521da437781e39ed2032c8cd41e184e240ea0ecc0e308fd0756322883883630754324825b06460b3c0d88359035a06cca5341b18f0a1df4364879b0362331a0eac25b0c921dac3b8876d1fca1e7c1ac8cc7035e1b220d2ceaf1e021764672418980ce0f120c3c96b26a6479a0b1c32104a241b4a164141971e056cad5413d9502050409e8bbe82830da40a08603178505060ad8140827b056c1b48163178604f4a1c9488830b190412b938d0b89058e0ad83fd1679056e1b4815b1786058c09386030a2e2efc7fb8a812a7e49120b1cba90c86056c5e183690c062efc540825706b21e0492287f1091217120adc15b02c62ea43219311026a48320b1c16326222ecc34686a7264a208c33987fd0efa0d641248ba92a7e00148f390cd177d058e3218ba882b72ea41b4812717661a3435388250c8639c45dc905b18d60fe420692111781055666486bb19a9053e12b8325053a051c3ab414984ae0c7c68c8ca882870ffc323825725da4a2a0a0cb3d027f4b4c002413d95022f0495e81b682770e0c000411f8caa50a2077ca331b0102a607780a88237153ca5b4119a48a2b0a08ac40d0229045e1db896b200d045630c914c8227185c1eb41118d921e8c1e181f91c0d043e06d8284821754dc8724107aa66175a080ce37044239b207cc68d247103de2d585da81db1b4c75540e990162842072c5530c961b9a06cc841213a49a2060c2930b7902d69498a4d04b629c2050d3d503f6294204bcdc7046101f61248e4e80cf16a40de826104c6561c23e803a80cb15546e740618b4e17548c790c2809f018c28b8414809b157c5f84045815e0bb2021cce5052a3c0200cc90119c900463228251256e032c7c7400f88a24032006c00d001e555c00c800d14a200441918325001e1904022804314a90116353868d14ad010e41188250ffa558c9f4896b1fee0fe40938689192219cc99240198032294400883250646003c320800d14ae010c4db93e880870c8c192864114aa153c33640118022003c0068c931a290046528800f0c82003434686a71f0a208c410882d09321ff43be87d50f46010c00881271926093c12e924304ae0f0c448888d26224c940fc80f903ba0c1c91886730cea0d048139173242e1ba42aa83df09f9010e006800f0c821a347c286530662189466e850509863d8c00cc51527a9004600686a7105a1e8c00786411f0a194c412843704ce0cc4008861f24aa3bfc6d68043070500463208f850932194c13385df002200641c1887f1dfe4a2403394c70a064f5200cc6a7105a1e8c3208f850ca6209421b80191dfe36b4021c04d008a05b40b9815d1cc23c446fa858701f2010a022cdad1dfe0d6c66a80f524da013c3798df5008a1c847b1883102e2398200cc35b14a2177c35388230c823e14412801900c201f404b80651d2a05da032c64100c9025e24c8437012e058494440978ca6531c668836501ea4784762407d882e1a7c353882d0f46208c3fe86411f0a194c13384ff0a06011423293d507f2485c2ce861506ca05fc10c858880c3))) (q (ReplayFast.packedGroup 6 0x40dc0bc404fa3e6063416b82e3038a02bc1e982d70d960234027821d0d3616bc1f9836112fd013e2ef8d8f1672138c1f3804e831b47cc365808d012e063c056c9450756050204bc0ad015e1c2c0c681910562395c04b83d304fa3a4a0c7c08d23e615c436581c1038a02bc1e7818f0d960a0423e83e70342118c35b8174879f02348f9845b0ae21b2c0e081c5015a02bc1d18ce7079e00e401b85b508fa0fb480481a108ba18c4230928f205e1884647845688c34d6435a954488bb420c04343cf811a47cc2b886cb015e063e22e8087031e373c85f847e831f02b41e7936f031e11ec3ba8fa088bb070405783a3055e0b4c319803b1f0e048434286ad0d3a1a6c3588f751b1a429a22dc0af05c6210c8e682af07ce1ad445d44578f2a092a226c1f90b3510ce04780930525108e4878421875a23c220bc2932962331a160c41704aa0b021ccc4210a690b06211888b086623bc047809308ae11341cc892923a21e3c3b687c7221e270c16088430c8a4baa22bc377089f154c4c4444d8ade105a219d4d9082d108e20b94d908462312218d10f277e1daa211c8ef082e01cc4e1809312851086265899c883f145c03044178802101e28d806081df0874203808f0126354431880ee880f02540478d76880b15442a78874880726243238189138510064dc84bf13110b061fc8095058226221fdc5f92a1108f62dc86a310fe08f41fd8405074649041fe93fd1ebe44442008d13080616e411e8285080a21fc1d1924107fa4ff48888f5f08020fec32383f912f204f42038bf9074e2df2203c3fb0b7208f4351840510fe0e8c92083fd27fa44447af84011a26510435388230ffa49f42ce82d124a51016649823d2aa60fec11e85b90976165a201c54f20f10fee64983fb047a497c57f44018e0e339c48687c487fb19fc26984cf09a20f4c64a82c300750fee43f828507e31a8c0fa423d90fe08f414283ef8b720fa6351800c847b0e8c9208e8081ab0e74267862f032a08f490c88a68137026c04e80d501ae48ea1f1d5850ca239eca56803a87bb0f4c13543d7a1420bc21e9c039079f193c2db83ce87a3026c1c543cf855e0e2a1e4c03b114e4f221d9d3c504d50e367a7844719f90e2e31b90590c7503060608018870b1a2c353882310521df440085e906a50e06031805508c9015e27480571a850dbe11a9380834b069489142799ba24a9c17441a5895a44bc30d8fb88103095c0404163900e4034676406187021b643628ff5034a095403085b90c3a0814261827880c30e2c12a81a502c61b6436086790cfa19ec3628ff51f560e3432a83f900c2156c8268b650c861bc20d2c1630caa0e2c43686d90d8a3fd41df836f0ba20ecc1c282750406000468292a703490ece8b7941b07a10e1636c86c506de18741d9824a86df0e2c12a83f902c60dbc36c86c50d8219e44368ff5070a256c950934710050ece436838b201a4cfa1d4d4eb0e250e365358b6d105e095c56c839f13810e2e36c92c8870b09d40008d051eea0e14367863682c71b64360867b02c613820c2c645061d058e650911f06de1b64362886d1fea058c30e826707f20e341c58b2f15c2297c19d818487170fe41d48a7307162b2a1d4c64507f209441d4930917010ea619d8fbf0b063aa20b1cca1223e1b64362886d1fea403431085d107522df45638c2102c62caa1d4c6d90d8a21b43108e1d0b721b644368ca106de3fd42618b09040a191419d8fbf097e0ea20b1c33b04a2058c75384431d510ea62a88f9b14690e365be8c5f16560e2e19d825b0f5d0e1e19092c0870b4a9c1e9436f8db21b0409387bc86db134c2688e7b00090dae100850727ae08021b4d06302790d961258321290d0ca652a8323151508aea338a5a8307418409e406194de01845bf860316f6491487d908925fd01860308b7b20162584002895f04920fac3218b6280c3190443f908925fe5104838400b897e002c1d5806080170ca40c1800b04560ed4a1c937f16cd08ae0c1800b06520e141d58b8b21462f820c1c22b0756060a115c1a30aa2130c11592450401018619481a306ca01840c1c4c3179501860c1869b0c2e1b64640926500c21af21b2c60306530d94194834f0aee3d9a1b2c34f0aa215dc61e942324020ed47c682a916d230dc4eb8f66869f15449aa4329801615444b08329272e1f944128d11022a0aa2194d355186d002e2a8947b2402211442387e3104a4e5c688800b186e258461e400b8aa24804a3d88450fc64e5c005860306370eac5ef400ba8f6211c2bb8603001630d20c1c55b0aee060c2618c0b28f64d9c1d58847181a002c5e54183865215dc691818306350ca62618a208307060c83386550986302a18dc4c318090a0e2d4801d263e5794298400b899e1ffc7f285df24c2528428d943d1c9619e44b58ff707f204bc950831b281a4de47b982831b7a11ec06f93570cc64814093947b0caa21147f483290c06081456f820300150ca69e593bd0ff10c6e31f85cd2796471218cc69b1ffd0c5e34791d4861339c40028fe527110c16aaa88ba86033f94412927906a508a61148dda85ff191c2a78d4880eb152c265855f259621143fe87e300ea4a8217ad3a705e90bee09b812f1a7a22dca34401b8d96006ca9d4189ab0a0622022c3a300890be66828b3285eb19248a242e5a50a4f8216dc40d1eed) (q (ReplayFast.packedGroup 6 0x1c78c92f5119653640e141a1a082063e48a818d897e04f20bfc78b23a2036c4914179811e024c164404f809e2334322808f012605e4411876904da0b32027c04f139a05e4411878b06c105e600386a70d1a24e2027c8f5000e023c0498179119a013c322894b062e1dac78482cc82f323d4003817912960c5c3c68361126a0624184893e82f3001c47a868f0122025443f86a7126a208c3c587e306c21c2c49f854b0a6a132c49c404f811e024c2184007809e0b0444f804f0582001c47a818d119a023c54d4007838e063c160818d009e02440478f7f128a15440d081bb024e06e40fc837f000e146c7fb817902fe15aca1a93610dda34ca0d0c18f0582013c0e38f7f128a154439d82c1031a013c0ea88cc809f06340278891031e063402781a111c2466439d87a1110106860e3804f031a3dfc1d688c8809f063c02781a103f207ec4589039038d0686191818f281e024404780930e6e1da40dc86c70595013e128818f0646023c04982930eda1e7c1e1876b1fca0d640d7804e831f001c0c7887b011e0b04437818d10c6024c14987670fc20b8a0c7c007011e0b04437818d10c6024c14987670f124744435876b1fca063c0e384cf124e049c92188672782441c2d48882831f001c43e8405000e0b04437818d009e218a0c6c18d031e0ddc04889a1012a06848f48990834306340c781a106ee26842a687e1255a25ea0c7c3770582072c49f83990736063a0e5c64f038e0b04048809503964dc41cd824312721e443f491e88397071c160839907363dfc0e543999c1a071a0d0c007031a068443e42e3812202548f488788343071c32786d7236a0b8a0c6c0070582063443783ad10ce2734171418d86ee024404a82c10342466439a87e10a66063439c8fe506ee001c02c82492732273447f41a1858206821bbc399058206841bb439986ee0e648cc83ab0e7a154425f933b122a06244c0439986ee001c25f887486ef193c0e3800705820244047837710de251436b91b5121e47443c8873b124e049c49a855303750dde32781c7000e0ddc1cd818926e225ec4d8864710fa154c0488095011e206436487c70e7a123c63d81ba86ef071c00383ab10d604f4048808f122a190c2a988390e7606ec093892685c7001c160886b075621ba121c2c106c1071e003888b089e071c1608953000e222c048808f01260b8c47782930ede1cec12142e3838e0b044a982e308060eac49442e385c61cf436442e3838e0b044a980071116024404782438376466409392711371071e1608953000e222c4d5854d009e23bc003888b0582254c048808f135615340e39199137206ec093906b0cfe13441d58c951251071e003888b0a9a024404a87350fc20e62003c007012a024417187670fc2071c12189aa838f0b040038953038e0eac2b1892885c7001c17188ef058210cc4a942e386ee1c2c00382e313550e5628888f685c70b8c3f080071312152c9564377800e24a400381c723a21e443f482e32a8626aa171c00701220254121d1e91339071e0038400809f023c0498394800f0b0482180070486013c1d68902809f013c1218377000e0b8c1d681c6872b191498641c78a92024404a81c711910b8e1d688fe800f001c17182b706861a740468395118e00dc6204395872a0174a0c439586ee15ac1718095011e0dfc6b18d670c621b4c6b542e3800e0ddc1bf8343073a0e5404a808f01263bac6a6953903823bbc0498d8905c626821bbc007011a0352121c1a11289071e0ea87e90a65001e0e383ab06ee1a74003804f012a023c04988cb07da0dfc6b18eeb03823e5473383710782090ca9a8ef887db024404a8093125638ac84f889904a238821bbc1cb07d9001e003837707db243c1da88f486ef001c0e5c3ab0845071e02788cd121e02440498376800f013c0e38f95000e12a40e543cf81261da414941cb9a1e4afa0e3c04f0122024c0e388cd06ee243a0e3c0070ae20eac210809101260dfc71440078126001c0e581c7121e10841bf8eee838f013c04981c701220eac1bbcfeb04db094444f41c7919a0eac46541c3827a156c48c41a1897e24d2003c1a1009e18c47ca8633000e070c0e3826d015a08746de8f6484db4f6410e826d1ec9071e0e3862b0da21ad435b83ec8387013c3188007011e35fc33383311ab502b634d9348800f001c1bb862b009e068419880ad011e0f3c2c086671a6a35740e18f46879f023c2be86671ab1001e319862b009e18c40d081c703821b4405685610b020f3c1f686b7000d0fb69579524879f1ad47454377834202b431583770c62023c2be85811afa34fc0e186d10d6a36021bbc04f015a18cc3158631038e070436885610b023a2c2be86b51d0d06860d086310342013c048808f0c5618cc0e58d331c7a15843338e308397013c0568581097e235449a808f0126105a0d0c091012638bc0e581a11c5a15f405641cb815a34a404880930b0215e470b83770395068604880930d7238a2027c1a1079e0254047804f01260ac46a743cfa12e013c3e293f112ce18b41ec4361a3a2243a027c1a1009e09f2171c55f132109f61d18d96809f013c0d0c0ad097e24d41d58914831b063449f818f875624720c6c7e101220254299404f809e47cc36580af032209f40de404f831a47cc2b881c1038a02bc027853f1b9e3ef434e86b10d5e) (ReplayFast.packedGroup 6 0x1dfa149c2610bb909e613c9585000a0984124906910461df49b485a70d3e406c136868484f3045483488230efa169c00282490d3e19344fa8fbb10aa18c41ac81272a824c0c1c5426d8d060ce493184e684870984818421180c600120c3c2630009018e12483010ed620440f182bb10820924042864d0c8a0fac1368063030e410412183430421061e2d4864d071613cc32985a904924f1c0c3884f081a439c1258385097a106c553406385761914124808504da427402f80632a5909b6420824907d609b484e93c7155109b62d4864d04920e2c0c393b5081a092a121c80b14ed021678c83010ca61dac0424007800e20f203dc00700f5087600387ec83ff001c3b941f1800e1b7a0f6c0070e29079600387be83ab35b409e41c787aa071c25e81cb84a2092a0e3c4bd1615021604284f28373095c12541b590162b9a0d4d28504f1027e590809f189e0c8c0088aba813f2c8432286c90f46331c0fc88190eda0c8c0d8825b147a48f463e82cf176e049c04f95d283434da48a384e2833f09441c3416f93fa0aa20afc5590abe2daa0aac6491a3504e65808f0a82031a9c411877d20c2050425f8ba681cf033c06888aa818f12fc62b40bba3362b0c407876912b902361cb8f68810b0a7c4ae4083a90a51e457a406b82aa3342029c39d26e1012e32281fb0119002606f814c80074a3c6b48003019a0344073810502063bfc05d8085010605a40a88053000e39b46ff81db00d63ce42c38d690096068c0808c9f1f7614947998493090a00243a0870d063a4c72004c7c10e0211c400491fa8097076c8b8804b22263c82041c003010a02ec0818e6d020a4a3c6b492031b66020c16c91810e061c6c0638cef1bfd031e6b48db323021c143a2815f1e72161c6f281df1e7a44947dd8f21088a0df205dcf2b000612540818e6d020a3bfc073928f010a031c79c8587087e092c05d81511bfe13c400981db036a079205dce6d0b0e3bfc6b48db301060b648c087050e8a0c9405d40c7800602140818e6d020a3bfc947815f1bfe076c04183c10271020e77f8d6900a70aec162925d213a3ab2001c007251e35a404590af2b42014c7568f211b66000c79e80831e56128406387030e86067c79c815f02de37fc6e98e6d05b2043427a80eb1a4a46040ff87b51dfe0aec1df82f3065d067e1ef843b057e34046ff81571cd9020e0018f3d0116014c01095a1251e06840d48f211b663ce46b4808302ae37fc42587230f8240646d88e3703da067c7dd85251e66121c1f0849d08e1020e7908db31e7235a473681df0afe020c79991e71f3d068604580531b665684012928f02de0b640d0842c8353022c01281b90859000e04580250006448c7954003a51e56840458021004a014c0018db31e4235a40d182d9035205bc0ab81f11c6e3ce46ff819f264e1494799848722463cac21d84f121a506e60d195a1251e06840018f2a818f40fc81a882b1e72057c0638dfe80075684790808b00a636cc9478d690872000a0d0c4911e4235a42538f3326d60f846f1912082f30f5c9e14139a51e05a46b49203190a36ca077cb791586080c593409588121e5a049d2bd06a5024634e9474811f0ce4108408daafa5292034c4f5017d013e03680690535001e003804f10460682027c04f0342001a027c04f0f16474400387e30efa02340488095122a023c465809306a64e64339833911e255cc48c81790b5200149a28261111246a410e91e9123a061c2068ee51225024e3c591d1009e001c124800502f2095c44c408f8f161da4003808f0126443c0e58f0902f1013e3f1877d0ed2024404a808f012606e402780ef04920d641a981270cea479c09c81cb059a090c4ba41398122025446a81c711b903be02781b9000e20943f1877d0ed2023c0498005054e507c077826d221e235403888dc81df0e7404691e7032a18bc09c8131114e36bc01d404f8372001c4128769011a023c049804f000a0a9c1ce81d5221e2354323956311ba06543178da7114e52ea027c3f9000e1df43b4808d0492018c1a99399067231e4149840b081a0a5402788d311ae1414077939f02ff0e7450e40ef8ba2103404a808f02fe35dc6bd8d691f7644cc07783671fe50a5647d81cb11910a4e47381cb130106e63be800705261c2c0dc82a685271df496c868306721a041aa8295264509b604880951302071c4d242438d8e14d2027c08f079e013a0eac769009e023c049829311cd072e047809328e5071e2a58534809f001c02781a18d4e1a24003417f812a023c0498d770c6235420bcd1d11245013e027817902fe001c14281a129b226c425f89808387092415341a182fe208c0d0877d03770f140dcc24928664b620d0c78b23a21df400388f11e124e620c7c2b1050505fe003828502fe239c464800510461df49c4417f8c8a001c14288230ed2023c04982cd049205fc0c787690c8a024c04782cd04921e2c8e88007050a1df415380050742241c49189812486065425f8127039e087c4d8418f800e00144d2417f800e20947388005130105e6003804f02f2324c411804f02f21e2c0bf80db10461e2c8e894d9031d05fe003810f23a2232a0bcc82302fe036c3c591d10ed222640d088cb0c8a09440bc41a18372195410e869f0c9a1e2c8e887e3011a024404a81a129b21a9409e8533123906e63c591d11132))))) (q (q (q (ReplayFast.packedGroup 6 0xc0c0ff408f95de013c034d2230495013e02783b5009e01a40658011011e2b9ca068dd6811f013c19d80cb0022023ca06839b26e2037401380bf01da21143be939906aa092409393f10f8a1c1c1fe8ce709cd03b61d6947b17a10376065801107364dc4a0683ad1a71023e1ad80cb00224de46dd404f80d2004406e8ad5009e2bbc0768f7f011d03b606582070021013e034804f01ba0eac57340dd809e03748f980cb1a1603b459a83ab25062d12076cf7f0021037602780110db21b5c5ce83ab01b9013e03480cb002250340278aef236a1b5c06ecbd10a9e2f2a027c24b0caa1a443638011064a19ac1d883af101e204440688170ffa1df43ac88051f061e8c9c392cb25ae08141a1804f06aa19cc06e85ea809f15ec02781af01da17b414d84a1000d03b61a180dd002101a600880690caa03b407883bd064608141a1824b0e2620443ac80dd2a2903c6065801101da503432a806905761b1c5a2834304960d943898251101e0ea43b4895d059e0a7c0d9838f073a2852076c06901da092c32a8011105e1c4c1908251040a203c408877d0eb2544c1a99515170e0ce413893ae81db195400883ab04961c4c12889870752152c0938b9d124e2e6a06ec271159d01a6125869104ea19543898811101a1e1c4028f830d3217b4965867300d20d7a065c0dd019603b45e5864f01e203b457f40f1877a03b432e865b036225540aa8d1904961e6c0a492d703ba001a076c24b248a193c66e85b904ce032c1988365091a120c2448d411d3a339c74c40cb8c9e092c06580dd8c9a0802065c01100c2032c57f80dd097e2c1206ec5130021032e00880610642250c14f8d190eae203ca8a82710a2649143898653105e32d486e406781462a6a020c0ed1d5d0046008804120d2080441190bd2b1a019a047ce4316090106008804120d220a437788230ed20014124824b010b1c4c065891e80cb094404240418022023c020824904fd01060088065011e1a2412588cf20d220b43d188290eb6208c3be835306b206d419f834101b62bbc19883650efe4b5c14e827106060ec403c80f129ea0104379825d017e4e440f881e50c46107467a4065811e00440c3906910423e0c411877d104a0974a69824920c209844e68b97174239c42fe92cb17360194502408f8b72081409f8011981a023c1008011183a152c1b04011802228ac0b78bd707560eb45d180dd16bd023e0b793e3002228ac9f88c0d002228ac10a816f17ae2c2c1638127011e07e4663879b0efa1fe42a7854b184630742978ba303964182047c2c7024e05bc1108b0b064e0044515821506ce1b2491e8f8f0f0a2e8c14f808f06a50d9e6068011145605bc5eb854b183a4b1492d42c782de08845858c0d002228ac10a945b18fa0d642a58781183a1db416393e3053e12da193c25100cd00460b78bd707560042121c6430e9500461c28ba300220d841004011842a05bc5eb824b0022090c611957d0f362202008c011078a2c2a121c011161625c4131824280230d9c5af834302de2f5c19181b10402092c0e58e4f002215344c38c1d2336133c8d48326802305bc5eb832300210d9e6fc816f86ce2e8c0b78b0b06ee28ac606824b2a2643e40cf436786ee28ac1b383858aa630321b3c16f1616191440c876d070a0d9c5af438582de2c2c4da829f12ba092a0b7c16f29b2308a0b7c3771456154405f860b0d26002c5d18215238a05bca32437da7363f948a543779c264ea2054c3db059e196c0544367861e019a1b0d24500cd0bce82982f307d50a5632685a90d46534c3118294865f0d246d7431d854e09243be87f920c2492a18bc0032629093e7fb8519049e479a184c6a905e7190c5b240f9940e03e451641c78c8a193415d947f0ff22064407876d03c6071c32a82a8838f49fc0e342e3a0c20502165d061150902361658c4d05c60aa40028249011a414c5b7408d8596313417182a9000a0924046906910461df483089cd17690b8e1658c4d0c0602fc25e8c2e85970b2c15484c515710b2e1658f7f18922ae4922854f185d0b668258d3a85970b641718bea811b0b645f58b1f011a313464982a905961b5c62481559a3225cc0aa42cb811a313458f82d917d60eac5da81b114760e744cc8d1902aa30bc3cd94b90a961b446248b131885023616c8beb163e02341658f7f05c70eb45b7408d963e0234165c2cb055102366248b1f05c628ec1798b6f05b22fac55c86452826094419d8fe5074e02348a58bb5053e12dc62142e398922ae41718b6f05e74aec26180be85c70b645f58c4903f60b3216cc40705e6313416c82a905e63134142906910461df417142f385520b2c58f82f31a6e3122180c4e72a820f32179c2a920d2208c617854f0c861fe2171d06101b62ed216cc25715710b36a0989bd210d0b2e09f8b6f00c6534a0aac25b02a90b2630b869b1fc50b16322923e81ef102c07b42c1a46a368214ac10721390a4e1ce8195198a392213cc64523ad0846108825d84f2169c34f83430d0a0974696829326d1097613c85a70d3e0d0c34284d1000a092478e906910461df4919829504ba0afc1ac863f024e0e2c11b901b2a590afe96683ea852b1a7c13c80db0b4e001435186dd06861a14268923304923c7483488230efa19341c5929b046e4b3480d880906a6475c3388f13298a0d0c274952704e2) (ReplayFast.packedGroup 6 0x3545fa8b8d1efe0ed45a540d581aa05040adc643186d0356321804b1efe03545b04141809605048348823054e09243be87fd0c260d4c09386730b8254b20a0c04b0d120504520800504921a9c411877d06b2049c4d18011097a28ba0a0c14102b60a9c1248261036a06e62a9822c836b012c4bb81ab8a2a06820adc0a3054e09248348823105a20943be87a306b206bc2fe82bf07d647d45ed4141854e41fc61a80e5849208b2025c0e50282028c0258b8d1432002c5f24141809603940a083ab141505060a0864307562e9a0a0c3ab2afa1e6c4408a7e81cb028c025814107562fba025c04b01ca028ca3b40e581ca15440ad81ab01460eb45479245030a2fc457a86510292194430b82a518ee55240fe415b8356039402580a316962dcc53688810f36051c0ad8b748357039402580a3036a06ac5a5895f16e62de4440887f0f360bac5ba877d0c8a06ec56d41ab8372028c0d541b9836a028c0728bf518ae07ec44082cd0f362c9c3be81470376316a0dac04b014606c45fa81ab169506c61d68a6c835704fc065404b8096039651f84bf145d012e05180e5009606ac4e68af48357039402583430362315c591869d23b24d840d541b186864b640fd855103620f0c3cd81af0ff106c6051808283570dfc1b9415b8c0606ca025cd23014606c432287f9101e06ac0ad804b17de2fc430e81b389860042025c645009603b4a188c5283632fd40258c568357028c92281b1151d039683488251046028c07281ab139a06cc9f389ed036229120d9d0bd1dc62c920d5c87f1481039605186a30dba03941cd87e681cb039459189e9069e2c62072d069105a1e8c05180e5143228fca5c827881cb039483488230c8a55f2072c5b920d220a43778bef0c8a03b40dc40a38356101c0d980a320d2209415382491016036c5d38a0b01ca2baa0d5c1b522b606aa0dac1b5080e06cc8348825147e17f461941ab8c9e028c20381b325ea194c0da906910464d9c0d590bd250606e662a821118a506ae32780a301b606d420381b320d2208c3c5877d250628fc09e836918aa0cf40d58a0f29cd051e12b8146836b028c06d8407036606d40e1880a836b101c0d98a0b069e2ec20d9d11f18ae06cc5de8a43001631120d9c1b32a9e028a0d9d4ef15862c9c32286e71fca028ca8980db177905bea7781188147101c0b78b79148606cc5938ac31536028c61b41b3880e05bc61b94d9018d05be0b78689054e0924838864320a62d820b7c16f29b2348a0d7c6450c862c3a0b7c16f223e04fc34489fb16e62b6c3228d5e82df21fc5ba81558386414a088cb4b1ede2fca06ac3a7174d032e43f83ad21ee0a9c5ef86430492477a05fc785048502b6158864f07360e4c3e28097054d02a62d78319015a1b2c047cdd1297d01a6222801080a71eec0f6404f81c2083a008c01100d2095403480cb002202fc054804f142a014c5c3404f809e004403486d70a26092c08980d5011e0802054c3ab009e004434d80691fc6013c12580d520c21e04377876d017e285400880690dae15dc30b82010c82341c8f98aef06ca02a205fc0bf002205bc03440bf849602fc02780690022035408893991efe2d12088c0bf0022013c03486d701961e047f287f1022215348da8bcf15de144c4b5811307f24bcc1004111835e1b9a05fc01100d23dfc05f40d58196004412482571bb6080205fc04f002201a436b80cb017e08048da83ad03622b5205fc06905920042027c04f17aa01a4008804f019602fc02983ab174102fe0278a29017e154c60540bf802201a4289804f04960c9408886431815023e0a3879b089a4b5a034c04f00d2004406a840717a901a6047824b01aa02fc034820105fe2f2a047c011049601a410080cb0db2023a034c011036601a206ac1b5040201a402783ab01aa2e841a180bf02aa4b6458441b580d2013c1d580d517420d0c008869d06fe146c35f8ace81ab01a400880d50367185c0adc51b0121035606a824b017e0804078c147248a1e6c93d40d5819600441248ddb01e102fe008806912c6013c610869d019602fc1008c771bb6169c209840b0492301c42788b70c8630642a5923d18fa056c09393c11fe6062a05fc24b002201a405f8bd10c82013c610869d0196095c19281470eae203c14c81e1295102fe00880cb0db2092c047d2451f36342a034c011080e01a40478bd101aa06cc1008a150aa202fc2ad8b450d2a004434d80cb0c8251943298711297d06ce0658011045201a206ac08f125e2f4403480110d36032c06a820118ee376c30b85a7020e06bc20582491796153c91e8b87118e17cc82b40d5811e2d146dc839d011e2d144978bd1002203545e785490366528c8d141b395de4e949cd41af8c862f2a078c1b90401023e1d693b680d30044203804f16ba0eb45ea404f80d2177c065804f0c82190c100808f01e22f2c1d58b9681e30e6c9f8818e809f03c402791c5017d03c6078824b009e4912078c08f019601a42ef8011040203c4472814902df3dfc6dd41498736063a078c24b011e1954027936517a1023e034801101964de2034c04f00d203c4047824b002219541df85df01960c9419883ad07562b54573869d06fe4c04780922106264c7a078c04f0402491412540ed8caa51c2047c08f080e004206ec6550d221b9c85e9465100a203c0f594910cd6)) (q (ReplayFast.packedGroup 6 0x23e07581010826044408c85d10022044c2e88063011d046609a95412b0a00ec32685a92a6e0cdc4639207225613cc1c584ab03262832089d585026a550445d88890076435c32685a92322044ca8093b482270e8c0b8816122364ac409282d70715044607581010ba2104c09a954121ae19342d495850d46004401a82370472098448284f307164ddca3484ab1fee0c5c1c181731f361a8c35082d10566234465589250b023d62086d4dd2721040600280ea81e301541c192e481df03ac00884ff015a338a075c04d047a21fc09a80bb8a2a3e94a0a821928224a8c91292fd0cfe339c02e81cf0c7653342ca82b70a75013605d80eb002201342618bf6809b02ec075801101de2be45a78b930196068c347894720d2414c457882104b2093409387d50a5e2fa4003804d0a0a13e4266812b083207c438b40ef817603ac5a79281019503ae05d83e90176004407580cb16da032c4ff850510ae20942fe8b6481d7004407586ab10423e0c3ea83ad16da0eac59f870b000e3fe4a1589fd170103ae940836a818f27fc5bd834f16d902ee51c82850022536405d82a70492031c28380d9a0a62dea063c2a704920a149e586ab10460c243fc40bba9b20b7414286a3042e263c1cf8011026a11dc127905f0ad63dec9478625082a0e32056c4ff000a42bc06880c50b5219348a6800302ce3fdca298cf881530e0c001404782ba059c0b68dc51d0a383c6bd8047035a03ac0ed810d2165023e32685f3051d01f618b801080c7193417c808e8097396c0cd4007815201f40088063000e012c82184c317dd02a62038006810707bc965407d800e180c003804b2086001c20f808300fa018c5f28bef0ab615ac003852300c625040258a8f10922fcc30d80a91ec2197c33088d10289020e03e8063000e107c1bf8be517de394c547855b10922fca03ec063000e107c5f840798c3a19342ea4063875a001c041806300960dfc03c800706fe3dfc003804b0ad6146c55e8ab323c601f479b8ac10a02394c0084079828e0c940a7879b0786146c09a80791ce5020e003804b2086018c536825701e22dca03ed49d2099018e025800700c60eb403e860321ae4774008407d80c62dd2032c25701e1018e032807d00c60364592406380ca01f4322804b157e0eac5dd839d06864724031407da3ba0044301800680cb3dfc003406384a20c7c41b400780c6001c0328a6d075a2a3a032c07d00ca001c031808316961d24411877d00c601f4025941315ea4fc40028249018d020e03e8065000e012c834882310521da437783ab075a2cec9f88adb04a2078a032c00700ca012c03180bb01060e8ca82807d000e1a243538829100203bc5a58a8f022216bc1da8b8d07b202b2077c325036102ee03e80bb0d1219047c2865301de047c08083ab022629fc1188ac08227131403e410180fa018c5478bf3046252645c640ef80c6003205dc00700cb2dd403183ad17e1001e0318007017601945f880d9939a0eac5dd40658096018c00383a32a0a01f49f8818707a60192063c06320c22e32032c07d000a092483488230efa018c1a9867120620402003c063010600340328a5900fa41a441687a300c62bd496b81dd11b220a4377875b0096068c0028b0f035e092425f866b053a12d4183800680cb018c006807d20d220a437788230ed20194002824903c50196031800d00fa019454740bb80c616e400680bb00c6012c3278f9d0dba012c2dc92808177018c02583a30c9e0f4ca828f9d07fa1b7473c839481473e44834406380fa018c05180bb1926296205dc0630c825364576807c8147028c03e806300221a2408782dd049247fc1ff9499174d028e03e80630d12012c12b94b323fd018e06380a3017601f40318aeb01b604fc56d4063814601f4834882310521da43778005027e0924031808514d903562d4864d071648140ec8c2c818f028c03e8f09101502ee03e804b000a09249f88073101606345d340a38146536402580a3043e2afc03e83a1164a3c64329865518b216bc16e931904d2417c66090cb0c79028e03e9069104647241fa87f880fb01f462d8119186e050c02580a327fe14446e593fa8147028c06d80a3139a01f400640a3977a30dc03e8c5b0c8e028c00883ff25862b0a051c0a300960b0c4d693ff0a220f4c47b40a3a7fe012c05188350021028e03e8c5b164e096c5de8c370c8e0ffc683407d80fa012c9f880a280fb01f4051cbbd0096028c03983ab17e9028e0638c3680fb01f40a18c3680fb193403e80a324b249fc208909c814701f414f8b270552195405d8bf501b603ba03ec5a90c9a44ac1c583e708f2009406c88428097012c0a080a314860354a7783ab177a1b9c7f28c370226316c0dd8b27064601f40e34143897a0042089c04b028205ba025c04b1efe050c4fd85210dae03540da8a6d213249143fc8b75101e044c4d38b76836b028c0258f7f02860c94536415b8aaa164a0a1c3ad0147028c025814117ea3dfc5a5833b02860044a618bf30c062fc40db8a8e8287028c0ad814317e1056e0518a8f0146012c0a08bf51efe2d2c29086d702262fcc1018af50ca20ed48da8b8c8287028c547804b02822fd47bf8b4b02862f6a06ac04b01aa056c7bf80a30c8a2b6c1d68af482b7050442d40d58282012c06a86d702b5035606a863f236903560a0804b0146) (q (ReplayFast.packedGroup 6 0x1c455684bf00590136038804d150641a4411877d20c2092416e83ab152501360028249005a41a4411877d20c229ec2a7822c805b013401682a7049201cc83488230efa20941ac81270bfa2aac454906b24e20db400394c512d90136039802d009a41a4411877d13b20a9c124835306b219cc09389a3042227540088ee513b901ce0168071054e462412491f907d500b6834882500e21a8c0168073152600345568e71000e0eac3858a8280e7384c039402d80e6384c03e93f120d2209401680071ce22794545402d80fa0e8c0398651245e013410882db000a0984131802d0ca21a8c3118dcf0b160c1203ec04d0422531400280bf000a092483488230efa0b2c03e94f0817f41a441486ef104a03c40ca80be81e30e746628fe0817f001cab18a55151603b45574073817e296c0398071158a41a4411877d000a2aac124864b05c60d641f5812705262aa205fc073116601c4562906910461df4002824904c2098c1718359024e03c2039c071158a013483488230efa036c9e9813c809b043c08c804d017e01cc53783b5027901ce86b8a38809b043c038804d00e504660878071024a02fc0d18e1302322b1205fc125021e01c4039c0731a6e0b74124807114e2276c55680bf27310496087804d14720b741248125027e06e44e54125827e29a2026c10f00e20134039c1251589013603880732342013208cd3f110be053c4ec410f8232043c03888b90282053e16d80468283043c092c13f14dd0466092810f027e29343448118824b043c09f8a648233001412481e8821f01c45388071075a2a4a03ed06910521bbc1d586552336293a038c10f20d2209403e84cf00e1042e26784d10cfe193c1e883fc80fb04642dc807d01d60a1411e887f1cf2491c28883a302420fe447b8689055e16dc6a580bd8c9e0ba408582ee80e301c4003407d8eca0a9c08c83a320d2208c3c587fd021e16e432792e7139a02f427384e307f24e14648859d028201f48d5912902e605c488d818122223d7c6738f49007618ec31a83e5053e0b4c1488cc32a9a467c542407d8eca0a9c05e814120d2043c27383f9023247cc9c284e3024a209432386a300fa558c00383a30c9e0d6c15d801b1eae02bc00082d91de20abc6e7858b0db901f6153814120d2208c3fe810f09ce0fe4648859d09c604641d1864f25ce47cc092869f220236d4342801b231e0d1c057803b081201f20a0c5b90d46237c31240bd8eca02f2092c76505b9043e0a0811910fe0a1483488230efa1904327810f01360ff40a7910105ba09249d58124829f21fc08c81410c9e026c1fe85b9028f0ecc16e41418c8205041538249281105060a08119028b193c04d83fd1f4905061f881188257479c00340e7819a039a092d061175904869159374823316e451c83ee822f15040034113a386001a088c3f907fe558c00892b3000d02ee09a85b9106a02ea086cb81075a2ff2080d2d9172503e608680f90201043663084bf1879040688f8bfe81f32f1c1df800d075a27345c140f1a6d20c02077c0110dae148487588592762298c08b40e594a229945499493152902b61db8465002102a612d82f481472f6405480e517ce02b40a194c3014503962a780ad17d2491454640ad81522f64301814281532f640a18bed23da02b40548be9127634647408af2815b2fb40548be920d2208c3be87fd17b20a9c32382491a2d02a65f68961201600145ec8a1701c9028e5468be904ae023405480a317d902a636b808d17d2144c054812709c6132442e8d27169102a65f482570c822fa44cb808c812731f4a3080b481172d0c8fe946080c7391c70a852d1c89011e080806300aa011c13280eb2b0a222482e80551112000c2e881a102d2139a023c101046e03ac2d680390c9a13cc1c5806302020154075808b01a24a3c008823900721a8c267842d012602b40548317077e05cc02340938bde188a047d519006700e4019903080c703ac080810d01e203bc08881130d4617442e585d3011e0924008806321aa41a498a8807104613fc26f84d902e21df435086851f7a024c1a6948b097e04841cf828305ae31a407c4063802203ac080810d01e203bc08881130492018c08c86870d4e208c3be84c3012504662e8840b0b96509a089d5850816229c96c909d26950446075810101e2174420586a30022044c092812b02220462095c0eb0d4604042e885cb0ba6004486a8118824b1a8c2e8840b1fe62c6c08cc3832629044e075810101e2174420585cb0ba6004440390d5022236d48894111885a181425391d281df03ac08080f10ba2102c2e585d3021a1a8c28a911f0222159c1c1842d01de3ce2078c10d020203ac00880f10a2a13844b5867f09a233b42e78111ab0a0e2c11b903081e303ac08082490d4603c42d586890d4e208c3be81111ca2188c2d58e5109a200cc01c801109ce06840b592e504da3f22088c0f110820402078c6a3020203c400884cf12d6479c1608fbd02d608e435092e51f924bba078c0eb0d121a9c411877d02020924008856b01e10436080824901d6004420993c700be54b4344856b0d4e208c3be80f181e245340868cea81e3001c9cc815e811f040407586a3002256142d4864d026a5504047914d04f6479c086838b213e427423b80f0811f03ac09a95412b0a040420985d1022222ec04781730005) (ReplayFast.packedGroup 6 0x1a7c0c9923505f500160028553029205ac88f83ad027d001608c8193099e05ac363811f00be01141d683b501aa032c36d91a70c9a03e4002928b0b861e04a6c81110fe2495c087405f832648d4025869f00be071c04186a501f1020e08f81190326133c0b586c7000a25a42e1811080bf064c267804b0d3e16bc00d404b80be020c0a3816b0326133c02591b3002206649a881a90caa159c05f862306423d747d08f0a810705ac0258193099e46cc0a1404b835203e40c9816b012a020c26792350a22491c69583f90812229c82685550b261b34025409581f2064c26781a902d606ec288959f248e0fe4826855511b6470a02fc16b0386064c267805f010614449238d2b0129020e07c81a90022020c2aa857480bf017c0e1c16b038e53640e18553075603520e3c0e90aa6032a0e1c3ab027d06ee0b581930a2a4f7a0dcc4d5270506de05183ad14d504260848e0909de3d520dac67f168d06c673286bb1ced058e0b1801081cf0cf419d80e6835f4e3c02c404d809a0ed40634005800a55c207cc00501f1022e002808a835b0014a86409f800a027a0d4c0050551066e0028864833300148c94193800a53ba0c6c0051ecd062600291ae830f0014a114183800a4b420bcc005094905ce002923682df00149f9416b800a291a0b4c00513150586002850e82bf00145db415d800a312a0aac0051729053e0028bfa829300145b44147800a2c5a0a0c005186104fe0028be2824b001461d411f800a277a08cc005146d043e00289f0821b0014564410b800a2302083c005165903c60028afc81d700145bf40e9800a2eba073c005168503660028ae281ab001450f40cb800a284a063c005150d02fe0028ab0811f0014590407d800a2aea038c00514c1016e0028a96809b001453a4045800a2802016c4cf000d006e1a18684800b016c00d958500fa0ff4344800504c209242d481870c9e0114353880b10461df43f1802d027a01344fc840d11ee237c22a812709b60fdc1ab846f24e6001a026c04503a900b603e801b000a09840c3808e803741a4411877d009a02fc0038045003600b403880c7178a492c5c88325023d031e02d807d003601c483083ab04922ff4a7b9367023e155418a8a4a817f41a4412804500e2043c738831a809b016c709804500e20134073813c80fb1a8c05f805b000a210402280d520d2208c3be82492016550c00884c30305011602d8045201601f2022c04501e1030e6e8930505150116158864f00b6006c38580c31336031c02283dc818f0cac58140c38d46006c038861f0c9e030c02d839d035200b41c1810d24ce19545a78f411b46379a061c9cd018501f603e80eb139a01f407580c381b60fa203ec05b073a006c351864d0b524fc403e82950c46041c479405b8036016c061805f054e016c0618261030e561481882a7049241a4411877d20c204f4153824920d2208c3be906110423e0c41280c7069e17f45d240c7854e092400d80e928f62822061c0710196030c0aa8b6c8187032c061805b0c9e01c494182a70492031c28180d8818f01c406586ab10461df4153824900b6193c06192832732031a065c0c300b6193c038906901b6208c9418dc0818741a4411877d00e2030c08580cb1721042e038801b292e0eac5d5931729c1032e0e190608187030c4e6805a818701c406582a7230e09241794085a51e3ea40bc405f8c9e052202dc2a7049200b440580f10c9a016c83488290dde208c3b48825010a414c02f822d0bfa153c4f580c313c1017e57480db15ad016e016801b20d2208c3b486a3001a20a437794d30492021441687a300b6190c7898b1513ce4b5c9b3888103f215547c08b1080b700b400d906910461da4351800d10521bbca698249010a475c96684cf278a427427986530cd6278c192855315e1013e190832515f5011e1928ad28037042c027801b0b5e0e6c158805f00e2011c8ba898f192a1c2c02d80cb16ca461ca70405bab3616bc4c78c9505624e741cd811920fa016c479411987360cb40cc839280bf0b7405e404f809e0e7c327856f00e2011c00d805f02320ed425f8b64823301c4073c4bf1755017e00d804700e226ca027c04700e2006c5c940498b5e374414386610039006e02380f1008e012402f83432b360d1c19c906910461e2c3be88250b5e006c003810f06a60d54124812705ba0a9c1d180bd29f60a7c15580af071222dc0c0804f01cd043e0388bab2496558a073d59b01ce193c2d788ab1b8e4d3200dc04900be566c3278347068a0ce4341906910461df4941835304920a9c8f9856905460e8c1a983550492049c00d4049808e03c402f8347068a1a0c34f8047021e0b74024907504d5043e02f8343008e41a4411810f07e20c72087c05f068a1a0c02380710d464f2c0a381f50217011c078405f808e017c078c6a3017f28e4006405f817e566c2d7869f0d0a134c78e84d102160f4c01d82a71222017ca9640bf808e16bc34f868520d2208c0388f1d09a2042c64a91c90639011e108804680fb21040024047822a011a039cced00210136112880a805b01cc026807d031201cc03e804d005a001c2ac92dd0ca64bd203ec073000a0924026802d0aee01f405f8aa9298a0faa03ec07d005a15dc88e89c913a6192c8eb40bf832a03c203ec02d00fa19141a78a5680fb00b42a891d680e7)))) (q (q (ReplayFast.packedGroup 6 0x157c26588190dde3e648cd846f14fa002a047c00b011e051c265854b0abe1a4c04b408b8016022c1d5815f0d26132c2af8097a8ca075c7cc408b8a960eac074407d805a46f2006cfbb03b5002e022807d001a07d4005407d801602bc006813504323e94a6792810a7645ca005c045001a025c00280f900160eac063400b808a025c0c38005014603540aa8f8d001600b40a78071867a426a02fc3d700ad00360068045a23e0112026c0f7000901160c6807100be045403e8125008a03e4922804c80fb00b40c69129031a00b4022807100be001403e839f09f6039c0c386c90f0a193c06590850a32404c0ee82af024e0d44a1f407d831a062402280710a320774093808a80b3064c24f4045808a01c45b880f700b2032c02f85af037a08c4329807d01ee0014a32816f005a046496c93c5114d01f60c384fb031901160c480f700e20014022807d000a12fc061407d897e041a038c0db00fa193403e864f031a01f404d80f900be1a7c0388179296e16bc002811b024a1a1409e89691cfa0fe408c823e813700b407c863f024a193c0cd8d1a80fb017c1bd818d00fa026c15e809d8a3213444448949160d01f61bd807d030e017c880809d02de0ccc09283b301d63aac0f080be813b017c880818d014e027480940a7814e017a05fc4bf0219029e0ed933d014d01f602f956b0319017e02f94d900fa0634206937d2b0a02ae2d49345227901e60b185d10159017e03e80ab0246017c329827309e601e484e85190701017e88f80ab00fa02fc13988410492048c03c864d081a06b484e823b01b204ac09381af00be073c2a783a9028d073e1d48106835f062463e41ad815601f4139840d00aa146405640bf815601f405f8273213e13ca05fc12300fa02fca6a418389a2138205fc0ab00fa17242e78841081a13cc8e9909d251a268c095807702de0ccc8648f511afe3c5c24580be824702ac091807c817f02fc19081468157447c0c6407da23e06a40c182bb01f20efc03e80050c8202ac002924501f101f688f80f7035203e42cf807d25f607844248803131a06b203ec1a900fa04343f780be830703e42cf819b030616fc7e087fb100600147c1878501ee41840d692ca8327037c7f8413d827a12fc0744045828e01140a4405b82aa0b1402d419189a2222408886cf065d031e92280c6831f14b4719410b994a004465340dd9d2208d404340bd9932072c7948e330a5a3c92055c10b01b9025e04b80bd0562193c04d839b25b21a041a5863b0726063c0d780cd0156424408c88a6831f0d2434183b30f8902f632880970736026c158818f2b0e02f408a8e7b004a0632045c0052452022a0c2ca5102e70eb405a4169802205760cf8cda828335c40e58c74827700440cf8c72826300440cf8c9a823705cc0b4410f98fa387c2948e9c80e301c405f811b021903de057864d000d02f62d480bc81d702fc07481e12479030e07581850219001e05780c3049203dc04b809b0b52176c2098007073a043ca2f81310221043e05780c30492026c2d485db082603dc0c880068187030c322813b2082043c0ae8181000e05bc364936d28f904ee057800701860e740c9854b027e0eb40a48343072204ec0c087eb109a05048f4855f0d2611bc53e86d483230644088413b8ee204ea0c9d29b0dba064c0938c7c83274a6c00380af012e026c1ce95410326517c0c885a90221064e01084131f6213a42ed859120bd02ee01a80390b6e0442057c0af073a025c05d80db032505ae04e816a8327085c09a8477039e4abc0c690370a3205da087c097024a25f4087413b938e3da2088c03b056e18e431d80d9895601da05dc0f9012e02ea061c097028e025c0c980f101860eb406c40c38686190c04b819301e201c406181a9073a00348d484c90c9a001c2a588330fc20e440c0853726c9030e04b8071032603c406180d9068606241ce865526ca152c08883908187177c04b807103260d6c13a80c30275064e709809702f1043e1ce8111005a48641ce8111021e0cbc705945e800f0444003415d812e0e740ae80d1042e49da0aec09b03da05747f64007804e0e743688193000e1a0c1c84007873a043c19780070b1e07a20c9c39d0da207b40e9811f032605ac25894da83db0e7415a839283a7043c1ce832f03a607a667888c683a71b740aec20d0435043e087811902d502be0068097815e4fc41ce82b1071e4c1434183b30c9e009c04b87c4815f05747d28683004e0e747ed82ad03a602bc444415d82ba044413e415d84fa07a408693f1030207a407c812502de0574424906713fa06a20f4c54903024fc40c389670ca619bc41941938222064a0f2c4a91bb9078e07080d101ae24da0f0c25701f1077601684e2824b15242a5812483b700b408b407f886e01fa0b0c43702c1004621f801083b310f400841cb888200420e3c4430021070e22380108377112400841b9887600420cfc44b002106662808010832b149480440078a86001a0c9c545000d05ae2a38006823f11ec003411988fa001a088c195000d043e26a8006812b07e472a40798b520252019c5a900f1009601280328197193c04d40958c9a3d12041d5430541006e2d3869f0035017e086854f017d012e0cf805a808b0c3c05f400582d6064c91a84cf00960014880804503724042022c193099e05ac835804b000a) (q (ReplayFast.packedGroup 6 0x7742b9807d022606740b380bb0312032a05dc039004600c401a80cd00e601dc0ee807d01a202440038573022606744538167005a138406780bb11f208842e68d72817700d401880230c4224847d5407d80ee01f2057c1f5041e04247b240778176034401c8073015e01dc06781670442198c8e940bb80e603f40688091000e033401c842d09c634346c980bb036628c205dc26f002231ba057d11100e6024400380cd01fa041401a84e109d219ec093816701d606ac36683d7277a02bc0ea8195067a074465f8fbe815f00c401180ba80e7034401c8023015e10bc039864d082a02b2039c073056e008c0188035046602bc09c406b821604c405e806a827700d4018802304660adc31b40cb8072008c01888a7006a08cc15b80cb071d01ce05781630122001c0394139819e4d5a05ec1d9027101ce0118039006201cc45b814501a202bc2178035015a444447c80bd2362077205ec03501a200e4057842f015a03340ca91631732039c05e4073827603340688039015e10bc04880730ae6084412a8581000901ce05780d1019e198c01c81550b26435c039413b8c4202be05781150072008c20a8187015904c60dc81bb1999042e6658f03038e3c12002c10b033e072c00240ff81fe05040d38e390396327207fc13b034e04c2057c031006a008c490813f007242940688039015e10b415c40af827e05ac36686cb006200d4011892101a2033c01c842d284e22140ff8dd1049a06140574091807203442168223020603fc06880cf006a00c40118091036a198c09f81891ade0f1c0b28028836b00d4018802302c624840da4223849e040c05682510b9a088c0118031006a23e408180ad01a2033c876825703ba044c8b482b72771095e5cc8d2084ab0954679801119ed09560cf81cb1ea50946310824f820602b401c8023022a10520c3c0d12be502c6045803b114e02c40c341d38ba2462a0bcc1d302f242d499641b1895a060e21a910b03050206040946a808b0204022418581020612002c1b1000906de04081b6849b02044d4410b82160012023c081008d039604080e482430204090404f8102013a080c081020100ce01980048497410c002406b80d60012048c0910009090e0409286847f02049164139827200120d2c1a5000908ae040822a847b0204194423ba0720012050c0810141062e0c5800484730204a0b4029800a02040144235810238fa118c3b9000908b60408a228453020485f42278102429a112c081210508863bd8004843f37cc002421ba7a2001210cc3cb0009085e0409374842b0204917421181025222107c08110d108360408b8a840f0204681420586f20012101cd5700090806040877683ff430c00241fda03e00120fdc081172507d60408b4083e3020456841ef810244c20f6c0810e4907a60408a5083c302046e141d78102368a0e9d4c30009073e0409466837b02049e741b5a6b200120d7c081266906b69b8800483574bdc00241a9810242020cdc94f0009065e8008004831b3f7400241899f6a00120c3c081074905e628e800482df1b14002416b8d7a00120afc6b70009055636b8004829f1acc00241498d6200120a3c6ad0009051634e8004827f1a6c002413d8a2e0012095c08114c904960408a9282470204450411f81022f7208dc081044d04660408334822b185c002410d8c360012083c08116a103e6040833081ef020454840f381022a52078c61d000903be35d800481db1b0c00240eb8d820012074c6b90009039e1bf800481b73e9c068911281ab180c00240a38102028a065c6cf26ad031e120825e810b02141334027800a1884013926f2942506426884d30826387408840c3914e0ab49c540bf800a00b42708409063206946de81da81630014040802d1a565524130861726de0abc6d195e52b7d0036892800c815f3ae465b81c71d6902ae28d8004814f144c00240a5a832001204fd00d032d027604e901280e7001404f8513014a18841bc93dd00e5029600280812b0a19342799371036a40449b782b70749027e0028a632071026e8758004812f001428d952d012b0594003408f8102001434d8f7d0a36381c07790f502ca00a48354083970229c432a92d7064a12ca040c407000901c600080b1259e13bca71406786ba3bbc96782d880c70a04adb4061800a099c0308331166e24cc233928701023a746a080a5195d016e02d90510159016e002806104ce0cc402d8e9d195e03cc74c405b800a4ef40308d1b1c7d01361d68b7c80970eb456e404595ee286c5488bdd00ce2d32012c16702c5006e03180951cfe3adc2968e228017001435e869b02c5001e7038005800e00140a2800b000a16a49a28007003619440128515035600d4130936f055e0f8c31d86cd01b2047c0ee859312ca0b9ca9b889310b1006eac2800a800f002cac2800b000a0634206937d015500160228005027e0014022801b0a9e053c078800701aa152c041401b800a0114078800701aa011407b805a800f0114325855310321db4025400580160134016808f2366050c00380050016023c0c4804d005a2064377814700e20eb407481490036025a047c04d005a002c371818c800f002c0038273031a0134041c02d1f49001e005804d026a04ac2e98007081a020c0c6408b813205aa026c18901160134047409781da06a2047c08f013e) (ReplayFast.packedGroup 6 0x32c4a8080f125310006017801d002a014c0288009044a075c0a68037086a00641138001018207d200cc053005e01640048225029a00dc21a8021006a075c028801504d603c4033400980a200bc00e8059002a014c1138cb100aa540421a80f100324a640048662803300640fa4051805e40dc02c839b289e0e441a4809c805f014c017805103ae194c00e801502f605f409380690422089c6588249041e184c422917e80d32c0c83e81c9040d014600e815501d619f496c817b044e049c0aa80eb0cfa4b6433d8059031a03c4029810103ea5584370402f80a60144017818280ab540465880f1131d00be028801d00b2035c06880e1084e0154017915302f606fc09681330792087c02c80531b7a114445f806c80ab12b404d405180b20054029896700a100be08d9152803b0164029801500aa089411481d7020a225c00e802f00d201449c5867d069203ac076823901e24f0a034c05500b208a4029910b08b201a2028c20f03ea089c48b807101e2155442481fa805f007402a8105045208940a8903702ae05340e685a1005e080200ec055020a01641148225112e014c0eb823f002a014416f801d02a240dc0a68393006a00dc21a806708be1392033c91703e9007602c8055003a03b422c810500a2089411481ef05be0b8403b807b00a6075ca918897002a000415d957f00de0e4c108857d00cd007602a805303ae08941148105112e19e400e407b833602ca03bc1ad032501be81b8d85038a05d202ac05900de117c02a8217002a1384274867b0cfe1a0c2688247266501be02a816f0d961b3417880fd00a2087c059405580aa05bc366924900b202240378237013901be0b786cd0d96087c7e54069a99203b202ac05500b203c422f826b00d21b2c36683d701fa0294059406d93760832034c05908be5324075405980a601640348003031a18843288091047501a60318fa92b4603ac0b7867906c6188202cc00f00a704fc0c4810d01d6016401ec22900c6014c065911302d1005603480151ba200f4036813f044203ac1b7808680db00541458cff26dd00560348015007b089411490ce802b01a400a814501d61b3436580ed043600f406e4015828a03b410d9221002a0434001406980d2051410d80eb01da00cc36586cd00da488408685ff000607840b4406d85de0bb4062830b243a4a94086816880d33744172813f044203ac36586cd05aa0372031c22900c5016609f8189021a03ac021c155000500f607880028033000402180190bca4ae2009c033000601b4034807700f603ec24a8085011a000417b806f007a42a40818f3500b212a403e8573002607dc700403d9e7e3cc4314862d0c6200f2037c033000601b403d808d00020bdc03780df03263cfc798862d0c623bbc11787611c6a02f481b8dfd06ba079c2788a6b0642347a05ec14506ea4c04970912903390236046819306263cfa046c06d24420a241468023006a051407580ed0d9604c431c40858066000c036806900ee199c03d407d806639ac7338193095215c42b98e1903ee08646e6828d09e220fc000407b9df23bf425490a900b2040c2b98e591e0207dc18380131bd101de034806f000601b401984a109da0234051857d18562ad432184c10caa0ebc0f593650a960872036c10d031101a677b8003006603ec3338f2b1e5a043409895e502060004794806d05ee125c2be8085039e01dc7928485090201a46b08f1b1cca46347d381df00f6068c66d873f265d01de31881171dd101a623784850902358478d918d0382063c79284851ac222fc0ee4003806601f4008800300d2506c06d80771dee161c0a1808595560c9408f406980fa00cc001801100d23c6c77a83bb0cce042203ec07d001f003c0b1407d831200cc04285f700fa067c4f9408582d200ca023c4ed048500ce02394c700660624086813f01d608a40298063820a3ea4947823880a702f49e680ca808f00cc0c4810d0bee3c9c02381ed020a02f2023c033031217dc79385f9000204fc07586cd0d96043411085df1df602f494780851aca04a4754403380663cdc854819302060464a634033aa4200cc04680f703ae579477d8139008e3c9c03784a109ea37ec063800105ee018ca948f3908be055c78f8e690f2603ec0ef805281ef156c56340c799fe031ca844063aa5242bc93540338216075c77d813900663c9c023c063241500ce79c810b026200040eb8efb2bca128408980f72a5249ac13a83211f4e42bc02a8047006609ac07d82af1dda045e0f582fc81ef044c0db855b14de0eb407b41139e72042c0eb8efb0262000408981470bc6179c0a081170486156c040411786b600040eb8efb0aaa0aec80a8eed0c623cbc97083710cd2045c19c8526828304c4af281d72a5249ac7d390af00aa00cc9709118822703ac0a2810b03ae3bec09c8113048646d41074113828a155427a855f1bf640dc08941398aaa1b2c327862901d6090c33d855f022d04c69108d0507f60c4c0a28241007a1b2c075410b8caa3cea084cf3b00d23c8a081c19311d5003e06580bd001e057479340cb819601a40cf8cd881973c7c0e18cde817b00440e58cde817709542af820e80971fe48f5804a8123040c0aa818d01d6506c85791c080fb067c66440779cd200447324031807200c4011817e80e701cc04880d1019a033c01a800700ee))) (q (ReplayFast.packedGroup 6 0xc48c68195004a467200cc6cd0d96006410a80068033001c017842b0852002406a8011003a006400b809d001616c400180230c1a00cc01b80cf01be02cc80e8db6806f00bc04e80230d9a00643658e81055e465c8a080d9005900ce0188023005e004436680190d96005c1eb8225203a24240bb84dd232d00c6017801d002e11b2017c0110d9a007400c86cb002e001c10a8033005e16c401880031dbe509a019c6cb0d9a001c10a801d002e058c0008063251e017a018c6cb0d9a00440038215003a006400b802f0b62000c308402f803a1b2c06a92c72aaa08c2014c02f0caa194c0148ae5020d00a6003813f00521d52017c65312ce001a014c64f26de04fc08694e7009210948be4025881a1024207801309c6134c003812100764dbc207801309c6134c204840d000e048401d867f03ba036432789ae80030094000402782a60002010c1670001007e0b68000803b057c000401b829e000200cc1490001005e0748000802705940004009800205940008013021a045400b9111003e03bc27180091a85005e000801301de059427440158c0e321c25c8852802700040b880010026059427484e321ea00a2009c13f02d61b3400386cb042a004400980030be60682009c00102ca001c09f816b0d9a1b2c10a81590416512c09f85af229100460738000801f265405d400980ba00a2003c00101f202ac0098007001e0024274816700d6025c04040098002003c00480ab01ce00442e685c703fe005411d821302ca077404d81e522bd005600080110826102c00485c70b9a057c0a780ab002a077401686d1025e04d405891b0802b000400880090b9a039c00781ff000e004c00a802704210056000801300120044a8d85cd01ce003c0ff8045197e012c02640118002039c0c280070012188484a801300220204125808e8023003c00380ab01f23a7c0088e9a801f001c0048013015603e404f85f7022a099c0079125013602049ea8ea10da63a92007c0010012001c055809f022a099c7dd85f70bfe057c0a7801301f2138405284e90d0600b44c9812702ca16649de80e101024f546c9810e800f0004004815f002602ac06a810d001e001c22880bf0362029404d93d5197e016a007c0010156117c47e40078002004c003808101f202ac06a826727aa3a7c0b087db0df23a6c657800902be039c05680f5081240cc03f84ed007e003c6a091290171001e00080d5277a0024086815f0156039c12580b72762001c2c981fd03f205940ee906b22be14e4071828d00c203941d6808314d629a403a8a72801300040048015040a059c0bc401580120354009808127aa08b2005c0010156114c47e4009815600240ee802d09c2022c00680010156138409b812f02ce039c0058025029235bc44e4009800202ac00480950409002600980f901020ccc78a855f0011004e00980d50365004e00a8013277a00042bb80ab01ce005c09381dd09d215248a583f90ff23f943cd8019016a39bc05081e9074e3db41e140199f86228a00ac013036603549de8015024e005e000857701ce024c0de93cb00ca447200ac1b301aa004c2bb80ab03ba13a4271840f0cfe134c00a801701a603845cc8019003606bc0c8401b800202ac0ee826701ce05dc0f981f7030a006a00cc577002606cc00a801701a602ac27184d30cfe19ec274840f0812077422f816b0d96044200bc0010156138c26986830cf613a40ee80e7203a424408d817708be05ac3668390802b02ac27184d30cfe06cc274840f0026077406480cd21220642009c0a5026a0054009839d1fdd004e000801301ce07c200ac0010026039c0f880990aee02ac8de802d0666134409a80a5073a00c40bf8057013a01747a480290ab2027c12a40138002191405591bd005a152434184c90aee039c07c833300260c8c00a855928fa060413b820e802b15242ab8dbf1e1d004e0008577015646f401683330c8a152409a80e701f2028c2ab80130642048c095837d238a04940c580f28027028c787819901aa099c0f48ea0801f3a841018fb3034a005a000c0ab000100260a18c2a80071b343658dd101ba0c2c807824c80030004001813f0312043407580f90085000e0048001001e03e4001400f82aa03ac33d84e1031a0554004800f28362162004c009002606340788015003a006200ac0010012004c0c680f102aa03ac33d801501c900760aa815a802b138c270812707f20eb45268a73015229c2009c00901aa005400080f904ce004c00c80e529d200740b98e96803b090c115823d0cce1bc200cc00104ce03e400c8235030a3a5a00cc00101f221240278e9704a64fba00ac183095e12b46de8001002a03c448240158002099c0c280408013051407580ed0d960024228818309c219fc0f140098002051407680f104ce086c07c80090026005477e8eab010207a425f9338802b086c0c9857303ee0862009c00104ce00cc07c857d27aa3a9c0238e968013035c000814501da03c41338009002604c45c4809c80270d0c071814501d61b2c09d828906e10026071814501d61b2c10d800101f2004c00482448027051407586cb01da000409884ab25c2052c188400988de004a000c001028a002407586cb0d9a085400a8371068a0272004c14501d6086c01e80028003005402c801d005e40dc00080e10452053408e91d9044e) (q (ReplayFast.packedGroup 4 0x6000813d0006065c06a8005005a0774270812707f207ec00b81f4800b0004001819701aa083c0fd81f5041a132c3238227270e21743fd8f8300524ad2000c0ab000600140b5867b027e000427140058032006c005820f0332003c016808b03ba003476d802103a6089c09a8949040201cc801889b002a423407f8004802b002c2ad802a801f002c10780190aee0ccc2ab8015001e5684064807300ad003e005820f0aae15dc1998019002a006c0bb901d01c2003a00ac00b041e066400d80270042137467b81d3044e00ac75b8877253a0a5c2ff80148033002c2bb84e109d200b40108333041e06642ab8cf703863d2a005c211001608ea00bc6e1044d002e10880a70016002410880a7013e513410780030b264ec400b801303ba457c07181a9003e089c310828d00f2119a00bc009014e058c01082048007001c01780170006002e012801309d1000e01786cb0d9a085404e8039004603540088003001600740aa8017003200c411280c3203a15cc23581ef061a183c0574031805e1b2c3668215013a008c005801d002e0f5ca768e810165006601786cb0d9a085404e80390046005c06880e10452030c1eb8887233a02ca005c02f0d9a00743658017003206c46de818303b6035c06880e10452109c7798007013a002c01a83d70186) (ReplayFast.packedGroup 1 0x3800100060822000c0110002002400585770156007c00981dd09d20ccc012809f0175)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37768 : (runProg 6 (evenMask 217) (s37768,get4 s37768 0) p37768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h31 h40 h52 h56 h63 h64 h76 h84 h90 h102 h106 h107 h110 h117 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u95 := (R u31 Z1553 31)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37768 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z780 u12 12),Z4964,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1734 u42 42),Z5645,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2651,(R Z7256 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z164,Z4098,Z164,Z164⟩,⟨Z943,(R Z5108 u84 84),Z943,Z943⟩,⟨(R u40 Z1925 40),Z6741,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2962 121),Z7476,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4342,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R Z5249 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2247,Z6884,Z2247,Z2247⟩,⟨Z3373,(R Z7696 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z599,(R Z4531 u102 102),Z599,Z599⟩,⟨(R u76 Z1439 76),Z5494,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u40 Z2463 40),(R Z7036 u52 52),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z801 76),(R Z4991 u102 102),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1788,Z5688,Z1788,Z1788⟩,⟨(R (R Z2715 u84 84) u120 120),Z7314,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z264,(R Z4140 u84 84),Z264,Z264⟩,⟨Z1044,(R Z5132 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1995 7),Z6780,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7519,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4398,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u56 Z1195 56),(R Z5283 u107 107),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u76 Z2287 76),Z6905,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3422,(R (R Z7746 u28 28) u52 52),Z3422,Z3422⟩⟩,⟨⟨Z651,Z4623,Z651,Z651⟩,⟨(R u126 Z1542 126),Z5527,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2515 57),Z7100,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),Z5030,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1825 40),(R Z5790 u107 107),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7400,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4181 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1082,(R Z5167 u84 84),Z1082,Z1082⟩,⟨(R u56 (R u40 Z2046 40) 56),Z6815,(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R Z3120 u122 122),Z7580,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z515 u12 12),Z4440,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5426,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6948,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3470,(R (R Z7768 u28 28) u52 52),Z3470,Z3470⟩⟩,⟨⟨Z680,Z4686,Z680,Z680⟩,⟨(R u31 Z1614 31),Z5567,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7157,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4054,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z897,(R Z5071 u84 84),Z897,Z897⟩,⟨Z1864,Z5841,Z1864,Z1864⟩,⟨(R u117 Z2864 117),(R Z7442 u52 52),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4227,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1118,Z5217,Z1118,Z1118⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6845 u28 28),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3318,Z7629,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z582 76),Z4486,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1369,(R Z5456 u102 102),Z1369,Z1369⟩,⟨(R u63 Z2418 63),(R Z6994 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3519,(R Z7849 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),Z4923,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z5603 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2625,(R Z7217 u28 28),Z2625,Z2625⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z784 u12 12),(R Z4970 u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u106 Z1740 106),(R Z5657 u102 102),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2658,(R Z7276 u52 52),Z2658,Z2658⟩⟩,⟨⟨(R u76 Z185 76),Z4114,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z966 u84 84),(R Z5115 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1935 40),Z6751,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7486 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z386 u104 104),Z4350,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1158 71),Z5253,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6888,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3380,Z7715,Z3380,Z3380⟩⟩,⟨⟨Z623,(R Z4547 u102 102),Z623,Z623⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5510 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2477 u64 64),(R Z7058 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,Z4997,Z811,Z811⟩,⟨Z1794,Z5700,Z1794,Z1794⟩,⟨(R u117 Z2748 117),(R Z7333 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z270,(R (R Z4148 u84 84) u102 102),Z270,Z270⟩,⟨Z1051,(R (R Z5140 u84 84) u102 102),Z1051,Z1051⟩,⟨(R u71 Z2018 71),Z6789,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7527 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z446 26),Z4415,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1203,Z5292,Z1203,Z1203⟩,⟨Z2304,Z6920,Z2304,Z2304⟩,⟨Z3428,(R Z7751 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z657,Z4642,Z657,Z657⟩,⟨(R u31 Z1555 31),(R Z5535 u102 102),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7121,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,Z5045,Z864,Z864⟩,⟨Z1833,(R Z5797 u107 107),Z1833,Z1833⟩,⟨(R u62 Z2790 62),(R Z7409 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4195,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1099,(R Z5176 u84 84),Z1099,Z1099⟩,⟨Z2083,(R Z6829 u28 28),Z2083,Z2083⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z7587,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),Z4446,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1279 121),(R Z5434 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2351 62),Z6964,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3489,Z7802,Z3489,Z3489⟩⟩,⟨⟨Z689,(R Z4904 u84 84),Z689,Z689⟩,⟨Z1649,Z5579,Z1649,Z1649⟩,⟨Z2590,Z7189,Z2590,Z2590⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4066,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z913 u84 84),(R (R Z5091 u84 84) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1868,Z6715,Z1868,Z1868⟩,⟨(R u56 (R u40 Z2894 40) 56),(R Z7449 u28 28),(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4234,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1124,(R Z5224 u102 102),Z1124,Z1124⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6859,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3324,(R Z7645 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z587 76),Z4494,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1377,(R Z5462 u102 102),Z1377,Z1377⟩,⟨Z2431,(R (R Z6999 u28 28) u52 52),Z2431,Z2431⟩,Z3528⟩,⟨⟨(R u7 Z723 7),Z4929,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R Z5619 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u52 52),(R Z7238 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3828,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z790 76),Z4974,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1754,(R Z5673 u107 107),Z1754,Z1754⟩,⟨Z2663,Z7289,Z2663,Z2663⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4123 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z971,(R Z5120 u84 84),Z971,Z971⟩,⟨Z1977,Z6760,Z1977,Z1977⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7494,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4374,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R Z5261 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u106 Z2279 106),Z6893,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3386,(R Z7728 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z631,(R Z4595 u107 107),Z631,Z631⟩,⟨(R (R Z1496 u95 95) u125 125),Z5515,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2499,Z7074,Z2499,Z2499⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z825 1),(R Z5005 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1815 u107 107),(R (R Z5723 u102 102) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2761 117),Z7350,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z294,(R Z4163 u84 84),Z294,Z294⟩,⟨(R u117 Z1058 117),(R (R Z5146 u84 84) u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2023 71),(R Z6796 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3104,Z7548,Z3104,Z3104⟩⟩,⟨⟨(R u106 Z473 106),(R Z4425 u102 102),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5301,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2318 u61 61),Z6928,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3445,(R Z7756 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z667,Z4651,Z667,Z667⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z5551 u107 107),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R u121 Z2547 121),(R Z7130 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3915,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z875 26),(R Z5060 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1847,(R Z5809 u107 107),Z1847,Z1847⟩,⟨(R u126 Z2816 126),Z7420,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4206,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,Z5208,Z1103,Z1103⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6835,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7593 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4462,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),Z5438,(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R u62 Z2364 62),(R Z6980 u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3501,Z7816,Z3501,Z3501⟩⟩,⟨⟨(R Z702 u110 110),(R Z4909 u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1653 u95 95),Z5591,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2602,Z7199,Z2602,Z2602⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4074,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R Z5096 u84 84),Z917,Z917⟩,⟨Z1893,Z6720,Z1893,Z1893⟩,⟨(R u57 Z2941 57),Z7464,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4315,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1128,(R Z5236 u102 102),Z1128,Z1128⟩,⟨Z2198,Z6865,Z2198,Z2198⟩,⟨Z3341,(R (R Z7650 u28 28) u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z591 76),Z4508,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1389 u95 95),(R Z5479 u107 107),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2451 u127 127),Z7018,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3534⟩,⟨⟨(R u71 Z740 71),Z4935,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z5626,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2642,Z7244,Z2642,Z2642⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z797 76),Z4983,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1767,Z5680,Z1767,Z1767⟩,⟨Z2695,(R Z7297 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4135 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5127 u84 84) u102 102),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z6769 u28 28),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z3033 57),Z7514,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4387 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1187,(R Z5277 u107 107),Z1187,Z1187⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6898,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3413,(R Z7732 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z641,(R Z4604 u107 107),Z641,Z641⟩,⟨(R u126 Z1530 126),(R Z5523 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2504 u104 104) u110 110),Z7084,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3876,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R Z5023 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1819 40),(R Z5732 u102 102),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7379,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4168 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1070,(R (R Z5160 u84 84) u107 107),Z1070,Z1070⟩,⟨(R u56 (R u40 Z2036 40) 56),Z6807,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z3116,(R Z7562 u52 52),Z3116,Z3116⟩⟩,⟨⟨(R u106 Z484 106),(R Z4435 u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1235,(R Z5422 u107 107),Z1235,Z1235⟩,⟨Z2332,Z6939,Z2332,Z2332⟩,⟨Z3454,(R (R Z7764 u28 28) u52 52),Z3454,Z3454⟩⟩,⟨⟨(R Z676 u30 30),Z4667,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5559,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2560,Z7151,Z2560,Z2560⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3947,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z881 26),(R Z5065 u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1854,Z5823,Z1854,Z1854⟩,⟨(R u56 Z2832 56),(R Z7434 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z327 71),Z4221,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1109,(R Z5213 u107 107),Z1109,Z1109⟩,⟨(R u106 Z2164 106),(R Z6840 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u126 Z3303 126),Z7614,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4478 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5447,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u63 Z2404 63),Z6988,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3510,(R Z7830 u52 52),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z707 7),(R Z4914 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1657 u95 95),(R (R Z5599 u102 102) u107 107),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R Z2610 u122 122),Z7204,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3727⟩⟩,⟨⟨⟨Z141,(R Z4087 u107 107),Z141,Z141⟩,⟨Z938,(R Z5103 u84 84),Z938,Z938⟩,⟨(R u117 Z1909 117),Z6732,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2955 121),Z7471,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4326 u102 102),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5241,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2210,(R Z6879 u52 52),Z2210,Z2210⟩,⟨Z3355,(R Z7691 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z595 76),(R Z4526 u102 102),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1393 u95 95),Z5486,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u40 Z2456 40),Z7031,(R u40 Z2456 40),(R u40 Z2456 40)⟩,Z3550⟩,⟨⟨Z758,(R Z4955 u102 102),Z758,Z758⟩,⟨Z1712,Z5633,Z1712,Z1712⟩,⟨Z2646,(R Z7250 u28 28),Z2646,Z2646⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z781 u12 12),Z4966,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1735,(R (R Z5654 u102 102) u107 107),Z1735,Z1735⟩,⟨Z2652,Z7271,Z2652,Z2652⟩⟩,⟨⟨(R Z166 u12 12),Z4099,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z954,(R Z5109 u84 84),Z954,Z954⟩,⟨(R u40 Z1926 40),Z6744,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u121 Z2963 121),Z7483,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4343,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5250,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2248,Z6885,Z2248,Z2248⟩,⟨Z3375,Z7705,Z3375,Z3375⟩⟩,⟨⟨Z609,(R Z4534 u102 102),Z609,Z609⟩,⟨(R (R Z1442 u84 84) u90 90),Z5497,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u40 Z2465 40),Z7042,(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z802 76),(R Z4993 u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1790,Z5691,Z1790,Z1790⟩,⟨(R (R Z2717 u84 84) u120 120),Z7316,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z267,(R Z4142 u84 84),Z267,Z267⟩,⟨(R Z1046 u53 53),(R Z5133 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1996 7),Z6782,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R Z7520 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),Z4399,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u56 Z1197 56),Z5285,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u76 Z2288 76),Z6906,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3424,(R Z7747 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z652,Z4624,Z652,Z652⟩,⟨(R u126 Z1546 126),Z5530,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2516 57),Z7104,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),Z5034,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,(R Z5791 u107 107),Z1827,Z1827⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7404,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4182 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1083,(R Z5170 u84 84),Z1083,Z1083⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z6816 u52 52),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R Z3121 u122 122),Z7581,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z517 u12 12),Z4442,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1274 121),Z5429,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6953,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3471,Z7799,Z3471,Z3471⟩⟩,⟨⟨Z681,Z4687,Z681,Z681⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5570,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u58 58),Z7167,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4055,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z909,(R Z5088 u84 84),Z909,Z909⟩,⟨(R Z1865 u104 104),Z5845,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7443,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4229,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1119,Z5220,Z1119,Z1119⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z6846 u28 28) u52 52),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3319,(R Z7630 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z583 76),Z4488,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1370,(R Z5457 u102 102),Z1370,Z1370⟩,⟨(R u63 Z2420 63),(R Z6995 u28 28),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3521,(R Z7851 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4924,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u1 Z1672 1),(R Z5606 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,Z7220,Z2629,Z2629⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z785 76),Z4971,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u106 Z1746 106),(R Z5658 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2660,Z7277,Z2660,Z2660⟩⟩,⟨⟨(R Z190 u84 84),Z4115,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z967 u84 84),(R (R Z5116 u84 84) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1937 40),Z6753,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z3020 57),(R Z7488 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,Z4351,Z387,Z387⟩,⟨(R u71 Z1161 71),Z5256,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6889,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3382,(R Z7716 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z625,(R Z4548 u102 102),Z625,Z625⟩,⟨Z1481,(R Z5512 u107 107),Z1481,Z1481⟩,⟨Z2486,Z7061,Z2486,Z2486⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z5000,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,(R (R Z5718 u102 102) u107 107),Z1797,Z1797⟩,⟨(R u117 Z2755 117),Z7337,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z285,(R (R Z4154 u84 84) u107 107),Z285,Z285⟩,⟨(R u117 Z1053 117),(R (R Z5141 u84 84) u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2019 71),(R Z6791 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7528 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4422,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1210,Z5293,Z1210,Z1210⟩,⟨Z2306,(R Z6922 u28 28),Z2306,Z2306⟩,⟨Z3430,(R (R Z7752 u28 28) u52 52),Z3430,Z3430⟩⟩,⟨⟨Z659,Z4643,Z659,Z659⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5536 u102 102),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u121 Z2541 121),Z7124,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z866 26),Z5049,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u40 Z1836 40),(R Z5800 u107 107),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u62 Z2792 62),Z7412,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4199,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1100 u30 30),(R Z5178 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2095 57),Z6831,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3201 126),(R Z7589 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z531,Z4447,Z531,Z531⟩,⟨(R u121 Z1280 121),Z5435,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2356 62),(R Z6969 u52 52),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3495,Z7812,Z3495,Z3495⟩⟩,⟨⟨Z692,(R Z4906 u84 84),Z692,Z692⟩,⟨Z1650,(R Z5587 u102 102),Z1650,Z1650⟩,⟨Z2596,Z7191,Z2596,Z2596⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4067,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5093 u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1869 u104 104),Z6716,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7450 u28 28),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4235,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1125,Z5227,Z1125,Z1125⟩,⟨Z2191,Z6860,Z2191,Z2191⟩,⟨Z3326,(R Z7646 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z588 76),Z4495,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1381,(R Z5474 u107 107),Z1381,Z1381⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7000 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3530⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4930,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u65 Z1695 65),(R Z5620 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2635 u52 52),Z7240,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z791 76),Z4977,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u106 Z1758 106),(R Z5674 u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2664,(R Z7292 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4130 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,(R Z5121 u84 84),Z973,Z973⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6761,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7497,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4375,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R Z5262 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u106 Z2280 106),Z6894,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3388,Z7729,Z3388,Z3388⟩⟩,⟨⟨Z632,(R Z4598 u107 107),Z632,Z632⟩,⟨(R (R Z1497 u95 95) u125 125),Z5516,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R Z2501 u104 104) u110 110),Z7075,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z827 1),(R Z5006 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1816 u107 107),(R Z5725 u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2764 117),(R Z7355 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4164 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u117 Z1062 117),(R (R Z5157 u84 84) u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2024 u104 104),Z6799,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3106,Z7549,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z477 76),(R Z4426 u102 102),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5305,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2319 u61 61),Z6929,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3446,(R (R Z7757 u28 28) u52 52),Z3446,Z3446⟩⟩,⟨⟨Z670,Z4654,Z670,Z670⟩,⟨(R u31 Z1564 31),(R Z5552 u107 107),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u121 Z2548 121),(R (R Z7135 u28 28) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3923,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z877,(R Z5061 u84 84),Z877,Z877⟩,⟨Z1848,Z5817,Z1848,Z1848⟩,⟨Z2825,(R Z7421 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),Z4207,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1105,Z5209,Z1105,Z1105⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6836,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7594 u28 28),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u76 Z575 76),Z4463,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5443 u102 102),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2368 62),(R Z6982 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3503,Z7827,Z3503,Z3503⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4910 u84 84) u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1654 u95 95),Z5592,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2605,(R Z7200 u52 52),Z2605,Z2605⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4078 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z924,(R Z5097 u84 84),Z924,Z924⟩,⟨(R Z1894 u53 53),Z6724,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2946 57),Z7465,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4318,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,(R Z5238 u107 107),Z1129,Z1129⟩,⟨Z2204,Z6866,Z2204,Z2204⟩,⟨Z3351,Z7672,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4518 u102 102) u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1390 u95 95),Z5481,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7020 u52 52),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3545⟩,⟨⟨(R u71 Z742 71),Z4952,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z5627,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2643,Z7245,Z2643,Z2643⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z798,Z4984,Z798,Z798⟩,⟨Z1773,Z5681,Z1773,Z1773⟩,⟨Z2700,Z7300,Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4136 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5129 u84 84) u107 107),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),Z6772,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z7515,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4390,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1189 56),(R Z5278 u107 107),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z6899 u52 52),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3415,(R Z7741 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z644,(R Z4614 u107 107),Z644,Z644⟩,⟨(R u126 Z1535 126),Z5524,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2506 u104 104) u110 110),Z7088,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R Z5024 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R Z5736 u102 102),Z1820,Z1820⟩,⟨(R (R u117 Z2770 117) u125 125),Z7392,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4170 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,(R (R Z5163 u84 84) u107 107),Z1076,Z1076⟩,⟨(R u40 Z2041 40),(R Z6808 u28 28),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3117,(R Z7564 u52 52),Z3117,Z3117⟩⟩,⟨⟨Z493,(R Z4436 u107 107),Z493,Z493⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5423,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2334,Z6942,Z2334,Z2334⟩,⟨Z3456,(R Z7765 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z677 u30 30),Z4674,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z5560,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨Z2570,Z7154,Z2570,Z2570⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3967,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u26 Z882 26),(R Z5066 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1858,Z5826,Z1858,Z1858⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7436,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4222,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1114,Z5214,Z1114,Z1114⟩,⟨(R u106 Z2166 106),(R Z6841 u28 28),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u126 Z3306 126),Z7615,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4479 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1341,Z5448,Z1341,Z1341⟩,⟨(R u63 Z2407 63),Z6989,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3512,Z7831,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z710 7),(R Z4915 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1658,(R Z5600 u102 102),Z1658,Z1658⟩,⟨(R Z2611 u122 122),Z7212,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3729⟩⟩,⟨⟨⟨Z160,Z4091,Z160,Z160⟩,⟨Z940,(R (R Z5104 u84 84) u102 102),Z940,Z940⟩,⟨(R u117 Z1911 117),Z6733,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2956 121),(R Z7472 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4327 u102 102),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u7 Z1139 7),Z5242,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,Z6880,Z2212,Z2212⟩,⟨Z3357,(R Z7693 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z596 76),(R Z4527 u102 102),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u76 Z1426 76),Z5488,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2458,(R Z7032 u52 52),Z2458,Z2458⟩,Z3563⟩,⟨⟨Z774,Z4958,Z774,Z774⟩,⟨Z1713,Z5636,Z1713,Z1713⟩,⟨Z2647,(R Z7253 u28 28),Z2647,Z2647⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z782,Z4967,Z782,Z782⟩,⟨(R Z1736 u42 42),(R Z5655 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2656,Z7274,Z2656,Z2656⟩⟩,⟨⟨(R u76 Z178 76),Z4102,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z958,(R Z5110 u84 84),Z958,Z958⟩,⟨(R u40 Z1928 40),Z6745,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7484 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4346,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z5251,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2250,Z6886,Z2250,Z2250⟩,⟨Z3376,Z7708,Z3376,Z3376⟩⟩,⟨⟨Z620,(R Z4535 u102 102),Z620,Z620⟩,⟨Z1447,Z5501,Z1447,Z1447⟩,⟨(R u40 Z2469 40),Z7046,(R u40 Z2469 40),(R u40 Z2469 40)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z803 76),Z4995,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1791,Z5693,Z1791,Z1791⟩,⟨(R (R Z2718 u84 84) u120 120),Z7317,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z268,(R Z4144 u84 84),Z268,Z268⟩,⟨(R Z1047 u53 53),(R Z5136 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1997 7),(R Z6783 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7521,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z436,Z4402,Z436,Z436⟩,⟨(R u56 Z1200 56),Z5286,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2295,Z6910,Z2295,Z2295⟩,⟨Z3425,(R Z7748 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z653,Z4627,Z653,Z653⟩,⟨(R Z1547 u90 90),(R (R Z5533 u102 102) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u57 Z2522 57),(R Z7118 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z5036,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1829 40),(R Z5794 u107 107),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7405,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4183 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,(R Z5172 u84 84),Z1088,Z1088⟩,⟨(R u56 (R u40 Z2049 40) 56),Z6818,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R Z3123 u122 122),Z7584,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z518 u12 12),Z4443,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1276 121),Z5431,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6956,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3472,Z7800,Z3472,Z3472⟩⟩,⟨⟨Z683,Z4702,Z683,Z683⟩,⟨Z1643,Z5572,Z1643,Z1643⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z7168 u52 52),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3670⟩⟩,⟨⟨⟨Z87,Z4062,Z87,Z87⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5089 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1866 u104 104),Z5855,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u56 (R u40 Z2881 40) 56),(R Z7446 u28 28),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨(R u71 Z333 71),Z4230,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1121,Z5222,Z1121,Z1121⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6847 u28 28),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3321,Z7636,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z584 76),Z4490,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1375,(R Z5458 u102 102),Z1375,Z1375⟩,⟨Z2423,(R Z6997 u28 28),Z2423,Z2423⟩,⟨Z3524,(R Z7852 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),Z4925,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R Z5617 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z7224,Z2632,Z2632⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3826,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z787,Z4972,Z787,Z787⟩,⟨(R u106 Z1752 106),(R Z5661 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2661,Z7287,Z2661,Z2661⟩⟩,⟨⟨Z194,(R Z4121 u84 84),Z194,Z194⟩,⟨(R Z968 u84 84),(R (R Z5118 u84 84) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u40 Z1939 40),(R Z6754 u28 28),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u57 Z3021 57),Z7490,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4362,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R (R Z5259 u102 102) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2267 u12 12),Z6890,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3384,Z7717,Z3384,Z3384⟩⟩,⟨⟨Z628,(R Z4590 u107 107),Z628,Z628⟩,⟨Z1490,Z5513,Z1490,Z1490⟩,⟨Z2487,Z7064,Z2487,Z2487⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R (R Z5003 u102 102) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1813 u107 107),(R (R Z5719 u102 102) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2757 117),Z7339,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z287,(R Z4158 u84 84),Z287,Z287⟩,⟨Z1054,(R (R Z5142 u84 84) u102 102),Z1054,Z1054⟩,⟨(R u71 Z2021 71),Z6794,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3102,(R (R Z7529 u28 28) u52 52),Z3102,Z3102⟩⟩,⟨⟨(R u76 Z467 76),Z4423,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1222,Z5296,Z1222,Z1222⟩,⟨Z2310,Z6925,Z2310,Z2310⟩,⟨Z3441,(R Z7753 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z663,Z4644,Z663,Z663⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5537 u102 102),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u121 Z2542 121),(R Z7126 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z869 26),(R Z5058 u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1842 u52 52),(R Z5802 u107 107),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7413 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4203,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1101 u30 30),(R Z5181 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2099 57),Z6832,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3203 126),(R Z7590 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4450,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1282 u90 90),Z5436,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 Z2358 62),(R Z6972 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3498,(R Z7813 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R Z700 u110 110),(R Z4907 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1651,(R Z5589 u107 107),Z1651,Z1651⟩,⟨Z2598,(R Z7192 u28 28),Z2598,Z2598⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4070,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z915 u90 90),(R Z5094 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1870 u104 104),Z6717,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z2939 57),(R (R Z7451 u28 28) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4245,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1126,Z5228,Z1126,Z1126⟩,⟨Z2194,(R Z6861 u52 52),Z2194,Z2194⟩,⟨Z3328,(R Z7648 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z589 76),Z4506,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1387,(R Z5475 u107 107),Z1387,Z1387⟩,⟨(R Z2449 u107 107),Z7012,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3531⟩,⟨⟨(R u71 Z733 71),Z4931,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),(R Z5623 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2638 u52 52),Z7241,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z795 76),Z4979,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1761 u102 102),(R Z5675 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2665,Z7293,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4131 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z976,(R Z5122 u84 84),Z976,Z976⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6764,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7499 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4379 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R Z5263 u102 102),Z1182,Z1182⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6895,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3390,(R Z7730 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z635,(R Z4602 u107 107),Z635,Z635⟩,⟨(R Z1498 u125 125),Z5519,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2502 u104 104) u110 110),Z7078,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R Z5007 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),(R Z5726 u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7359 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4165 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u117 Z1064 117),(R (R Z5158 u84 84) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u56 (R u40 Z2033 40) 56),Z6802,(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨Z3114,(R Z7550 u52 52),Z3114,Z3114⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4427 u102 102),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5419,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2320 u61 61),Z6935,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3451,(R Z7758 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z673 u30 30),Z4655,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5554 u107 107),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7145,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3927,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z878 26),(R (R Z5062 u84 84) u102 102),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1852,Z5818,Z1852,Z1852⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7424 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4211 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1106,Z5210,Z1106,Z1106⟩,⟨(R u121 Z2126 121),(R Z6837 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7595 u28 28) u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4469 u102 102),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5445 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2401,Z6984,Z2401,Z2401⟩,⟨Z3505,(R Z7828 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4912 u84 84) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1655 u95 95),Z5593,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R Z2607 u122 122),Z7202,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4079 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z926,(R Z5100 u84 84),Z926,Z926⟩,⟨(R Z1895 u53 53),Z6727,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u57 Z2947 57),Z7467,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4319,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u7 Z1132 7),Z5239,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,(R Z6867 u52 52),Z2207,Z2207⟩,⟨Z3352,(R Z7689 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z593 76),(R Z4523 u102 102),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1391,Z5482,Z1391,Z1391⟩,⟨(R (R Z2453 u107 107) u127 127),Z7021,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3547⟩,⟨⟨(R u71 Z746 71),Z4953,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z5630,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2644,(R Z7246 u52 52),Z2644,Z2644⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3837,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z799,Z4985,Z799,Z799⟩,⟨Z1776,Z5685,Z1776,Z1776⟩,⟨Z2706,Z7303,Z2706,Z2706⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4138 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5130 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),Z6775,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),Z7516,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4391,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u56 Z1191 56),(R Z5279 u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2285,Z6900,Z2285,Z2285⟩,⟨Z3417,(R Z7742 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z646,(R Z4615 u107 107),Z646,Z646⟩,⟨(R u126 Z1536 126),Z5525,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2507,Z7092,Z2507,Z2507⟩,Z3616⟩⟩,⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨(R u65 Z849 65),(R Z5027 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z5741 u102 102),Z1822,Z1822⟩,⟨(R (R u117 Z2771 117) u125 125),Z7396,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4171 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,(R Z5165 u84 84),Z1077,Z1077⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6811,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R Z3118 u122 122),(R Z7568 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z512,Z4438,Z512,Z512⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5424,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2336,Z6943,Z2336,Z2336⟩,⟨Z3458,(R (R Z7766 u28 28) u52 52),Z3458,Z3458⟩⟩,⟨⟨(R Z678 u30 30),Z4675,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u31 Z1574 31),Z5564,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R (R Z2581 u52 52) u58 58),Z7155,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4050 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z884 26),(R Z5067 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1859,Z5830,Z1859,Z1859⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7437,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4223,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1115,Z5215,Z1115,Z1115⟩,⟨(R u106 Z2171 106),(R Z6842 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7616 u52 52),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4480 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u31 Z1358 31),Z5449,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2408,(R Z6990 u52 52),Z2408,Z2408⟩,⟨Z3515,(R Z7832 u52 52),Z3515,Z3515⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4916 u84 84),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1659,(R Z5601 u102 102),Z1659,Z1659⟩,⟨(R Z2612 u122 122),(R Z7213 u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3730⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4095,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z941,(R (R Z5106 u84 84) u107 107),Z941,Z941⟩,⟨(R u117 Z1914 117),(R Z6738 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2957 121),Z7473,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4334 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),Z5245,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2215,(R Z6881 u52 52),Z2215,Z2215⟩,⟨Z3359,(R Z7694 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z597 76),(R Z4528 u102 102),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1427,Z5489,Z1427,Z1427⟩,⟨(R u40 Z2459 40),Z7033,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3564⟩,⟨⟨Z778,Z4959,Z778,Z778⟩,⟨Z1718,Z5638,Z1718,Z1718⟩,⟨Z2648,(R Z7254 u28 28),Z2648,Z2648⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z783 u12 12),(R Z4968 u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1738 u42 42),(R Z5656 u102 102),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2657,Z7275,Z2657,Z2657⟩⟩,⟨⟨(R u76 Z182 76),Z4103,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z964 u84 84),(R Z5113 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1931,Z6750,Z1931,Z1931⟩,⟨Z3018,Z7485,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z368 71),Z4347,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5252,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2259,Z6887,Z2259,Z2259⟩,⟨Z3378,Z7714,Z3378,Z3378⟩⟩,⟨⟨Z621,(R Z4546 u102 102),Z621,Z621⟩,⟨(R u31 Z1461 31),Z5509,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u40 Z2472 40),Z7050,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z808,Z4996,Z808,Z808⟩,⟨Z1792,Z5696,Z1792,Z1792⟩,⟨(R u117 Z2746 117),(R Z7322 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z269,(R (R Z4146 u84 84) u102 102),Z269,Z269⟩,⟨(R Z1049 u53 53),(R (R (R Z5139 u84 84) u102 102) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2016 71),Z6786,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7524 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z440,Z4403,Z440,Z440⟩,⟨(R u56 Z1201 56),Z5290,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2297,Z6916,Z2297,Z2297⟩,⟨Z3427,(R Z7750 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z654,Z4631,Z654,Z654⟩,⟨(R u31 Z1554 31),(R Z5534 u102 102),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u121 Z2535 121),Z7120,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z859,Z5040,Z859,Z859⟩,⟨(R u40 Z1831 40),(R Z5796 u107 107),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u62 Z2789 62),Z7408,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4194,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1098 u30 30),(R Z5173 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u40 Z2052 40),Z6822,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u62 Z3191 62),(R Z7586 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z519,Z4445,Z519,Z519⟩,⟨(R u121 Z1277 121),(R Z5432 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6961 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3475,(R Z7801 u52 52),Z3475,Z3475⟩⟩,⟨⟨Z686,Z4703,Z686,Z686⟩,⟨Z1644,Z5575,Z1644,Z1644⟩,⟨Z2589,Z7173,Z2589,Z2589⟩,Z3675⟩⟩,⟨⟨⟨Z88,Z4063,Z88,Z88⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5090 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1867 u104 104),Z6713,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z7447 u28 28),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨Z334,Z4231,Z334,Z334⟩,⟨Z1123,Z5223,Z1123,Z1123⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6856,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3323,(R Z7641 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z586 76),Z4492,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1376,(R Z5459 u102 102),Z1376,Z1376⟩,⟨Z2429,(R Z6998 u28 28),Z2429,Z2429⟩,Z3527⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z4926 u102 102),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u65 Z1692 65),(R Z5618 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2633,Z7227,Z2633,Z2633⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3827,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z788,Z4973,Z788,Z788⟩,⟨(R u106 Z1753 106),(R Z5672 u107 107),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2662,(R Z7288 u52 52),Z2662,Z2662⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4122 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,(R Z5119 u84 84),Z969,Z969⟩,⟨Z1949,Z6757,Z1949,Z1949⟩,⟨(R u57 Z3022 57),(R Z7491 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4371,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R Z5260 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6891 u28 28),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3385,Z7727,Z3385,Z3385⟩⟩,⟨⟨Z629,(R Z4594 u107 107),Z629,Z629⟩,⟨(R (R Z1495 u95 95) u125 125),Z5514,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2490,(R Z7072 u28 28),Z2490,Z2490⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R Z5004 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,(R (R Z5720 u102 102) u107 107),Z1814,Z1814⟩,⟨(R u117 Z2758 117),Z7340,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z290,(R Z4162 u84 84),Z290,Z290⟩,⟨(R u117 Z1056 117),(R (R Z5143 u84 84) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2022 71),Z6795,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3103,(R Z7530 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4424,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R Z1229 u84 84),Z5298,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2316 u61 61),Z6926,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3443,(R Z7755 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z665,Z4650,Z665,Z665⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z5540 u102 102),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7129 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3903 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z873 26),(R Z5059 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1846,(R Z5805 u107 107),Z1846,Z1846⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7416,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4205,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1102 u30 30),(R Z5185 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6833,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 Z3208 126),(R Z7591 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z573 76),Z4451,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u26 Z1296 26),Z5437,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u62 Z2362 62),Z6976,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3500,(R Z7815 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R Z701 u110 110),(R Z4908 u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1652,Z5590,Z1652,Z1652⟩,⟨Z2599,Z7195,Z2599,Z2599⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4071,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5095 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,Z6719,Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z7461,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4247,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1127,Z5235,Z1127,Z1127⟩,⟨Z2196,Z6863,Z2196,Z2196⟩,⟨Z3335,(R Z7649 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z590 76),Z4507,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1388 u95 95),(R Z5476 u107 107),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7015,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3533⟩,⟨⟨(R u71 Z736 71),Z4932,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z5625,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2640,Z7242,Z2640,Z2640⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3832,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z796 76),(R Z4980 u102 102),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1765,(R Z5678 u107 107),Z1765,Z1765⟩,⟨Z2694,Z7295,Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4134 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,(R Z5125 u84 84),Z982,Z982⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6768,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z3032 57),(R Z7512 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4386 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1183,(R Z5266 u102 102),Z1183,Z1183⟩,⟨(R u106 Z2282 106),Z6897,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3412,Z7731,Z3412,Z3412⟩⟩,⟨⟨Z637,(R Z4603 u107 107),Z637,Z637⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5521 u102 102),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z2503 u110 110),Z7081,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R Z5010 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z5730 u102 102),Z1818,Z1818⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z7360 u28 28) u52 52),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4166 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u117 Z1067 117),(R (R Z5159 u84 84) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u40 Z2035 40),(R Z6804 u52 52),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3115,Z7561,Z3115,Z3115⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z4434 u107 107),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5420 u102 102),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2321 u61 61),(R Z6936 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3452,(R Z7763 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z675 u30 30),Z4666,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5557 u107 107),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7148,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3939 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z879 26),(R (R Z5064 u84 84) u107 107),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1853,Z5821,Z1853,Z1853⟩,⟨(R u56 Z2831 56),Z7427,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4219 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,(R Z5211 u102 102),Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z6838,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3302 126),(R Z7596 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4477 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5446,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2402,Z6985,Z2402,Z2402⟩,⟨Z3509,Z7829,Z3509,Z3509⟩⟩,⟨⟨Z705,(R Z4913 u84 84),Z705,Z705⟩,⟨(R Z1656 u95 95),Z5596,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R Z2608 u122 122),Z7203,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3725⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4086 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,(R Z5102 u84 84),Z935,Z935⟩,⟨(R Z1897 u53 53),Z6731,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7470,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4322,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z5240,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2208,Z6878,Z2208,Z2208⟩,⟨Z3353,(R Z7690 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z594 76),(R Z4524 u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1392 u95 95),Z5483,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2454,(R Z7025 u52 52),Z2454,Z2454⟩,Z3548⟩,⟨⟨(R u71 Z749 71),Z4954,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,Z5632,Z1706,Z1706⟩,⟨Z2645,Z7247,Z2645,Z2645⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z800,Z4989,Z800,Z800⟩,⟨Z1787,Z5687,Z1787,Z1787⟩,⟨(R (R Z2714 u84 84) u120 120),Z7309,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z247,(R Z4139 u84 84),Z247,Z247⟩,⟨Z1023,(R Z5131 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6779,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),Z7518,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4394,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1193,(R Z5280 u107 107),Z1193,Z1193⟩,⟨(R u76 Z2286 76),Z6903,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3420,(R Z7744 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z647,Z4622,Z647,Z647⟩,⟨(R u126 Z1541 126),Z5526,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2509 57),(R Z7097 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),Z5029,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1823 40),(R Z5745 u102 102),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2772,Z7398,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z309 7),(R Z4172 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,(R Z5166 u84 84),Z1079,Z1079⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6814,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R Z3119 u122 122),(R Z7578 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z514 u12 12),Z4439,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5425,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2339,Z6945,Z2339,Z2339⟩,⟨Z3469,(R Z7767 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z679,Z4685,Z679,Z679⟩,⟨Z1606,Z5566,Z1606,Z1606⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z7156 u52 52),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4052 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z887,(R Z5068 u84 84),Z887,Z887⟩,⟨Z1860,Z5838,Z1860,Z1860⟩,⟨(R u117 Z2863 117),Z7440,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4226,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1116,Z5216,Z1116,Z1116⟩,⟨(R u106 Z2177 106),(R Z6844 u28 28),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3317,Z7627,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z581 76),Z4482,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1365 u28 28),Z5452,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2413 63),(R Z6993 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3517,Z7837,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z714 7),(R Z4919 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R Z5602 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z7216,Z2613,Z2613⟩,Z3732⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4097,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z942,(R Z5107 u84 84),Z942,Z942⟩,⟨(R Z1919 u102 102),Z6740,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2961 121),Z7475,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4339,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5247 u102 102),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2242,Z6882,Z2242,Z2242⟩,⟨Z3372,(R (R Z7695 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z598 76),(R Z4530 u102 102),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u76 Z1430 76),Z5492,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2461,Z7035,Z2461,Z2461⟩,Z3566⟩,⟨⟨(R Z779 u12 12),Z4960,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1724,Z5641,Z1724,Z1724⟩,⟨Z2649,(R (R Z7255 u28 28) u52 52),Z2649,Z2649⟩,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37768 ok37768)
