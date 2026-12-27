import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s35971 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3482023) (lf 936845484885409800) (lf 155653)) (node (lf 56628003282983) (lf 1026906483659030556) (lf 999900283352629284) (lf 56628003282983)) (node (lf 14564270277) (lf 116554004594746) (lf 14564270277) (lf 14564270277)) (node (lf 69826438324303) (lf 1130525561656688652) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9887580933094851559428) (lf 136348502523944) (lf 7305676342096147333132) (lf 9887580933094851559428)) (node (lf 7449485359) (lf 109959619084328) (lf 972888582535184458) (lf 7449485359)) (node (lf 119311307530389) (lf 1026926275271098432) (lf 119311307530389) (lf 119311307530389)) (node (lf 206716307161176) (lf 138001460477984) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 696341) (lf 109960223211592) (lf 7305793440084505690132) (lf 696341)) (node (lf 135802505322663) (lf 864785693569187884) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825607806998102042) (lf 15033253984) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227927) (lf 1103503966308384816) (lf 3227927) (lf 3227927))) (node (node (lf 990878240020267148) (lf 819740897712603164) (lf 1071978764487606294) (lf 990878240020267148)) (node (lf 6644359235) (lf 900819986804178998) (lf 6644359235) (lf 6644359235)) (node (lf 1603340847750594628) (lf 136347495776346) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3277119) (lf 891794094777597960) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1204363) (lf 3416479) (lf 936856480001851400) (lf 1204363)) (node (lf 1333088032240467976) (lf 85770363551772) (lf 999900283486847014) (lf 1333088032240467976)) (node (lf 5436465223) (lf 136347495645242) (lf 5436465223) (lf 5436465223)) (node (lf 15906513073) (lf 1130511268542185492) (lf 15906513073) (lf 15906513073))) (node (node (lf 647215) (lf 1026915282100977708) (lf 891794094777614356) (lf 647215)) (node (lf 1450033) (lf 6040502312) (lf 7969930296323065118788) (lf 1450033)) (node (lf 47834326425623) (lf 954873077937373256) (lf 47834326425623) (lf 47834326425623)) (node (lf 893021) (lf 101166076616740) (lf 893021) (lf 893021))) (node (node (lf 2214780949) (lf 16644104312) (lf 96760244731926) (lf 2214780949)) (node (lf 32439015923739) (lf 126455380754476) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909938767) (lf 1117009263874195540) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178785) (lf 1130534361105285182) (lf 3178785) (lf 3178785))) (node (node (lf 14966579355) (lf 774704903854850076) (lf 101166075904032) (lf 14966579355)) (node (lf 11953940559313576148996) (lf 8486457137089800208438) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61029808136231) (lf 1117019159479009382) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490121) (lf 114354578178056) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630683653) (lf 9060728843) (lf 6124985642184786214924) (lf 4630683653)) (node (lf 26941055131661) (lf 12214255656) (lf 7969849217236121141290) (lf 26941055131661)) (node (lf 14966972615) (lf 109964048269376) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 16845832214) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 1105978) (lf 747678904554356756) (lf 1187857)) (node (lf 864788446912544912) (lf 123153758814248) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120901719) (lf 9150593976835685220424) (lf 8120901719) (lf 8120901719)) (node (lf 14093884496544902529086) (lf 138001058676774) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50029725442067) (lf 136348502523990) (lf 882796790993436694) (lf 50029725442067)) (node (lf 96111964126363120197550110) (lf 94565114265644) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690051161) (lf 116556689129556) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162411) (lf 1130534361910591562) (lf 3162411) (lf 3162411))) (node (node (lf 2886000675) (lf 85769020981276) (lf 114361557975072) (lf 2886000675)) (node (lf 56630687948871) (lf 8486529194683838267446) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892581) (lf 138000118136840) (lf 1892581) (lf 1892581)) (node (lf 3490135) (lf 111055640723464) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4899020805) (lf 94560953106443) (lf 7010456379322219577356) (lf 4899020805)) (node (lf 103915728511141) (lf 136347495383080) (lf 8781623053369664536624) (lf 103915728511141)) (node (lf 5839167571) (lf 8265096213702441074752) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 138001058578458) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 8456192011) (lf 8191093040436098662420) (lf 5570207763)) (node (lf 1499191) (lf 819749698637578284) (lf 1499191) (lf 1499191)) (node (lf 123159866671304) (lf 14228111444) (lf 123159866671304) (lf 123159866671304)) (node (lf 3383707) (lf 1130511270018580522) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 123153758814219) (lf 122058139484182) (lf 15944730714125)) (node (lf 175926222913568) (lf 900819985864540214) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709958095064) (lf 126450951569494) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375413) (lf 765688905285599240) (lf 3375413) (lf 3375413))) (node (node (lf 3020234789) (lf 10469720092) (lf 999913472794427424) (lf 3020234789)) (node (lf 48933166964745) (lf 109956934729786) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076801067) (lf 134705073340424) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391845) (lf 792724797103849480) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 108863999754248) (lf 286739)) (node (lf 88859811120685952419553286) (lf 1008892084881145884) (lf 7969885242734605287460) (lf 88859811120685952419553286)) (node (lf 58829979639883) (lf 116555346772026) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503584176538449985582) (lf 137998641578004) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 6346382602072256233604) (lf 94561892663307) (lf 7969786150348663422988) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 15033172008) (lf 7305793463174249873470) (lf 4228243495)) (node (lf 121510599237781) (lf 1035933475868033088) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130777) (lf 138002265882656) (lf 16712130777) (lf 16712130777))) (node (node (lf 85771907383428) (lf 109960223342664) (lf 7969885233938512265236) (lf 85771907383428)) (node (lf 1107986675685277862) (lf 7822320301741961707564) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6241869853) (lf 15301689444) (lf 6241869853) (lf 6241869853)) (node (lf 3424537) (lf 138001998348358) (lf 3424537) (lf 3424537))) (node (node (lf 1302559) (lf 10469310492) (lf 855768595756744730) (lf 1302559)) (node (lf 13624713411) (lf 900819988146356278) (lf 13624713411) (lf 13624713411)) (node (lf 1603340847750348836) (lf 1026943867457142880) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3408193) (lf 999880487445102600) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3539325) (lf 936857579513495560) (lf 1597587)) (node (lf 58827831877675) (lf 864785690750451752) (lf 7969876236634862157862) (lf 58827831877675)) (node (lf 6375989323) (lf 123152416636986) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 1130525562193559572) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 864791188308672523) (lf 6051225691885624573972) (lf 1433745)) (node (lf 35737416572945) (lf 7114244136) (lf 7969930297422576746566) (lf 35737416572945)) (node (lf 103367511432038939215151174) (lf 954873080621727816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056381) (lf 1103490771363348516) (lf 2056381) (lf 2056381))) (node (node (lf 5972959255) (lf 1008922873824018516) (lf 108856349032470) (lf 5972959255)) (node (lf 11585104749883086422042) (lf 954857684774584364) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364418639) (lf 1035944469373599828) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293473) (lf 1130525565414785092) (lf 3293473) (lf 3293473))) (node (node (lf 6509830175) (lf 774704904928591900) (lf 101166210138144) (lf 6509830175)) (node (lf 1026937276696404162) (lf 1026920777310191670) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13208400238163494748198) (lf 134700106678280) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211601) (lf 84664543035400) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221601413) (lf 85765799510027) (lf 7969660049559096819724) (lf 13221601413)) (node (lf 59926672416781) (lf 1008906378532012072) (lf 855785096081817648) (lf 59926672416781)) (node (lf 1712209) (lf 9150485886046581620800) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 138001997414422) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 5771837451) (lf 882786895388737556) (lf 2214731785)) (node (lf 417827) (lf 125352782102568) (lf 417827) (lf 417827)) (node (lf 66526426865737) (lf 1035937872572366920) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 1103490771497566246) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 123151745499143) (lf 792726996127137814) (lf 85232590831888008332066826)) (node (lf 106115691372719) (lf 9150593961442522431532) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018337) (lf 126450683035734) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309867) (lf 1130534362313244752) (lf 3309867) (lf 3309867))) (node (node (lf 11208532131) (lf 864776896133988380) (lf 972881979022753824) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 100064014712886) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892553) (lf 16845832200) (lf 1892553) (lf 1892553)) (node (lf 3490139) (lf 130849265942536) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4899282953) (lf 109960223064104) (lf 7969687071156861091852) (lf 4899282953)) (node (lf 103915460010125) (lf 954868679756480552) (lf 936853188446388286) (lf 103915460010125)) (node (lf 14295916739) (lf 1026926274868330560) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 1130514567479771162) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422773267) (lf 105558888153099) (lf 8781397857995132813332) (lf 3422773267)) (node (lf 34638307581975) (lf 94564040261676) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454554312) (lf 15435874390) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178765) (lf 1130522265135022122) (lf 3178765) (lf 3178765))) (node (node (lf 10478164982626875818004) (lf 125353386295396) (lf 936856480001851414) (lf 10478164982626875818004)) (node (lf 106115557171377) (lf 1026920777309962294) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859683) (lf 8456585302) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 891789696731021320) (lf 3506485) (lf 3506485))) (node (node (lf 6778298373) (lf 10469851164) (lf 7305658340891777351716) (lf 6778298373)) (node (lf 48933703852041) (lf 109958276907066) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288176133265261609002) (lf 137998104707084) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539301) (lf 891803990382395400) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 122058139484168) (lf 1106053)) (node (lf 1035923583015338118) (lf 85770363420700) (lf 8191327236412815376420) (lf 1035923583015338118)) (node (lf 12175328519692063694858) (lf 125351037157434) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131407076245678) (lf 1103472078591655956) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 774704907278172292) (lf 954857684640038923) (lf 693635708220522516) (lf 774704907278172292)) (node (lf 11879702695) (lf 16643981352) (lf 8781541996272953114686) (lf 11879702695)) (node (lf 9003002018649834406036) (lf 13422477384) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121531563521802424) (lf 138004682096672) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 954848892909928580) (lf 1106006) (lf 8191327227616722354196) (lf 954848892909928580)) (node (lf 12886417590) (lf 8486403088396713525292) (lf 12886417590) (lf 12886417590)) (node (lf 15101305045) (lf 136354877866086) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 138003608961118) (lf 3244315) (lf 3244315))) (node (node (lf 6375612447) (lf 1008892084880736284) (lf 7969732114849716273178) (lf 6375612447)) (node (lf 14161600707) (lf 12214550582) (lf 14161600707) (lf 14161600707)) (node (lf 15906676901) (lf 9150621011627589025888) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 90162369576968) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3441023) (lf 972891874627551240) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 1008900880973791272) (lf 7969930279830390702118) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 125351439925306) (lf 7449862223) (lf 7449862223)) (node (lf 1007699) (lf 16844587030) (lf 1007699) (lf 1007699))) (node (node (lf 1695883) (lf 100064618561590) (lf 828747003763834900) (lf 1695883)) (node (lf 11215908654132681310224) (lf 125351037190184) (lf 8191327257303536304202) (lf 11215908654132681310224)) (node (lf 48934106603593) (lf 109958277021768) (lf 48934106603593) (lf 48934106603593)) (node (lf 1941725) (lf 1130517866685792292) (lf 1941725) (lf 1941725))) (node (node (lf 5972860937) (lf 116556688949259) (lf 130849265942550) (lf 5972860937)) (node (lf 105565801250972) (lf 1008900880974135340) (lf 105565801250972) (lf 105565801250972)) (node (lf 105785658223678075989245982) (lf 8412724220483030745172) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162407) (lf 1130517868967493702) (lf 3162407) (lf 3162407))) (node (node (lf 4362346513) (lf 100066027552796) (lf 101166478606368) (lf 4362346513)) (node (lf 1026937276495052932) (lf 1008906378532306998) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 16844505096) (lf 16040911047) (lf 16040911047)) (node (lf 3375445) (lf 972862187813158920) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1105927) (lf 954848888546885643) (lf 792710503452557324) (lf 1105927)) (node (lf 11068532857727317475340) (lf 100064014286888) (lf 1071957878195994672) (lf 11068532857727317475340)) (node (lf 12396644407632502259728) (lf 12885639232) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056371) (lf 138003205521430) (lf 2056371) (lf 2056371))) (node (node (lf 5436088337) (lf 126452897726522) (lf 999880487445200916) (lf 5436088337)) (node (lf 3959840787) (lf 8456585256) (lf 3959840787) (lf 3959840787)) (node (lf 6510288969) (lf 1117002667207360584) (lf 6510288969) (lf 6510288969)) (node (lf 3252619) (lf 1103500667102363686) (lf 3252619) (lf 3252619))) (node (node (lf 711654513434574986) (lf 9060565082) (lf 972874282441244694) (lf 711654513434574986)) (node (lf 105565935485086) (lf 9150611975841031946284) (lf 105565935485086) (lf 105565935485086)) (node (lf 12986944728738600517664) (lf 1026943867054456918) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440941) (lf 1130534362850115672) (lf 3440941) (lf 3440941))) (node (node (lf 11476983971) (lf 7822320292945868685340) (lf 999906875724562464) (lf 11476983971)) (node (lf 1035941177416278150) (lf 105559156588602) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16711983305) (lf 138001863180296) (lf 16711983305) (lf 16711983305)) (node (lf 3318163) (lf 101166075904008) (lf 3318163) (lf 3318163)))) (node (node (node (lf 352267) (lf 116553870016523) (lf 747674506507845644) (lf 352267)) (node (lf 8707655931444491223180) (lf 1035933474257109032) (lf 936856486981271620) (lf 8707655931444491223180)) (node (lf 51132995624981) (lf 1026926274868363328) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798679) (lf 1130534358689366042) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 1026926277217255488) (lf 7969786154746709934100) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 94566456180780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398212635) (lf 15033172058) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293453) (lf 1130507971886301232) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 126452293746699) (lf 936857579513495574) (lf 86322065875085)) (node (lf 106115624272048) (lf 100064014319670) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181492323) (lf 123152416637018) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 693635708220506120) (lf 3424567) (lf 3424567))) (node (node (lf 94569074278532) (lf 954848888949997596) (lf 828759099465662500) (lf 94569074278532)) (node (lf 114912455614661) (lf 704570) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742765) (lf 1130494775330652172) (lf 7315742765) (lf 7315742765)) (node (lf 3457383) (lf 792726996127137800) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 972881979022753800) (lf 1597573)) (node (lf 26940786663461) (lf 1026906484061798428) (lf 7969786164642314584102) (lf 26940786663461)) (node (lf 13624688778) (lf 123151745499194) (lf 13624688778) (lf 13624688778)) (node (lf 1958065) (lf 1130500273425743892) (lf 1958065) (lf 1958065))) (node (node (lf 647179) (lf 94564040146955) (lf 792714901499068436) (lf 647179)) (node (lf 16040452267) (lf 1008922871206674472) (lf 8781623061066245931070) (lf 16040452267)) (node (lf 52232775721031) (lf 126457259802696) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007707) (lf 1130496975964553252) (lf 1007707) (lf 1007707))) (node (node (lf 3691241495) (lf 15301640203) (lf 891797393312530454) (lf 3691241495)) (node (lf 16644571321) (lf 11543429164) (lf 16644571321) (lf 16644571321)) (node (lf 53332690034775) (lf 16644030584) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391773) (lf 1130517868430622782) (lf 3391773) (lf 3391773))) (node (node (lf 4228112407) (lf 85770363011100) (lf 7969849208440028119066) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 136351656640566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1117015861346893920) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 104457765568520) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 85770966892555) (lf 1071978764487606280) (lf 1409392645)) (node (lf 94569476931722) (lf 94566456066088) (lf 7969786166841337839658) (lf 94569476931722)) (node (lf 16040730831) (lf 126452293746746) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 137999849668630) (lf 679987) (lf 679987))) (node (node (lf 1433759) (lf 100064618856502) (lf 7674539170375017906196) (lf 1433759)) (node (lf 106114751766673) (lf 1026943867054456872) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769431) (lf 1035937872303833160) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826975227967) (lf 1130534359360454692) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1261056276323024904) (lf 125351037157387) (lf 101166075904022) (lf 1261056276323024904)) (node (lf 69823350956087) (lf 94566456410156) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160269275294) (lf 9150611997831264501844) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309863) (lf 1130534361642156102) (lf 3309863) (lf 3309863))) (node (node (lf 87046201075363972919820304) (lf 85767678803996) (lf 972874282441244704) (lf 87046201075363972919820304)) (node (lf 56629748359235) (lf 8412724203990356328502) (lf 56629748359235) (lf 56629748359235)) (node (lf 127008828350631) (lf 134701180551176) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490133) (lf 12348293128) (lf 3490133) (lf 3490133)))) (node (node (node (lf 581639) (lf 1035913685262712860) (lf 6051225687487578062860) (lf 581639)) (node (lf 130304007577771) (lf 6040272936) (lf 7674737344151785357360) (lf 130304007577771)) (node (lf 14027399313) (lf 12885770304) (lf 14027399313) (lf 14027399313)) (node (lf 9224480056518695862450) (lf 1130493676758532122) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027202705) (lf 9329000506) (lf 7305649324896429572116) (lf 14027202705)) (node (lf 20669939748) (lf 819749695953223724) (lf 20669939748) (lf 20669939748)) (node (lf 136904298930389) (lf 125358553464916) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 1130534359494672422) (lf 3350935) (lf 3350935))) (node (node (lf 86871821664394) (lf 8456454155) (lf 107764488110102) (lf 86871821664394)) (node (lf 35738356162593) (lf 1116987273641803820) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212113) (lf 1035953265466703958) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211569) (lf 693631310173929480) (lf 3211569) (lf 3211569))) (node (node (lf 15235113123) (lf 9150485866255372320796) (lf 999907975236206624) (lf 15235113123)) (node (lf 48933166964805) (lf 1116998268757737530) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030211084363) (lf 134704133701640) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490145) (lf 936838887815544840) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1400971) (lf 123151745089547) (lf 891789696731185164) (lf 1400971)) (node (lf 1433647) (lf 109957203165224) (lf 936857586492899398) (lf 1433647)) (node (lf 12544182333624451366932) (lf 105561572720704) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130743) (lf 138000118136864) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 105561572507659) (lf 936849887495585812) (lf 1220629)) (node (lf 105015777091751) (lf 864785692495446060) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961290) (lf 16643981402) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244303) (lf 1130514568956166192) (lf 3244303) (lf 3244303))) (node (node (lf 121506572230797) (lf 8456585227) (lf 972888576092618774) (lf 121506572230797)) (node (lf 5033730115) (lf 8486367065097252634678) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 125352782102618) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 792714901499052040) (lf 3440955) (lf 3440955))) (node (node (lf 1026915284114751620) (lf 9150539909450900865052) (lf 855785095276511268) (lf 1026915284114751620)) (node (lf 14027399367) (lf 15435874362) (lf 14027399367) (lf 14027399367)) (node (lf 15906676909) (lf 1130511268005314572) (lf 15906676909) (lf 15906676909)) (node (lf 3539307) (lf 972870983906312200) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 972874282441244680) (lf 286725)) (node (lf 56628540153895) (lf 85769021210652) (lf 1071957877390688292) (lf 56628540153895)) (node (lf 14564335817) (lf 116554273030202) (lf 14564335817) (lf 14564335817)) (node (lf 69826438324271) (lf 1130534357749841932) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9887652990688889487364) (lf 136348770959400) (lf 7969759128750899150860) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 14227767336) (lf 972891881070067792) (lf 3154468903)) (node (lf 121510330785941) (lf 1026926276613275712) (lf 121510330785941) (lf 121510330785941)) (node (lf 25233924214) (lf 138001863180320) (lf 25233924214) (lf 25233924214))) (node (node (lf 5704491029) (lf 1008916276754251848) (lf 7674728321559367811092) (lf 5704491029)) (node (lf 855785096552530086) (lf 9150449846254446313516) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1810525) (lf 136354475212896) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 1130525564072607792) (lf 3277079) (lf 3277079))) (node (node (lf 990895282651873428) (lf 85765799608348) (lf 738675003700281370) (lf 990895282651873428)) (node (lf 5570650179) (lf 900819987072614454) (lf 5570650179) (lf 5570650179)) (node (lf 1603340847750594596) (lf 8456585306) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3309887) (lf 909808493555515400) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335435) (lf 3441021) (lf 972885277557686280) (lf 1335435)) (node (lf 1333091880732508168) (lf 1116978477951549468) (lf 7969849215037097885734) (lf 1333091880732508168)) (node (lf 6376005711) (lf 8456454202) (lf 6376005711) (lf 6376005711)) (node (lf 1712305) (lf 1130512368053829652) (lf 1712305) (lf 1712305))) (node (node (lf 81605370723245044590002182) (lf 94566456066059) (lf 936830091722407956) (lf 81605370723245044590002182)) (node (lf 35737416622121) (lf 123151745466408) (lf 8191327254005001420868) (lf 35737416622121)) (node (lf 65427317907527) (lf 8265096218100487585864) (lf 65427317907527) (lf 65427317907527)) (node (lf 208915397443676) (lf 1103486373316771876) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1543675913) (lf 16643981323) (lf 12348293142) (lf 1543675913)) (node (lf 11585104751532957909034) (lf 11543593004) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451415) (lf 116556688965716) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211553) (lf 1103490773510832196) (lf 3211553) (lf 3211553))) (node (node (lf 14966841503) (lf 8264916049926136627228) (lf 891802890870751264) (lf 14966841503)) (node (lf 125908377182403) (lf 954863185017077814) (lf 125908377182403) (lf 125908377182403)) (node (lf 65427854647335) (lf 1117019159881777254) (lf 65427854647335) (lf 65427854647335)) (node (lf 3195211) (lf 118753161560072) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 85770966990876) (lf 828743704692031500) (lf 4630814725)) (node (lf 24741897609229) (lf 954863182198259752) (lf 8781541985277836836906) (lf 24741897609229)) (node (lf 16040714439) (lf 7822320312737077985344) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 138001460477974) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 475147) (lf 792714901499150356) (lf 1140957193)) (node (lf 1466419) (lf 1035953265466703912) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 1008916276150272072) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544902398014) (lf 1130507971215212582) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50031738724379) (lf 136348770959446) (lf 891803990382395414) (lf 50031738724379)) (node (lf 96114251527134608856825886) (lf 94566456442924) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690051153) (lf 1117009264277127252) (lf 53332690051153) (lf 53332690051153)) (node (lf 3195179) (lf 1103500669920936016) (lf 3195179) (lf 3195179))) (node (node (lf 3422871587) (lf 1116978477548388380) (lf 118759604551712) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 1026920779055136822) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711999717) (lf 134701985955848) (lf 16711999717) (lf 16711999717)) (node (lf 3359067) (lf 114354578259976) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2751602697) (lf 3892641803) (lf 7231817308207136849932) (lf 2751602697)) (node (lf 97318390243469) (lf 8456192040) (lf 882809992917844030) (lf 97318390243469)) (node (lf 6107603027) (lf 9150539929242110165056) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 1130507970409906202) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 900825487650652224) (lf 6494001592850987663380) (lf 1812127763)) (node (lf 34638307680295) (lf 864785690750566444) (lf 34638307680295) (lf 34638307680295)) (node (lf 136354476007636) (lf 737366) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178761) (lf 1130512369530224682) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 1035953267681312868) (lf 130854232637462) (lf 18143888187405)) (node (lf 106115691421881) (lf 12214288438) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709958095056) (lf 1117019159478976598) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391797) (lf 792710503452475400) (lf 3391797) (lf 3391797))) (node (node (lf 55528357437477) (lf 123155772080156) (lf 999917870841004064) (lf 55528357437477)) (node (lf 48933703852101) (lf 109957203165242) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 138003608223752) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 101166210138120) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 111063023042568) (lf 548883)) (node (lf 88859811120685952352403462) (lf 1026906483659063324) (lf 8191246171619522560036) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 1117009263874179130) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503584176538181550126) (lf 1130488178797658132) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 702640716170477700) (lf 864785690750451723) (lf 891813890684928012) (lf 702640716170477700)) (node (lf 7449468967) (lf 15301640232) (lf 7969876249829001691198) (lf 7449468967)) (node (lf 119311307415701) (lf 1116998268758081600) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130745) (lf 138002668584992) (lf 16712130745) (lf 16712130745))) (node (node (lf 954848892909928580) (lf 1117002667811340360) (lf 8191246162823429537812) (lf 954848892909928580)) (node (lf 1107989974287311014) (lf 900814489246040108) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6510321749) (lf 136354743648356) (lf 6510321749) (lf 6510321749)) (node (lf 3490073) (lf 138002266783818) (lf 3490073) (lf 3490073))) (node (node (lf 2214846491) (lf 954848888546983964) (lf 882790193923620890) (lf 2214846491)) (node (lf 14161584323) (lf 900819989488533558) (lf 14161584323) (lf 14161584323)) (node (lf 15369789637) (lf 9150612004428334268512) (lf 15369789637) (lf 15369789637)) (node (lf 3440961) (lf 1071938082556772360) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597603) (lf 3359103) (lf 972886377069330440) (lf 1597603)) (node (lf 58827831894059) (lf 11543085096) (lf 7674737338654227218470) (lf 58827831894059)) (node (lf 7449731147) (lf 1117015860944044090) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 1130534358286712852) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 900819990092513334) (lf 6125012668180596998164) (lf 1695889)) (node (lf 91880723694654925561987088) (lf 136347495612456) (lf 8191291226307494019142) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151126) (lf 109957203279944) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007277) (lf 1130512369127571492) (lf 2007277) (lf 2007277))) (node (node (lf 5972877321) (lf 1035944471588290644) (lf 114354578259990) (lf 5972877321)) (node (lf 12953559213) (lf 954857685043019820) (lf 12953559213) (lf 12953559213)) (node (lf 105784551419033653416149022) (lf 116555346821204) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326241) (lf 1130534361507938372) (lf 3326241) (lf 3326241))) (node (node (lf 4362346525) (lf 9150359765465805717532) (lf 891803990382395424) (lf 4362346525)) (node (lf 954873085387358340) (lf 1035927976699150390) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13208400242012120989734) (lf 81372115009544) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3244369) (lf 101165404733448) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074183301) (lf 900805696441352220) (lf 76967961608204) (lf 11074183301)) (node (lf 59926403915789) (lf 1026920777309929512) (lf 882806693846089776) (lf 59926403915789)) (node (lf 12396644407632502259728) (lf 900825487046672448) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023603) (lf 138002265882646) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 6040272907) (lf 891794094777696276) (lf 3288473609)) (node (lf 417811) (lf 126450951569448) (lf 417811) (lf 417811)) (node (lf 5973385289) (lf 9150620998433449492552) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 1130512369261789222) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897477251082) (lf 123151745499147) (lf 972870983906312214) (lf 85232590957989897477251082)) (node (lf 106115691372703) (lf 1008900882987483180) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332689952801) (lf 7114276950) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326251) (lf 1103503968992739416) (lf 3326251) (lf 3326251))) (node (node (lf 11476967587) (lf 8486367050803601473564) (lf 891820483057057824) (lf 11476967587)) (node (lf 927851487757353094) (lf 1116992771602710582) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16711999689) (lf 134702925594632) (lf 16711999689) (lf 16711999689)) (node (lf 3539291) (lf 747687700647411720) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760605864921497911300) (lf 1105960) (lf 8191048000041778364428) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 105559156588584) (lf 972881985465417790) (lf 130303739076749)) (node (lf 14295916691) (lf 1116998268757917760) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 1130517866014703642) (lf 8523800679) (lf 8523800679))) (node (node (lf 5570256915) (lf 105559156588555) (lf 6494019607249497178132) (lf 5570256915)) (node (lf 65425170161687) (lf 1035922479140782124) (lf 65425170161687) (lf 65425170161687)) (node (lf 52233044189259) (lf 868438) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195149) (lf 1130525563669954602) (lf 3195149) (lf 3195149))) (node (node (lf 10478164982626875817996) (lf 1117019160485757030) (lf 972885277557686294) (lf 10478164982626875817996)) (node (lf 869299194305118384) (lf 1035927976698921014) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6913040483) (lf 136347898544214) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 909804095508938760) (lf 3522869) (lf 3522869))) (node (node (lf 88255274378863047984037892) (lf 136349911810076) (lf 7969741127546529169444) (lf 88255274378863047984037892)) (node (lf 12101460469257547055112) (lf 1117002666804314170) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 109412288167125515646877738) (lf 1130488178260787212) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359079) (lf 936839987327189000) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 130854232637448) (lf 1138821)) (node (lf 1035927981061849222) (lf 8412724189696705167388) (lf 8781623046772594769956) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 7114244154) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958125) (lf 1130493676355878932) (lf 1958125) (lf 1958125))) (node (node (lf 139271) (lf 94567060389932) (lf 81366008119316) (lf 139271)) (node (lf 12819243183) (lf 1032232) (lf 7969903271426765963326) (lf 12819243183)) (node (lf 9002984002601856041108) (lf 13422510152) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056315) (lf 1103473179177041956) (lf 2056315) (lf 2056315))) (node (node (lf 116558702747780) (lf 704523) (lf 8781623037976501747732) (lf 116558702747780)) (node (lf 136352328261814) (lf 9150485875051465343020) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 15436071014) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 1130511271360757822) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 1026906483658653724) (lf 882806692369694746) (lf 2080595991)) (node (lf 15235342531) (lf 123157516910646) (lf 15235342531) (lf 15235342531)) (node (lf 15369543845) (lf 1035951068054077536) (lf 15369543845) (lf 15369543845)) (node (lf 3227973) (lf 91262015422472) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 3473791) (lf 999913472794427400) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 1035922479140667432) (lf 8191327237512327004198) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 125352782102586) (lf 14027448523) (lf 14027448523)) (node (lf 1007667) (lf 134701180551190) (lf 1007667) (lf 1007667))) (node (node (lf 1302663) (lf 1035927978913873974) (lf 7010456383720266088468) (lf 1302663)) (node (lf 11215908654132547092496) (lf 126450683035688) (lf 8781623067663315697738) (lf 11215908654132547092496)) (node (lf 66526426882133) (lf 1117002666804428872) (lf 66526426882133) (lf 66526426882133)) (node (lf 1941693) (lf 1103500666968145956) (lf 1941693) (lf 1941693))) (node (node (lf 5972959241) (lf 9060434006) (lf 747687700647411734) (lf 5972959241)) (node (lf 1564735) (lf 1026915279752052780) (lf 1564735) (lf 1564735)) (node (lf 15034212558) (lf 9150593983432754987092) (lf 15034212558) (lf 15034212558)) (node (lf 3211559) (lf 1103500669249847366) (lf 3211559) (lf 3211559))) (node (node (lf 6509830161) (lf 819740899860201500) (lf 891806189405683744) (lf 6509830161)) (node (lf 1026937276696404100) (lf 1026920777310224438) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040911015) (lf 137999044263944) (lf 16040911015) (lf 16040911015)) (node (lf 3391829) (lf 90162369658888) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73735) (lf 85770967367708) (lf 882782497342144524) (lf 73735)) (node (lf 97318390292645) (lf 105557411708968) (lf 7969849220534656024624) (lf 97318390292645)) (node (lf 14027448521) (lf 123158187999296) (lf 14027448521) (lf 14027448521)) (node (lf 1859795) (lf 138003608223766) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 126453166161978) (lf 6125057704176870785044) (lf 5436219409)) (node (lf 12282388643) (lf 136347898544168) (lf 12282388643) (lf 12282388643)) (node (lf 8120967257) (lf 14227783764) (lf 8120967257) (lf 8120967257)) (node (lf 3260675) (lf 1130522264866586662) (lf 3260675) (lf 3260675))) (node (node (lf 711654513434574986) (lf 9329000538) (lf 999895880608120854) (lf 711654513434574986)) (node (lf 864796144030826654) (lf 1026915281496997932) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12986944728738332016672) (lf 123152416637014) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3457325) (lf 1130534363252768862) (lf 3457325) (lf 3457325))) (node (node (lf 12013854883) (lf 900805693153017884) (lf 909835981346619424) (lf 12013854883)) (node (lf 1035941177349128326) (lf 1026926274868150330) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2040009) (lf 134703462531080) (lf 2040009) (lf 2040009)) (node (lf 3375457) (lf 855774093314916360) (lf 3375457) (lf 3375457)))) (node (node (node (lf 614411) (lf 9060401192) (lf 101164465258508) (lf 614411)) (node (lf 8707709976289488486540) (lf 105560230330408) (lf 972885284000301124) (lf 8707709976289488486540)) (node (lf 51133264076869) (lf 1035933474257322048) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986798647) (lf 134701180551200) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 1035933476472012864) (lf 855785094202769428) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 105564659515436) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905995) (lf 15301640282) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326221) (lf 1103489672657010736) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186389) (lf 136348502524010) (lf 972886377069330454) (lf 103914386186389)) (node (lf 106115490054320) (lf 7379562420672666271798) (lf 106115490054320) (lf 106115490054320)) (node (lf 15504023779) (lf 1117015860944044122) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 81366008102920) (lf 3522871) (lf 3522871))) (node (node (lf 125355869642914) (lf 8412670146501176623132) (lf 7305703376888051138596) (lf 125355869642914)) (node (lf 119310502125765) (lf 737338) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693613) (lf 1130496974353940492) (lf 7315693613) (lf 7315693613)) (node (lf 3359083) (lf 101166478606344) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 999903577189629960) (lf 1204359)) (node (lf 22542605918217) (lf 1026906485403975708) (lf 855785095410728998) (lf 22542605918217)) (node (lf 113263322349706) (lf 125351037190202) (lf 113263322349706) (lf 113263322349706)) (node (lf 16040730801) (lf 134702523645972) (lf 16040730801) (lf 16040730801))) (node (node (lf 253959) (lf 94567328858156) (lf 101165002047508) (lf 253959)) (node (lf 12819226791) (lf 1026937269984591912) (lf 7674737355146901635140) (lf 12819226791)) (node (lf 52232775720983) (lf 13422641224) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007675) (lf 1103478676735262756) (lf 1007675) (lf 1007675))) (node (node (lf 5838725143) (lf 15436144742) (lf 972862187813158934) (lf 5838725143)) (node (lf 34638576115755) (lf 11543461932) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690034767) (lf 116554273046612) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440925) (lf 1103500668712976446) (lf 3440925) (lf 3440925))) (node (node (lf 6375596055) (lf 7379472334386467536924) (lf 7969885237237047148570) (lf 6375596055)) (node (lf 1613893) (lf 12214845494) (lf 1613893) (lf 1613893)) (node (lf 61029808365639) (lf 1035953267077333092) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293511) (lf 107756703105032) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 9060024331) (lf 666609712141336588) (lf 2483134469)) (node (lf 95668988559498) (lf 100059450884136) (lf 855785095679164458) (lf 95668988559498)) (node (lf 13893198023) (lf 136347495776314) (lf 13893198023) (lf 13893198023)) (node (lf 13651140118577370775602) (lf 138000118136854) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1695903) (lf 105557411708939) (lf 7969687075554907602964) (lf 1695903)) (node (lf 12953460909) (lf 1035951066443415592) (lf 12953460909) (lf 12953460909)) (node (lf 6510288983) (lf 109958277054536) (lf 6510288983) (lf 6510288983)) (node (lf 69826975096895) (lf 1130496976098770982) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1261056276323008520) (lf 126452897726550) (lf 972867685371379734) (lf 1261056276323008520)) (node (lf 34638576148527) (lf 1008900880974168108) (lf 34638576148527) (lf 34638576148527)) (node (lf 123160269275294) (lf 9150621005030519259220) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326247) (lf 1130517869235929162) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 85767947239452) (lf 104465953177632) (lf 1335331)) (node (lf 56630151028807) (lf 8486511180285328752694) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 137999715434504) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 104457765650440) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1368199) (lf 85770362912779) (lf 6125012663782550487052) (lf 1368199)) (node (lf 103915460059301) (lf 125351036928040) (lf 7969885249331675054128) (lf 103915460059301)) (node (lf 15101206673) (lf 136352327729216) (lf 15101206673) (lf 15101206673)) (node (lf 2040053) (lf 1130494776270176282) (lf 2040053) (lf 2040053))) (node (node (lf 114361021636748) (lf 136348502523962) (lf 7453223277486374420500) (lf 114361021636748)) (node (lf 20669939732) (lf 8412535047308448284716) (lf 20669939732) (lf 20669939732)) (node (lf 136903762026697) (lf 126458065109076) (lf 136903762026697) (lf 136903762026697)) (node (lf 3449251) (lf 1130500274902138922) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 9329164378) (lf 108863999754262) (lf 1286173)) (node (lf 1441187619047604256) (lf 94566456573996) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025179345) (lf 125351439925334) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244337) (lf 76967961526280) (lf 3244337) (lf 3244337))) (node (node (lf 8338730055520019054755) (lf 900805695837372444) (lf 1071965570347876384) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 105561572507706) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030211084331) (lf 138002668584968) (lf 61030211084331) (lf 61030211084331)) (node (lf 3514795) (lf 972867685371379720) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1663115) (lf 125351036780555) (lf 972854491231813644) (lf 1663115)) (node (lf 3288719403) (lf 1035937872303685672) (lf 972886383511928902) (lf 3288719403)) (node (lf 12544200348022960848916) (lf 8412724209487914467392) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577781943) (lf 138000520839200) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946329107) (lf 13422878792) (lf 972878684514615316) (lf 1946329107)) (node (lf 135802505339063) (lf 8265006130714777223212) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608357357961242) (lf 1032282) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260687) (lf 1103496269726875696) (lf 3260687) (lf 3260687))) (node (node (lf 103914386137229) (lf 136348502573176) (lf 972891874627551254) (lf 103914386137229)) (node (lf 5570601027) (lf 864791191127326774) (lf 5570601027) (lf 5570601027)) (node (lf 15504007331) (lf 126450951569498) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 101165002031112) (lf 3506491) (lf 3506491))) (node (node (lf 125355869642884) (lf 954848891365916700) (lf 882806693040783396) (lf 125355869642884)) (node (lf 14564270279) (lf 868410) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 1130512367516958732) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 101166881308680) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 104465953177608) (lf 548869)) (node (lf 88858040197222780681601030) (lf 1116978477548617756) (lf 7969849213937586257956) (lf 88858040197222780681601030)) (node (lf 972891882211819716) (lf 1008922871206674490) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 69826438291535) (lf 134700106694676) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95118293082253) (lf 9060728872) (lf 8191120057635816423436) (lf 95118293082253)) (node (lf 4228243499) (lf 704552) (lf 999917876880851032) (lf 4228243499)) (node (lf 117112149942421) (lf 1035933474525855808) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307161176) (lf 134703462531104) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117108525670547) (lf 1026930675263766600) (lf 7969876226739257507860) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 864785694911365164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 15033417824) (lf 6510321755) (lf 6510321755)) (node (lf 3326231) (lf 1130534360165761072) (lf 3326231) (lf 3326231))) (node (node (lf 990895282651873420) (lf 864776894657396764) (lf 747682203089240090) (lf 990895282651873420)) (node (lf 6644392003) (lf 8412616117599299239990) (lf 6644392003) (lf 6644392003)) (node (lf 1603336999258325028) (lf 136347898544218) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3350935) (lf 936830091722391560) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3473789) (lf 999906875724562440) (lf 1597579)) (node (lf 1333091880732491784) (lf 819749693805658152) (lf 7305793449980110340134) (lf 1333091880732491784)) (node (lf 7449747535) (lf 1026943867054456890) (lf 7449747535) (lf 7449747535)) (node (lf 130857723101360) (lf 1130514567077117972) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1187975) (lf 100059450884107) (lf 972858889278242836) (lf 1187975)) (node (lf 35737416605737) (lf 125351037157416) (lf 8781623064364780814404) (lf 35737416605737)) (node (lf 52232641372183) (lf 954873079279550536) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056429) (lf 1130507971080994852) (lf 2056429) (lf 2056429))) (node (node (lf 5972877333) (lf 1106046) (lf 104457765650454) (lf 5972877333)) (node (lf 11585104751532957909018) (lf 136350985551916) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451407) (lf 1008922871206723668) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244321) (lf 1103496271069052996) (lf 3244321) (lf 3244321))) (node (node (lf 122058542669978) (lf 8412490002516081475612) (lf 972867685371379744) (lf 122058542669978)) (node (lf 125908377215173) (lf 100061598629942) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012121219142) (lf 136347898544234) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3293515) (lf 122052099096584) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000375941) (lf 774704906874748956) (lf 7010429357724455305228) (lf 10000375941)) (node (lf 26941055082509) (lf 100061329932328) (lf 8191327239711350259754) (lf 26941055082509)) (node (lf 16040845519) (lf 900825484362317888) (lf 16040845519) (lf 16040845519)) (node (lf 2056439) (lf 134703328296982) (lf 2056439) (lf 2056439))) (node (node (lf 2214731789) (lf 116553870163979) (lf 101165002129428) (lf 2214731789)) (node (lf 450611) (lf 125351439925288) (lf 450611) (lf 450611)) (node (lf 66526963769429) (lf 8486529204579442917448) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544365527102) (lf 1103489671985922086) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50031738740763) (lf 9060728918) (lf 972868784883023894) (lf 50031738740763)) (node (lf 96114251527134608588390430) (lf 8412724198492798189612) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690051105) (lf 123151745499222) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244331) (lf 1103503968455868496) (lf 3244331) (lf 3244331))) (node (node (lf 6644097059) (lf 85770363158556) (lf 122058139484192) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 1035927978309894198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023753) (lf 138000520839176) (lf 15504023753) (lf 15504023753)) (node (lf 3391835) (lf 118753161641992) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4899086345) (lf 105562176487464) (lf 7305604284502109274124) (lf 4899086345)) (node (lf 103915728511117) (lf 900825483422728232) (lf 891817192172601406) (lf 103915728511117)) (node (lf 6107619411) (lf 105559156768832) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 1130511268944838682) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422740499) (lf 12885426187) (lf 7674593213570546450452) (lf 3422740499)) (node (lf 34638307680279) (lf 900814488306401324) (lf 34638307680279) (lf 34638307680279)) (node (lf 136354006204616) (lf 15033172054) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227913) (lf 1130514568553513002) (lf 3227913) (lf 3227913))) (node (node (lf 51129505521677) (lf 1117018060974129252) (lf 972881979022753814) (lf 51129505521677)) (node (lf 106115691421873) (lf 100061329965110) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709958062288) (lf 126452293746774) (lf 123709958062288) (lf 123709958062288)) (node (lf 3424565) (lf 101164465094664) (lf 3424565) (lf 3424565))) (node (node (lf 6778331173) (lf 125354795368476) (lf 1071975465952673824) (lf 6778331173)) (node (lf 44535120437257) (lf 1008916274136809530) (lf 44535120437257) (lf 44535120437257)) (node (lf 58830516477995) (lf 138004682096648) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457381) (lf 855775192826560520) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 114361557975048) (lf 548899)) (node (lf 127005875298467) (lf 1035913683048022044) (lf 7969903257133114802212) (lf 127005875298467)) (node (lf 12175256455500754599946) (lf 6040502330) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 134700106776596) (lf 16040911055) (lf 16040911055))) (node (node (lf 774698310208405636) (lf 900814492534374444) (lf 972878683977744396) (lf 774698310208405636)) (node (lf 7449600047) (lf 15435874344) (lf 7969885257028256448574) (lf 7449600047)) (node (lf 121510330671253) (lf 105561572851776) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775325369) (lf 138003205521440) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 116558702747794) (lf 1117002668079775816) (lf 7969903248337021779988) (lf 116558702747794)) (node (lf 1107989974220161190) (lf 900814489514475564) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321693) (lf 15301853284) (lf 6510321693) (lf 6510321693)) (node (lf 3162395) (lf 138002669437008) (lf 3162395) (lf 3162395))) (node (node (lf 2214846487) (lf 85767678656540) (lf 891797393312579610) (lf 2214846487)) (node (lf 15235326147) (lf 116560447045686) (lf 15235326147) (lf 15235326147)) (node (lf 15369789605) (lf 1026943868799320160) (lf 15369789605) (lf 15369789605)) (node (lf 3506497) (lf 84664140349448) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 999907975236206600) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 94563771711528) (lf 7969885243834116915238) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 123153758814266) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 137999044263958) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 954863185621057590) (lf 6272586620770541846548) (lf 1302667)) (node (lf 11215841098488869093392) (lf 8456421416) (lf 8191327255104513048646) (lf 11215841098488869093392)) (node (lf 1777753) (lf 1008916274136924232) (lf 1777753) (lf 1777753)) (node (lf 2007261) (lf 1130514568150859812) (lf 2007261) (lf 2007261))) (node (node (lf 2214764553) (lf 1117009264881107028) (lf 118753161642006) (lf 2214764553)) (node (lf 12953559197) (lf 9150539918246993887276) (lf 12953559197) (lf 12953559197)) (node (lf 105785658228184424664121374) (lf 1117009263874228308) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227941) (lf 1130514570432561222) (lf 3227941) (lf 3227941))) (node (node (lf 6509830173) (lf 774704906270769180) (lf 972868784883023904) (lf 6509830173)) (node (lf 1026930679425286276) (lf 100062672371766) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504007367) (lf 137998641561608) (lf 15504007367) (lf 15504007367)) (node (lf 3342673) (lf 882790193923571720) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221666949) (lf 10469212171) (lf 738667307118805004) (lf 13221666949)) (node (lf 11068262641749675245580) (lf 1035927976698888232) (lf 891813893100847152) (lf 11068262641749675245580)) (node (lf 1513254010252492816) (lf 116561118134336) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2056419) (lf 138002668584982) (lf 2056419) (lf 2056419))) (node (node (lf 5435957257) (lf 9328869434) (lf 936830091722489876) (lf 5435957257)) (node (lf 3959873587) (lf 126452293746728) (lf 3959873587) (lf 3959873587)) (node (lf 8120901717) (lf 1117002666804592712) (lf 8120901717) (lf 8120901717)) (node (lf 3219847) (lf 1130514568285077542) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897410068490) (lf 123154631229530) (lf 101166881308694) (lf 85232590957989897410068490)) (node (lf 105565935550638) (lf 8486529189186280128556) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332287299617) (lf 136347495645270) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375405) (lf 1130525566756962392) (lf 3375405) (lf 3375405))) (node (node (lf 12013838499) (lf 9150449837458353291292) (lf 936856480001851424) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 900825483422728250) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2040037) (lf 138001460477960) (lf 2040037) (lf 2040037)) (node (lf 3162463) (lf 765702099425329160) (lf 3162463) (lf 3162463)))) (node (node (node (lf 106507) (lf 327691) (lf 8781343810401557757964) (lf 106507)) (node (lf 6936768500368374268044) (lf 1008911876090232872) (lf 891820490707484740) (lf 6936768500368374268044)) (node (lf 116562394103954) (lf 105561572687936) (lf 116562394103954) (lf 116562394103954)) (node (lf 8523800663) (lf 1130522264061280282) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 105562445135936) (lf 7969759133148945661972) (lf 10403094675)) (node (lf 65424633159703) (lf 94565114003500) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398278219) (lf 16643981398) (lf 51133398278219) (lf 51133398278219)) (node (lf 3244301) (lf 1130534359763107882) (lf 3244301) (lf 3244301))) (node (node (lf 10478164980977407000588) (lf 1117019160754192486) (lf 999906875724562454) (lf 10478164980977407000588)) (node (lf 106115624304824) (lf 100062672142390) (lf 106115624304824) (lf 106115624304824)) (node (lf 7181475939) (lf 1026943867054456922) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 936825693675814920) (lf 3359031) (lf 3359031))) (node (node (lf 125905692565667) (lf 10470015004) (lf 8191102056431446442020) (lf 125905692565667)) (node (lf 12101460473106039095304) (lf 109959619084346) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1941613) (lf 137998104789004) (lf 1941613) (lf 1941613)) (node (lf 3408231) (lf 972868784883023880) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 882809985133166600) (lf 1204357)) (node (lf 1035927981531652230) (lf 8486511165991677591580) (lf 828759099599880230) (lf 1035927981531652230)) (node (lf 113263322349706) (lf 136347495612474) (lf 113263322349706) (lf 113263322349706)) (node (lf 16040960209) (lf 1130494775867523092) (lf 16040960209) (lf 16040960209))) (node (node (lf 253969) (lf 94563771711499) (lf 738671705165316116) (lf 253969)) (node (lf 11745452199) (lf 116554004594728) (lf 7969930293024530235454) (lf 11745452199)) (node (lf 9003002017000365523092) (lf 123158724870216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040507) (lf 1130494776941264932) (lf 1040507) (lf 1040507))) (node (node (lf 3691175955) (lf 737291) (lf 84664543035414) (lf 3691175955)) (node (lf 136352328261814) (lf 900814491930394668) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832803997) (lf 16643981418) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 1130512370872401982) (lf 3293467) (lf 3293467))) (node (node (lf 4228112411) (lf 85769020833820) (lf 891813891624452122) (lf 4228112411)) (node (lf 14161633475) (lf 125356540198966) (lf 14161633475) (lf 14161633475)) (node (lf 130307497435301) (lf 1117015860944126048) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162439) (lf 96760244649992) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 3506559) (lf 999917870841004040) (lf 2483101701)) (node (lf 783720904639398026) (lf 94565113888808) (lf 828759099868315690) (lf 783720904639398026)) (node (lf 14027448519) (lf 126450951569466) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 137999715434518) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 100064618692662) (lf 7231817312605183361044) (lf 1433735)) (node (lf 11879702701) (lf 7114276904) (lf 8191327260602071187536) (lf 11879702701)) (node (lf 5973401685) (lf 109959619199048) (lf 5973401685) (lf 5973401685)) (node (lf 1810621) (lf 1103503965503078436) (lf 1810621) (lf 1810621))) (node (node (lf 1261056276323024916) (lf 123154362794070) (lf 765702099425329174) (lf 1261056276323024916)) (node (lf 35738356244535) (lf 1035922479141011500) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269275294) (lf 1008922873220038740) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227943) (lf 1103503967784779846) (lf 3227943) (lf 3227943))) (node (node (lf 6510092321) (lf 819740900128636956) (lf 972870983906312224) (lf 6510092321)) (node (lf 1630279) (lf 100062672404534) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 16441933832) (lf 16577781959) (lf 16577781959)) (node (lf 3424597) (lf 91262015504392) (lf 3424597) (lf 3424597)))) (node (node (node (lf 188423) (lf 85771235835932) (lf 909804095509020684) (lf 188423)) (node (lf 103915728511147) (lf 109955995090984) (lf 7305793455477668479024) (lf 103915728511147)) (node (lf 15101206735) (lf 125357211287616) (lf 15101206735) (lf 15101206735)) (node (lf 1859763) (lf 138004682096662) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 7114014727) (lf 6493992585651732906004) (lf 11879456909)) (node (lf 12282388627) (lf 7379517379178834346028) (lf 12282388627) (lf 12282388627)) (node (lf 8120901705) (lf 14227816532) (lf 8120901705) (lf 8120901705)) (node (lf 3293443) (lf 1103503965637296166) (lf 3293443) (lf 3293443))) (node (node (lf 86871888846986) (lf 136347495645195) (lf 1071953475719790614) (lf 86871888846986)) (node (lf 105015575691422) (lf 9150620983040286703660) (lf 105015575691422) (lf 105015575691422)) (node (lf 12986944727638820388896) (lf 1117015860944044118) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522861) (lf 666609712007053320) (lf 3522861) (lf 3522861))) (node (node (lf 15235080355) (lf 900805693421453340) (lf 936857579513495584) (lf 15235080355)) (node (lf 1646665) (lf 1035933474257109050) (lf 1646665) (lf 1646665)) (node (lf 136354878750920) (lf 138001997414408) (lf 136354878750920) (lf 136354878750920)) (node (lf 3408225) (lf 882795691481792520) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1155211) (lf 5771689995) (lf 855760899175350284) (lf 1155211)) (node (lf 8707709974640019669132) (lf 105561572507688) (lf 999906881764573252) (lf 8707709974640019669132)) (node (lf 12544200349672429731908) (lf 105560230543424) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 7986667575) (lf 137999715434528) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 1116998269764829248) (lf 882806691967041556) (lf 14161240211)) (node (lf 105015777091763) (lf 7822284272944942678060) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 15435874394) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 1103490772168654896) (lf 3162383) (lf 3162383))) (node (node (lf 121506572230805) (lf 136347495776267) (lf 999907975236206614) (lf 121506572230805)) (node (lf 1597507) (lf 864791190053584950) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 123153758814298) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 738671705165299720) (lf 3359035) (lf 3359035))) (node (node (lf 1026915284114751620) (lf 8486457122796149047324) (lf 7674638258362913259556) (lf 1026915284114751620)) (node (lf 13490512069) (lf 15033172026) (lf 13490512069) (lf 13490512069)) (node (lf 1941733) (lf 1130500272888872972) (lf 1941733) (lf 1941733)) (node (lf 3391851) (lf 882798990016725000) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 891820483057057800) (lf 1335431)) (node (lf 26940786663433) (lf 1035913684658733084) (lf 891813892429758502) (lf 26940786663433)) (node (lf 1695823) (lf 126450683035706) (lf 1695823) (lf 1695823)) (node (lf 1941713) (lf 138001058529300) (lf 1941713) (lf 1941713))) (node (node (lf 385055) (lf 1008900883591462956) (lf 855765297221779476) (lf 385055)) (node (lf 16040452263) (lf 1117009263874179112) (lf 7969885260326791331908) (lf 16040452263)) (node (lf 48934106488855) (lf 136352864600136) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007725) (lf 1130500274499485732) (lf 1007725) (lf 1007725))) (node (node (lf 5838921751) (lf 15435874315) (lf 90162369658902) (lf 5838921751)) (node (lf 34638576115739) (lf 123156845821996) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825498701915) (lf 1008922871206690900) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490077) (lf 1130522266477199422) (lf 3490077) (lf 3490077))) (node (node (lf 6375858207) (lf 94568469331996) (lf 747687700647411744) (lf 6375858207)) (node (lf 55530236715075) (lf 954863182332723254) (lf 55530236715075) (lf 55530236715075)) (node (lf 56631493189671) (lf 1117018059967381604) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342663) (lf 108856348950536) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 9060401163) (lf 666609712812425228) (lf 4630618117)) (node (lf 1417261) (lf 864791188308672552) (lf 891813892698193962) (lf 1417261)) (node (lf 14966972619) (lf 8456585274) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 138000520839190) (lf 2023669) (lf 2023669))) (node (node (lf 1695919) (lf 109960223064122) (lf 8191048004439824875540) (lf 1695919)) (node (lf 11879686289) (lf 123152416636968) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882121) (lf 1117002666804461640) (lf 66526426882121) (lf 66526426882121)) (node (lf 69826438225983) (lf 1103478676869480486) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 126450683002891) (lf 792724797103849494) (lf 1269787)) (node (lf 69823216705591) (lf 1026915279752085548) (lf 69823216705591) (lf 69823216705591)) (node (lf 14966964382) (lf 1035944470984310868) (lf 14966964382) (lf 14966964382)) (node (lf 3408169) (lf 1103500669518282826) (lf 3408169) (lf 3408169))) (node (node (lf 2617548835) (lf 1026906483658801180) (lf 107764488110112) (lf 2617548835)) (node (lf 56630687899719) (lf 1008906379203444790) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 134701314785288) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359063) (lf 107756703186952) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1630343) (lf 94560953106439) (lf 6272586616372495335436) (lf 1630343)) (node (lf 95119232770189) (lf 126450682773544) (lf 8781541988576371720240) (lf 95119232770189)) (node (lf 1008921229322158224) (lf 12885934144) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007269) (lf 1130496975293464602) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 136347495383051) (lf 7674584206371291693076) (lf 1204243)) (node (lf 169328146415636) (lf 8486322023603420708908) (lf 169328146415636) (lf 169328146415636)) (node (lf 136904298930377) (lf 14227947604) (lf 136904298930377) (lf 136904298930377)) (node (lf 3514795) (lf 138001058709546) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 1117015861950873696) (lf 114361557975062) (lf 18143888236565)) (node (lf 175926223028272) (lf 1116987274044571692) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709890961617) (lf 1117018059967332438) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309873) (lf 738667307118723080) (lf 3309873) (lf 3309873))) (node (node (lf 1351717) (lf 116558702215196) (lf 972888576092618784) (lf 1351717)) (node (lf 48933703852103) (lf 13422362682) (lf 48933703852103) (lf 48933703852103)) (node (lf 59930564976683) (lf 134704670638088) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539297) (lf 999889283538255880) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1155085) (lf 126452897726504) (lf 7969732107153134878732) (lf 1155085)) (node (lf 3288719399) (lf 109958276907048) (lf 999907981276201030) (lf 3288719399)) (node (lf 12544200349672429617172) (lf 9150593972437638709312) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 136356019617974) (lf 16443179040) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 237589) (lf 954873081225707592) (lf 999900282278887444) (lf 237589)) (node (lf 135802102669479) (lf 8412580083304722071596) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 125359358771296) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293455) (lf 1130517867491098672) (lf 3293455) (lf 3293455))) (node (node (lf 121506572181645) (lf 136347898544139) (lf 999917870841004054) (lf 121506572181645)) (node (lf 5033746499) (lf 9150449851752004452406) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 1117019159478976602) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 855765297221763080) (lf 3522875) (lf 3522875))) (node (node (lf 1368103) (lf 85767947468828) (lf 891813892295540772) (lf 1368103)) (node (lf 119311039013061) (lf 16643981370) (lf 119311039013061) (lf 119311039013061)) (node (lf 69826438324327) (lf 1130514566540247052) (lf 69826438324327) (lf 69826438324327)) (node (lf 3309935) (lf 882802288551657480) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 286731) (lf 3506547) (lf 107764488110088) (lf 286731)) (node (lf 88859811084653856798556166) (lf 85770363387932) (lf 7674737337554715590692) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1026937269984591930) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 81372115025940) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95118293049477) (lf 8456044555) (lf 8781415867995595816972) (lf 95118293049477)) (node (lf 7449468971) (lf 737320) (lf 1071975470918910040) (lf 7449468971)) (node (lf 121510599237829) (lf 9150620994035402981440) (lf 121510599237829) (lf 121510599237829)) (node (lf 25233924184) (lf 138001997414432) (lf 25233924184) (lf 25233924184))) (node (node (lf 117108525670533) (lf 1035937874518523976) (lf 7674737328758622568468) (lf 117108525670533)) (node (lf 1107989974287311026) (lf 109962706092076) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 6241869909) (lf 126459138850916) (lf 6241869909) (lf 6241869909)) (node (lf 3408153) (lf 138001461477438) (lf 3408153) (lf 3408153))) (node (node (lf 990895282651824268) (lf 900805692213231644) (lf 101165404782618) (lf 990895282651824268)) (node (lf 13356277955) (lf 8486403093894271664182) (lf 13356277955) (lf 13356277955)) (node (lf 13134568224772871192612) (lf 8486529217773582450784) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375425) (lf 972858889278226440) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 3506557) (lf 1071964470836232200) (lf 1335443)) (node (lf 1400875) (lf 94561892663336) (lf 7674728331454972461094) (lf 1400875)) (node (lf 5302214727) (lf 1035951066443415610) (lf 5302214727) (lf 5302214727)) (node (lf 1007735) (lf 1130517865612050452) (lf 1007735) (lf 1007735))) (node (node (lf 1302673) (lf 864791193073483830) (lf 999880487445118996) (lf 1302673)) (node (lf 26941055115281) (lf 126450683002920) (lf 7969903275824812474438) (lf 26941055115281)) (node (lf 65426780905495) (lf 9150539933640156676168) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056413) (lf 1103489671851704356) (lf 2056413) (lf 2056413))) (node (node (lf 2214780937) (lf 116557292945492) (lf 107756703186966) (lf 2214780937)) (node (lf 11585104751532957843482) (lf 11543756844) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364451359) (lf 1026937269984641108) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277089) (lf 1103500669115629636) (lf 3277089) (lf 3277089))) (node (node (lf 4362346527) (lf 8486276978811053899804) (lf 792724797103849504) (lf 4362346527)) (node (lf 125908377182341) (lf 1008906378532274230) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012121219110) (lf 137998104625160) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178833) (lf 130849265860616) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074117765) (lf 774704907143184412) (lf 7305577262904345001996) (lf 11074117765)) (node (lf 59926672416805) (lf 100061598367784) (lf 8781623050071129653290) (lf 59926672416805)) (node (lf 8781650092566125297862) (lf 8265042170506912530496) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023651) (lf 138001863180310) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 9060401210) (lf 855765297221861396) (lf 3288473613)) (node (lf 483379) (lf 1117018059967332392) (lf 483379) (lf 483379)) (node (lf 6510288981) (lf 9150611991234194735176) (lf 6510288981) (lf 6510288981)) (node (lf 3162371) (lf 1130511269750145062) (lf 3162371) (lf 3162371))) (node (node (lf 85231410240267290920763402) (lf 8456421387) (lf 999890383049900054) (lf 85231410240267290920763402)) (node (lf 96114251522628260181950494) (lf 8486511174787770613804) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690018385) (lf 125351037190230) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260715) (lf 1130525566220091472) (lf 3260715) (lf 3260715))) (node (node (lf 3422904355) (lf 105563585773596) (lf 130854232637472) (lf 3422904355)) (node (lf 98531217821735768226848774) (lf 1116992771199942710) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2040039) (lf 16443179016) (lf 2040039) (lf 2040039)) (node (lf 3440987) (lf 122052099178504) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40134926016521) (lf 105557411561483) (lf 7453178237092054122508) (lf 40134926016521)) (node (lf 130304007577741) (lf 12885426216) (lf 909831590682116158) (lf 130304007577741)) (node (lf 102157552558725185994768402) (lf 1008911876090413120) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 1130512368456482842) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570224147) (lf 105562176667712) (lf 7969741118750436147220) (lf 5570224147)) (node (lf 30239992635415) (lf 11543199788) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354476007624) (lf 15301640278) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326217) (lf 1130517867088445482) (lf 3326217) (lf 3326217))) (node (node (lf 10477894764999764770828) (lf 1117018059967332363) (lf 891820483057057814) (lf 10477894764999764770828)) (node (lf 106115691389105) (lf 100061598400566) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709823844560) (lf 136347495776342) (lf 123709823844560) (lf 123709823844560)) (node (lf 3473717) (lf 882782497342062600) (lf 3473717) (lf 3473717))) (node (node (lf 6778363941) (lf 126454307012636) (lf 828753601907441700) (lf 6778363941)) (node (lf 48933166948361) (lf 1035937872303685690) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176133265261609034) (lf 1130484879725854732) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506533) (lf 882796790993436680) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 118759604551688) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 1116978477548650524) (lf 7969930278730879074340) (lf 819750800901554310)) (node (lf 12175328513094792527882) (lf 123151745466426) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911023) (lf 137998641659924) (lf 16040911023) (lf 16040911023))) (node (node (lf 774704907479523466) (lf 11543085067) (lf 7969885229540465754124) (lf 774704907479523466)) (node (lf 11879702699) (lf 868392) (lf 8191246185913173721150) (lf 11879702699)) (node (lf 9003002018649834406084) (lf 1116998269160849472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16711884985) (lf 138003608223776) (lf 16711884985) (lf 16711884985))) (node (node (lf 116558232961156) (lf 109960223506504) (lf 7969930269934786052116) (lf 116558232961156)) (node (lf 136902151184567) (lf 8265042159511796252716) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241820701) (lf 15435907174) (lf 6241820701) (lf 6241820701)) (node (lf 3195163) (lf 134704671424600) (lf 3195163) (lf 3195163))) (node (node (lf 4228128799) (lf 85767947091996) (lf 972862187813208090) (lf 4228128799)) (node (lf 13624729795) (lf 12214517814) (lf 13624729795) (lf 13624729795)) (node (lf 15906676933) (lf 1035951066711900256) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 2147663880) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 3408255) (lf 1071965570347876360) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 94564040146984) (lf 8191246172719034187814) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 1035953265466703930) (lf 7449731143) (lf 7449731143)) (node (lf 1007715) (lf 16441933846) (lf 1007715) (lf 1007715))) (node (node (lf 1433739) (lf 100064618528822) (lf 6493947549655459119124) (lf 1433739)) (node (lf 11215908654132681342992) (lf 123151745499176) (lf 8781623065464292442182) (lf 11215908654132681342992)) (node (lf 53332287348821) (lf 1026930672914841672) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007229) (lf 1103496268921569316) (lf 2007229) (lf 2007229))) (node (node (lf 5972959253) (lf 116557293273172) (lf 122052099178518) (lf 5972959253)) (node (lf 12684992669) (lf 94564040491052) (lf 12684992669) (lf 12684992669)) (node (lf 105785658228184424395685918) (lf 116556688998484) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309861) (lf 1103496271203270726) (lf 3309861) (lf 3309861))) (node (node (lf 53330676293661) (lf 7379517370382741323804) (lf 999890383049900064) (lf 53330676293661)) (node (lf 8412670170696942895236) (lf 100064014549046) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007335) (lf 16441851912) (lf 15504007335) (lf 15504007335)) (node (lf 3277139) (lf 936833390257324040) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13221798021) (lf 954848891969896476) (lf 765688905285681164) (lf 13221798021)) (node (lf 11068532859376786292772) (lf 100062672109608) (lf 972878686393663536) (lf 11068532859376786292772)) (node (lf 1513262256791076880) (lf 12885606464) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2056403) (lf 134704670638102) (lf 2056403) (lf 2056403))) (node (node (lf 3288604689) (lf 125351036928011) (lf 972858889278324756) (lf 3288604689)) (node (lf 3959840803) (lf 136347495776296) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769417) (lf 109959619362888) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 1130517866820010022) (lf 3227907) (lf 3227907))) (node (node (lf 87421711769747) (lf 126452897726554) (lf 891809487940616214) (lf 87421711769747)) (node (lf 105565935550622) (lf 1026915280154820652) (lf 105565935550622) (lf 105565935550622)) (node (lf 12986944728738600517712) (lf 8456454230) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391789) (lf 1103512765085892696) (lf 3391789) (lf 3391789))) (node (node (lf 15235063971) (lf 109961632350236) (lf 972885277557686304) (lf 15235063971)) (node (lf 1035937878814244998) (lf 12885426234) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876169) (lf 134703328296968) (lf 1876169) (lf 1876169)) (node (lf 3277151) (lf 792723697592205320) (lf 3277151) (lf 3277151)))) (node (node (node (lf 221195) (lf 116557292929064) (lf 738667307118886924) (lf 221195)) (node (lf 8707709976289488486564) (lf 1026926274868150312) (lf 909834889216999492) (lf 8707709976289488486564)) (node (lf 51132995625029) (lf 1008911876090445888) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523800631) (lf 1130525562596212762) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 1008911876090232843) (lf 828759098391920660) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 1116987273641410604) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 51133398278171) (lf 1032278) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260685) (lf 138001058758704) (lf 3260685) (lf 3260685))) (node (node (lf 10478164982626875768844) (lf 126452897923174) (lf 1071964470836232214) (lf 10478164982626875768844)) (node (lf 106115624304816) (lf 1116992771199549494) (lf 106115624304816) (lf 106115624304816)) (node (lf 6778806339) (lf 1035951066443415642) (lf 6778806339) (lf 6778806339)) (node (lf 3408183) (lf 81365337014280) (lf 3408183) (lf 3408183))) (node (node (lf 125905692565637) (lf 954848888681562140) (lf 7969759141945038684196) (lf 125905692565637)) (node (lf 12101460473106039078920) (lf 14227767354) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7315742821) (lf 1130493675819008012) (lf 7315742821) (lf 7315742821)) (node (lf 3424615) (lf 999890383049900040) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 891817184522125320) (lf 1335429)) (node (lf 8486322024707295297670) (lf 9150593952646429409308) (lf 7305703377987562766374) (lf 8486322024707295297670)) (node (lf 13826089098) (lf 8456421434) (lf 13826089098) (lf 13826089098)) (node (lf 1958097) (lf 1130496974890811412) (lf 1958097) (lf 1958097))) (node (node (lf 253963) (lf 94564040146951) (lf 747678904554274836) (lf 253963)) (node (lf 12819226795) (lf 116554273030184) (lf 8191327250706466537534) (lf 12819226795)) (node (lf 9003002018649834291348) (lf 125357748158536) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007723) (lf 1103475378200330276) (lf 1007723) (lf 1007723))) (node (node (lf 5838659603) (lf 15033491552) (lf 747682203089190934) (lf 5838659603)) (node (lf 16644513974) (lf 116559775957036) (lf 16644513974) (lf 16644513974)) (node (lf 1826911) (lf 1032298) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 1130514569895690302) (lf 3375389) (lf 3375389))) (node (node (lf 6375596059) (lf 1116978477548240924) (lf 972878684917268506) (lf 6375596059)) (node (lf 15235375299) (lf 12214681654) (lf 15235375299) (lf 15235375299)) (node (lf 9003074083391570215076) (lf 123153758896224) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 12348211208) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 1071975465952673800) (lf 4630585349)) (node (lf 95669055742090) (lf 1116987273641295912) (lf 7305703380186586021930) (lf 95669055742090)) (node (lf 14966989007) (lf 1117019159478976570) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 134701314785302) (lf 811059) (lf 811059))) (node (node (lf 1695879) (lf 1116992772206690358) (lf 7305604288900155785236) (lf 1695879)) (node (lf 12953460911) (lf 8456454184) (lf 12953460911) (lf 12953460911)) (node (lf 53332287348809) (lf 1008916274136957000) (lf 53332287348809) (lf 53332287348809)) (node (lf 1126034063100707004) (lf 1130525563267301412) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1261056275651919880) (lf 123151745466379) (lf 792723697592205334) (lf 1261056275651919880)) (node (lf 69823350956091) (lf 1116987273641639980) (lf 69823350956091) (lf 69823350956091)) (node (lf 15034212510) (lf 1026937270387376212) (lf 15034212510) (lf 15034212510)) (node (lf 3260711) (lf 1130525565549002822) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293649) (lf 10469457948) (lf 891809487940616224) (lf 53330676293649)) (node (lf 47833655337027) (lf 100064014581814) (lf 47833655337027) (lf 47833655337027)) (node (lf 15503777959) (lf 16844587016) (lf 15503777959) (lf 15503777959)) (node (lf 3473749) (lf 96760244731912) (lf 3473749) (lf 3473749)))) (node (node (node (lf 319495) (lf 1008892087498440732) (lf 972854491231731724) (lf 319495)) (node (lf 97318390292621) (lf 475176) (lf 7969876242132420296752) (lf 97318390292621)) (node (lf 15101206729) (lf 126456722931776) (lf 15101206729) (lf 15101206729)) (node (lf 1728691) (lf 137999044313114) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 9060565050) (lf 828752501322055700) (lf 14026940557)) (node (lf 100067571941522) (lf 100067101294636) (lf 100067571941522) (lf 100067571941522)) (node (lf 123709622493385) (lf 123159530176596) (lf 123709622493385) (lf 123709622493385)) (node (lf 3318163) (lf 1130525563401519142) (lf 3318163) (lf 3318163))) (node (node (lf 85772310036618) (lf 9060728922) (lf 104465953177622) (lf 85772310036618)) (node (lf 1581121) (lf 1035922480751755308) (lf 1581121) (lf 1581121)) (node (lf 123710025212121) (lf 123153758814294) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178801) (lf 76967290437640) (lf 3178801) (lf 3178801))) (node (node (lf 12013887651) (lf 8486403079600620503068) (lf 972886377069330464) (lf 12013887651)) (node (lf 44535120453701) (lf 105560230330426) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030211084387) (lf 138002265882632) (lf 61030211084387) (lf 61030211084387)) (node (lf 3440993) (lf 891802890870751240) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1269899) (lf 123154362794024) (lf 882782497342226444) (lf 1269899)) (node (lf 8707709976289488437388) (lf 13422362664) (lf 909835988728627270) (lf 8707709976289488437388)) (node (lf 12544200349672429731860) (lf 1116998268757950528) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712130791) (lf 137999849668640) (lf 16712130791) (lf 16712130791))) (node (node (lf 945853788618653843) (lf 105562176995392) (lf 891813891221798932) (lf 945853788618653843)) (node (lf 101717107957927) (lf 864785692227010604) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 868442) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 1130512369932877872) (lf 3211535) (lf 3211535))) (node (node (lf 103914386186381) (lf 9060728938) (lf 1071965570347876374) (lf 103914386186381)) (node (lf 4765294659) (lf 8412580088802280210486) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 125351439925338) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 747678904554258440) (lf 3391803) (lf 3391803))) (node (node (lf 125355399856260) (lf 954848890023739420) (lf 7969786163542802956324) (lf 125355399856260)) (node (lf 119311039013063) (lf 15301640250) (lf 119311039013063) (lf 119311039013063)) (node (lf 1941677) (lf 1130507969470382092) (lf 1941677) (lf 1941677)) (node (lf 3441003) (lf 891806189405683720) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 909834881834975240) (lf 1597575)) (node (lf 26940786647049) (lf 1116978477548781596) (lf 972878685722574886) (lf 26940786647049)) (node (lf 5436465227) (lf 7114276922) (lf 5436465227) (lf 5436465227)) (node (lf 1941681) (lf 1130507970007253012) (lf 1941681) (lf 1941681))) (node (node (lf 647199) (lf 1008900880973791243) (lf 882786895388655636) (lf 647199)) (node (lf 16040583343) (lf 116556688949288) (lf 8191246189211708604484) (lf 16040583343)) (node (lf 52232641470535) (lf 13422805064) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007709) (lf 134702523777060) (lf 1007709) (lf 1007709))) (node (node (lf 84023517546408279781031942) (lf 868363) (lf 91262015504406) (lf 84023517546408279781031942)) (node (lf 34638576050203) (lf 125355869110316) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701911) (lf 116555346788436) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522845) (lf 1130525565012131902) (lf 3522845) (lf 3522845))) (node (node (lf 12819095707) (lf 7822194192156302082076) (lf 792723697592205344) (lf 12819095707)) (node (lf 55531042054213) (lf 954863182601158710) (lf 55531042054213) (lf 55531042054213)) (node (lf 65428391780423) (lf 125352782151780) (lf 65428391780423) (lf 65428391780423)) (node (lf 3457353) (lf 111055640641544) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483200005) (lf 136348502523915) (lf 6051198665889813790732) (lf 2483200005)) (node (lf 26941055131685) (lf 900819985864507432) (lf 972878685991010346) (lf 26941055131685)) (node (lf 16040714443) (lf 136347898544186) (lf 16040714443) (lf 16040714443)) (node (lf 2056437) (lf 16443179030) (lf 2056437) (lf 2056437))) (node (node (lf 7600842271574581133446) (lf 109955995090955) (lf 738671705165398036) (lf 7600842271574581133446)) (node (lf 12953460881) (lf 1117015860944044072) (lf 12953460881) (lf 12953460881)) (node (lf 5973401673) (lf 109959619231816) (lf 5973401673) (lf 5973401673)) (node (lf 14093884496544902529118) (lf 1130500274633703462) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 32437539397651) (lf 9329000534) (lf 101166210138134) (lf 32437539397651)) (node (lf 69823216705583) (lf 1035922479141044268) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 1117009263874359380) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 1130525565817438282) (lf 3457321) (lf 3457321))) (node (node (lf 2885984291) (lf 1035913683047759900) (lf 108863999754272) (lf 2885984291)) (node (lf 56630687883331) (lf 1008906380545622070) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870067985174806694) (lf 137999849668616) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424599) (lf 108856349032456) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2751537157) (lf 94567060045864) (lf 828747003226963980) (lf 2751537157)) (node (lf 130303739125901) (lf 7114014760) (lf 8191327243009885143088) (lf 130303739125901)) (node (lf 1728595) (lf 954868679890862144) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 1130500273828397082) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 9060728890) (lf 7969732111551181389844) (lf 1812111379)) (node (lf 20669825044) (lf 819749697295401004) (lf 20669825044) (lf 20669825044)) (node (lf 1117015867454554312) (lf 136353669906516) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3547567) (lf 1130507971483648042) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 123154363039840) (lf 118759604551702) (lf 18143888236557)) (node (lf 175926223028256) (lf 864791188308705334) (lf 175926223028256) (lf 175926223028256)) (node (lf 1013431976714764496) (lf 125352782102614) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326257) (lf 747674506507681800) (lf 3326257) (lf 3326257))) (node (node (lf 6778298403) (lf 10469687324) (lf 972891874627551264) (lf 6778298403)) (node (lf 44535120453641) (lf 954873077803057210) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076801099) (lf 138003205521416) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375461) (lf 1071946878649925640) (lf 3375461) (lf 3375461)))) (node (node (node (lf 80999653353768227677749252) (lf 126450682626059) (lf 7010528436916257636364) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 1117002666804314152) (lf 1071965575314260038) (lf 4228259887)) (node (lf 119311307530437) (lf 8486529200181396406336) (lf 119311307530437) (lf 119311307530437)) (node (lf 2039929) (lf 16845832224) (lf 2039929) (lf 2039929))) (node (node (lf 5704491029) (lf 109960223178824) (lf 7969849205141493235732) (lf 5704491029)) (node (lf 105015642841255) (lf 8486367059599694495788) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584816600607743361050) (lf 126458870415456) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326223) (lf 1103500667773452336) (lf 3326223) (lf 3326223))) (node (node (lf 846763051944411276) (lf 774704900767809564) (lf 1071975465952673814) (lf 846763051944411276)) (node (lf 5570617411) (lf 864791192469504054) (lf 5570617411) (lf 5570617411)) (node (lf 59930162274341) (lf 126452293746778) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244351) (lf 882786895388639240) (lf 3244351) (lf 3244351))) (node (node (lf 56627600613411) (lf 1008892084881113116) (lf 972878685588357156) (lf 56627600613411)) (node (lf 14027399365) (lf 1032250) (lf 14027399365) (lf 14027399365)) (node (lf 61030076833871) (lf 1130517865075179532) (lf 61030076833871) (lf 61030076833871)) (node (lf 3342703) (lf 891809487940616200) (lf 3342703) (lf 3342703)))))))
set_option maxRecDepth 524288 in
private def p35971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x505e0c5815f01460204a0ac6f510321ba2a09c0310dae01ac10386e3001a1b243ca83c4a80310cca0053e3885610bc79646d98f3a028c36c86fe8daf1cc439c86c90dae1b8c3cd93e2a8231b44a07c6f90145503605186f50df21b2436886e30f324f8e9f1806aa81720243cc540984ba08daa03c05700b23b2aa02c1bb0475500e0e08206a80301d420b53ff8d521944322830906e60d329fec02704754fee02b8205270606ec76d93f9852e08ea9fbc42b085e4fd677c92f51ded4fae97a8f369343037407193931cb9024e9c7809313424fb29e9ce6725ea39a29e6d3eb084a376a9e5c41d27d14f1e03f82ab0dd64eee40d875893434e9c9c2829b00b61aa435382f9069a0d541078357015a02ec0c481a3033e00ac0dd81c9030a106c9e393bb1cf6397c6fa8e9d1db63c0c77c815f09ea090c4d053bb80aa3a649dd93cb047e09046f753bb80aa3ab49e693ba9d331aa435381851be63a6472e8e791dca3bac122815f09ea26829e3c0ad270a4f1c71d40938536016c04981c927a64fb29f9c8090e014fc638093ef90121be29f6ce411b92049c73f53eb85024f749f4c0a30dfa0abc3aec6d70eb94f9e9f28e6f033638b29f2c193032e394a9f1c00507894f862f18e4aa7bf01bc0388e5ca7bb034c0658ddaa793072402381f081270a6c354809306a20d5417c8372a78739740c98e3a81274f0c14d805b27ae024c10782f927914f5e71a8e75024e36ea049c09327a339ec71e81271b89024e9c7829b00ea4ee49e193d1037e067c0d1818901761aa4352826f00b608fc9e993d700ea024c06793cb27b7105c74453d9894a047a9ebc28700e24f5c3ab86c90dea390478880550862028a9ebc28705594f5614d805b27a70be410753d18536016c10782f91db94f3e3fd8712a79b087c11f8dd727970a1c038842b0bc62d0411787430d9a1bdc05180cf1cae13d474753c99dde087c6e453c7804e4e4c01580bb0346106c71e8e351c5a392c729823f0bc613d45a053c38d521a9414d8075277209bc9e153c58d52029c9b153c3802e01d435293c18c4a035c04653bf8452298c2fe8a5ca77b28d451c85fd14654eee14380711df23ab47448f3f047e033c2189380a773074411d53b786ce0be41a653b585c20d5c9d553b3a5de0aaa9d8c27d00ae028c9c086f906ae1b441a6873505c208129d7c35705c20d329d6c07501154eae15592ef04094ea640d870ea74f1aa435293a584e609dc03c829727414e8e13b93a1839608ea9cfc43d0a794e7640c8794a737206c37b537d81464df4390539980ee05529bdd37b02be01d470153978d520d341aa829306e54dce328864500b60c249b95395814e0b029c9c19f26b14e460938e54a71f395474881271bc94e363fd8736a71720b4401538580f24e129c4c6d70e711fd641087f4a70f1ce405186d70df94e1614b823683e707cc00b81fa8137027404d9383838208129c0c2ab26ff028c3ab937d90321bd29bdc15b02ba057c7158e0326f301140445377885a10a49bacf3925ea3d029b9c0b3016a0d529b8ca39145e148c516536f814e02a41aa536d80b64dae14d93698392083a9b3c48b021d4d9602d829b039208429b1c37306a14d8633186c1258f4b1c340535f80ba0e1c1e7535d803200ac0f8535b8cd61b04370c82b0dc2207640e86a2a6b301dc0ac5357888214f29aac4bd16714b2633192c8869f11042af434d869e02e41a65353853e18443b9c0bb06a11b7e36f8772a6a30c943ba86e110161a0a993d3270ee907560e981d50cb14d3e1019144a69b11dc3dc86850dbb1b7440a534b8a1a06b42a853498cca1a029a3c14302d14d16331932aa6374c6c3ba534385b64d06406876390421d8a36dc6db101e1a0299fc80f0db61e2c1ae533d8d921e9c226533b8ce20ef425453398892189299bc1a306a24cd605e853aa66719e432d830f0d2107360e6802c8f0f1b843c353318cde1b0a997c1b506bd4cb63c3876d905a1db2995c6950d851d963b2835f0db61e2a994c82b264f20b43b052e785b61a8c9738764a64b0474178532384060bba3e1c71b0f6b20443da47178f8620b438b53218ed204ec385c6dd0e154c7e3e487db0ef54c7641687c2a63720b440553198db61dc4178531789524c563d887bd905a1ef2989c71b262320443b2530f857e0adc05f530d8cea12ec985c11d09554c2619686b6a60f0a5411a53058d024c0e2a79301901e20443eb52ff8cde0ce417752fd88c211d297dc01500520eaa97cc04d07654bde0778108a5eb01ec21d838f08354bce084802703ed4bc615692ef8e6220643ab52ed86561ada975c05d079516d62d685b50cb14ba635187e325cf204441141cd839a073c32c52e580f6378c21e841aa5c7111405f510ba222429c24e910a8f9b20643e652e190321e9a96fc5590d6d4b766eb84f51bc5105603d8389082914de21a805d07e20e1c1e645338a6e02ec29944158866105296dc6a306ba207c4108788a5b30cbc35b52d7905a207296ac299046d4b4e341858325a320343f0c8210fc14b3e32b8649033e0c1a966c0f101ea060a965c6630d2a16fc2fd92c98d061b04963c80b258b20b441552c38cce1304342415381ea054a960c6690d094afe234846b00594af634292bb8c5a0b6295cc69b059a0cd4191421783a20a5410b52b78a0a1a6428c846509f1) (ReplayFast.packedGroup 6 0x3a3c342851d095a522aa46c1231b6d522e2b08abca91338b47098e08a90f1f043ed883490c3297c55a8ad10d262aa433685230d8620bc410877710c11ece41087b2a90b04847308e131c39520e09082daa9030b1c16d547f861e2b3c33181290d0951f620d8f16a8e708ec76f537186ae4dc4a398c3ca8f72bb45ad8337160151e69b88bd6a8eb51d4576547786ce3982a3acb5b067a2b7a9b8d371066a0cf4646537197920cdc5bd4787a6e20d743c38774a8e70ce45b65471a7060ce4158546b8cda147c3615451858e0b62a1fcf1708563c82a0cc077283150f60cf8354a83308e411b802701724d629ffc07701da05c40ab5371859a0cf41925363824e37260918e0e90c30b1c192485d905a20ac9a242a386661a4c151938f0502372451c8a27145e28d4430885d28a2180451b866326c60b1c9a85363828a50cc9bf52dd9cba178c7344dc985420a8c04980971d8208746e44af7a5ba36ca151c2a3053e025c35482a126c50a8e14f8097270a0a8435480bb0312067c0d1861127be0dcc9ff85bb069a0b8457b8f091e224dc421682a30552390473084a501c64fc257bcb0515f22bdc2918f10a7b309ec13e8eba9343111429c452580aa3bac77189a103364f6204bc09728d6025c15094470a4a506414f942b270a4f7c1a6835506ae02ec0d186110b6638e475d943d1dae015413d93e9085a10a4a1f546f8a46394aa36c1211c2950661509447053e067c9c98355004e005417c8dbf03e2087c74a45258542025ca23829f0a4a50640cf835528d70be4a215419945e289c35486a7030625fc0a192f19b6651ac72b4e1381da4e4a292c2a1012e511ca1980f910ba21845178a27147217ec1998693058e0b6c3b587610f2220b441b877506460c9413d814526fe14943624de7814e02b49bc41fb83f6384c6f3815d1bd5384e0b1815f1c1507ee7078e5702c237b204dce13024238d204bc09b012e4e14a1981fb002a4e4c9ef93b325e20874a278db71b62012c74cc1211b5907ee9c28e9927264f7c04b829f2866026c13e805727664bc410e944f1b6e36c40948ddf0d1e07ec18c83570b824f2e9e58610a76737049d8d4451cf14bc614f827d00ae07049d8841d0c22166497894029d33025c14f9433013609f40fe8057270a009c010802928da029c05d81a30c22106c2cc93b3033e02249ef81f1289e3a645178a3526fe1024a0c53b3804200a405d841b004e09f40fe8057029e4f7c0f8944f145e28d49bf8409276551b60148021004e025c14f9433013609f40fe8057270a0d441ab81f1289e28bc51a8861270210742048611083616649d9d4191dc9026e04b829f04fa4e140c4809528c60d541a882e106ae50ac9ac8027002a07c4a2793b301354ef620d92e5886618925a0ce89031a392a293c2c72875025e9e68097031209f402b9385277a2d0451a8aed16b60874a2781450a4e37046d981c126b208bc013801500520374076874503ea4b946d688090b26375c3678dd106f2010400753bda79a06249c7827d03fa015c9c2864d0c8a518c2f1942b26b2009c00a81f1289e4ef2a15d42b1c5a062c71854639cf2063471d53bda77a1664a2fc5bf25ea50629e6c2a10d991cde02b86fb0e6e028c302820aa78308bc9d7c0a327361d0a565c6a526711b460d1853c8d9b2b2c9c7944728be1b34215842f28951b369c794471596517c06780570502518c6e0807101461b2437b86f90d9a1b443a18735275e4f341208da700ea4f029e6c057271e0a0403880a30df21b4439a86f70d9a1d0c0e0822f0bc6512c2d0820b05c24fa41ab834ca783513c352804727814ebe0e0807100ae0a0411e93a7045e178c6eb944b280216849e693af0415518e03c8297046e08ec11e93a704ba009c0dd944f27264ec40378db2a8bf033c10e945f00f20a5c11b823b274e0074013802b2726518ca30806f28d7049c7165463883a1094215843108363cec79f80d7034602faa2fd46328be1074a34c42b286a519e0938e4aa8cb3b9497a8ee2a8c701c4a22545f843a033c3649445824e38ea364c0570502028c37c86d10e6a1bd4364875728892b2ea238057271e0a04049864d0c8a50cc6db821d28be3a2497a85bf1d0e10bc2d0887f1596518473c93bf26fd517e02b828100e610ac05186f50df21b2436887570e6a517c73c946180f20a5c11b823b047a06ec9d8545f80ae0a04a22d445270551760e085a10415516e02b9383041216847715459a7de4e0aa2bc8090e69515671d8e1702463702a29c0cb018e369aa28c5c72779513e10c821d1b75513640486e4a897375c97a8dd4a893178c76654478126510e71c94431ced5116170834d06ae0ac2a21c1271b7d5106215842f287f3b3497a8ecaa7e3015405193f1023d50f60658dbea8770b649938324a87320b43ba53dd8196031c9ee94011b4d50de05d8354a86b01ec20b5433819e032c6db543185b250be9a08682a85b01d4046542b831a064c72b53bb8e864eec15654299d9a1684796542790361baa9bfd37f055950961709382a847396c73485a125ea399a96bc63b0d464b5c40147418dea1d04051814504651b8637086c2a8433cc49ab8f46a717160c31d938b0fbd507e0238088a83b01cc02b86f70df21b3436887a30e6a081c006840ca8371ccc40d8742a7df4fbc39a54199d9a375ca0180cb25e1)) (q (ReplayFast.packedGroup 6 0x51c3c187d10e2952667779497a6825142a4ad4150145524e023825d039607c2a48c6f701454b86051845125c21bd2a46c07701ba055aa45cedb063e3bc2a44c0790675521631f8360a90701e412982389cdb048c736547f86ce0c32a3ac2f906dd4f560e493d4957b2af44bb546f8cfe0c5aa36c31f028d50ee33f8318a83f1414232851909f54f6e28c8d8ca773067c1498350a6d701c4116415580ee1aa435382910582029c06a81551e3b4d6407681869c170a941b0497980ee1aa435380150096011c0c3815690c30cdc1ae451b80a64bc403b809705c2218432886451c160d5c78e80b9017606240cf81a1061a4ee4031936b1b0625e49ed812d024e38247218e531c7603b41428157068a056c3c187d10dfa1ca4051851b03714f6e02980771d023a3c73c8285068a1e0c9cbc7d10dfa028c21493daa6d71aa40cf836f03424dac7408e8f0d7a4df630c8e90a6d71aa40cf836f0342049c7218e530d7a4d4630c8e549e3b3c1c978477790421dda3a3c7fb0e8d3c1e9ac80ed26c63824736c12d1c61382e97880970ca2191470583070612067c14d83509ca317040fb4e0b957a2f244bb4ddf858e4d0a6bbc7990789358616382db0ed61e4440b8eee97931a3c18c46f38f5a1e143794bb580ba10d41c383ca95bf1d24510c7d10de1236606a8263058122d61fc83d08d8701d406a8263283d18fe407878a8677074414a823a8137203477740978d86025c19d8e0b025a36ca04bc0970d860cec31f8861013622d49b18dac916b218404b863f06761b0c090809a8a4314fc299409b81362f245da937128f20ccc45a88d90342394c35e851d0a42395246cc6a926e251e41998ad106dd22d6354937128f20ccc1b78e3503c20aec56f47758fa21b520a7ce530d7a395204dc6a926e251e4199836f116a0cf404d814f1c721dd446c8e34829f026c6bb80a7067a01dc354937128f20ccc1b786a7029e055c0c38d6100ee1aa49b8947906660dbc02382630119053e0538e0900ee00540a78d611442058c6f48263011135de04d86a926e251e4199836f116a4d640138d411c722b446b0ce35043636c26a0c291041d2f1e3418bbd8d462034410881e81370ba4a3686a926e251e4199836f116a1dd45de947503c2026a5ded371057651e25adc7670e7f200439f48d983c20aec5ad46c38676383ca468e308677025c31f88b526e251e419986c300ee4ffc076815726b2056c05c818903420cec46c81271d1e2ef45e48bb50d7a14742908e90977b0cf408e8d6891b31aa49b8947906660dbc3528da711b20ba46df8775277236ec6e08275048651d246ccde326e251e41998bc9176a1af428e8de50a4323645de433b9bd238c47298db100da0314029833b175a0cf46b4433ba6e20cec5e4852317690cee19d833d1b061464290937d03712af655e8e31026636c255ec12b025236da4bbce511d1a049c6ef48b592ee0cf445a46c39c5a36cc0958e611cda1a3c18b463f8d8618fc71648d98d521a9c46c836e8c7f1b0c60f8c3d012e4dc4a3c83330d521a9c31f80ed26b20dbc0d08e530d7a147472a8c2911b3186c2b1463f8d861a9c31f864f11b2124455e83171c812af660f8c3d09b2304c299946e91b3302436181011c11235e23184cd0a0e4d3236ec6dd0f711dd614893688d9b4c042a846c396da047460940978d86025c7218e6328fe307c61e80ed26b206843ba8f1e812f35dc3618b6d069a218446c88d7012e1b3435486a71c16060c07e89c0812f1aa43528e131cc21e1c72f8abd1cb2078410c80971cb609bc14d93b8957b384c3c38e5f26d6350472d478786ce0d323bac52318251b0e34986c303ba149a361c7750f0e1b0c5e38abd033e0d5414b8b7b06ce218435486930d4a09bc56f82c703c250ea55ecb7b06ce218455e829f1ac2511a55ecbb517920d540d18abd1cdd2f1e3ba8e41290a39fa3bacf071c861b0c5e48693058e0c943ba882d0ec2202c16d8eef178e1a3c0928f1c9ddf198c3414d77a72e067c7304d619cbe350610e8db295a301dc0ac81550d521a9c013801501da07c413181868f8b20bc3b8c8210f891b0e568866f059a21843498d41064a1dd43bc877d105a20443c887610ee220dc16c82ef03ca080c6b094910d85358634993311aee170c6bd85231ac135de6bb85231ab535063378693059a4d42568c2cd0d262b446d2866926a11b361b3819f06aa0a7c6a0811926c61b346e24d419c62520ca444ad1859a218434983250eea20b43b08ad11e0e39840cf835505360a4c76094951ddd2b46353863f0c9e0b6c07c81011a821a3c248478790c21a4c56882cd064a1dd43be882d0f221d8440588372916524c3c382d903ca17346cf47878d260b34192877910221dc43ba882d0ec221843c392ff292b086416c54938d26369499894919b4a36042918d66a91719a43414ad186ae0d3473180771c862b4478f81a102b203b4a3fce1f02463732568cbb517922af62918bac901f20444074a4f8dfa028a430ca5f15a21aa4353886106660cdc19e8a73149e0db41878acf0cc60b1ca45947f29060b6c3b58791102e1a1425684d309aa2af453e948f88ae159aa41c12d1b6151fea3f93412905522e52f8ad110c20cf452786a906660cdc539836d058e0c3c5678663156a1a9c72b8e31291a383c16d80ed0ed64d643c881a1102e) (q (ReplayFast.packedGroup 6 0x22c72b435b83463a02045c0e300de2edc1ab94e7024e0624747808b043a086c1ad834d1cfe39eca6a88b585c2532c141937d08624fc424d8e8d0d1e52b21adc189014e02e402994731de23a94160948311b21864a68823d1dbe37dc7908283018610c49e0408b8172049c5db8e8f06ae539c05d80ad0ca21914381830d01160a0c76f823b0056106c9c68f16811751cc071806f031202ec05c80b300a60d6c78c80cd0846028c37a86f70df2206440d88090dc61b2c3878735040e16643088f210b423c5497a8f1709ea05240ad808b06ea00143cdc3cd07aa01aa045c0a7015a014c045800e86b7290417682e728e6038c02988b5040e1ce43e8879b29e63c5c21484f506b553ce05d80ad25ea106c78a8375094a10b41e448b5817602e405985990c223c842d088b51e290d6e037818900a61a4c37e86d50e2a028c0a480cb02b653cc1ad800f0f120e0c1c2950590424ebe402863a8e07038ca73812700a60d3417087031d124e3627a8a868e07062405d80b9015a4bd420d8e870056129411d811f1cf21c0c141938d27052ede1ab94e7024e22a4328864506660ba41868bb726e2541472b844b275e542a510c07f14421ce2a85ca512a130cdc51d53af80de0a240c480a70172014c10e821b1e063adc160948311b2186411e86231dd638047a98f4703820c7c0618425275e08b2225c2e90512112c55e5507847a08b2225c06f08963a1ca8394ef1d15541e0c48053019a0f7c21080a30dea206429987a70a7e1142225c06f0312014c97a8e890a66102429f855b1d16033405186f50df2206440487a70e6a112c03494deaa0b0ba45db8b9b066e148c5b25503976e540619a8339184553fe5ba8c79067a2f42a7ec11d182d53ee0258108a9f30aec1b754f7863e0d02a7ac0bb0172171c30854f3814e02b4045c02f0062022c6fb5473817202b40dd81c128e553be2ad8532a9db05740af8e1f1bee538e022808aa6ef00c49bb54c18b3218429bbc15f00fd39b677694831d7125e605d80ad082d22a645494c129ce53040d080bb017202b4a4494ed1c1e4ddc4bc4e0f8d4e01c403680731cf237cc7729465280212942b18ee70a9624da4bcd489298225e40938e7892f353040cf8189015a014ca718e6d024e3a04a778e0f050a00c407680a302ae1bd40ad88190dd201fc11e824312f239d2a71c0c92866030ca718e7aa9e30a1413d8ef0a9df37b49ff8e0ea9c704f428d80c9019a3a2c6f6940129c63a224bcc1c912f207c2a76d4c10342536aa75c0bb0172109c2158f371ea616ee2dd8610a9d3178c79f54e7824e39da9bbc429086210b49bb86110b76105c79654e5851a3bb2a71c5e30c363a42a70c3590561533e0938e88a6d302e40599368a98b166410854c38a961142a60c8a91c72522471d813d0a3602ec05694bb1caa178c20b8e4aa97702ec05c8bbf8b661842454c13d0a3606840cf8189017602e405680530ca219140fe830d29762efc7188e431ca6032414494bd11525304a6180a31bd21bd437c8031103220243748735272e086c71a94831c760704a62820b02ae16640ad861100fe395411486bd16e14e5e05c80ad27060814a028e3a9153067c5df8e43051238c406494bb0ca219140fe830d00a61aa41b78e3d043a0d6445494ce977f2efc9cb94b9819250cc73d5397977e4e5c10e81271cf54e5ea5d81a1031202ec056805329720a2473681271c1e3a3c9ff8ded00da537c9cb8738a9bf02e40569383040a5376a028e78977f06845df94db824e3a3aa69c43126ed2efe5df94b92976067c328864503fa0c34a69812729b629429f7d3ef0411536ea5d819f0ca219140fe830d03421a9c35e85230a3a3a4430d8563174d534e5df94bb033e194432281fd061a291a5dfc13d0a36067c10d94d3177e049c9be4bb7976e0cdc5b34bbf8436532c09e851b01760684a5d819f0ca219140fe830d177e070403880ad0bc6536c20b8f3ea9b70a24a5d818900a610c405186f910121cd410585a1024e536674492f51d0d2efe35394d529b21a9c75b86190c463ae45df8eb0a9b3520c77586190c463bb47738bbf8ac61af42a58bbea9af1fec3c054d59cf2520c73a54cb819203343118e8aa97752eca6554d39d4a5346a418edf017602b430c8f210bc6105c78b54cb833e014c3548e311c86032414494cb06de52d410e8359299e22ec19e88f8a99f38c40cf8e4306b2068472994bd0312533605186f510321d5c15854cb8342394ca5e819f1c860a2471880c9031202e405680532982028c37a88190dd2530c6f480311cda3824076815702b60202a64ce4d0c363952a63c357047a0b02a62ce3101da38240b18080a98738c49ff812d1c115306038806d1c7652fea518de8a97b10a42168e4b25ea3922a5dc19f05d252daa5cc19f296f049c74054b59de20ba471e54b3852650f2a4fd49f274152c69b88bd6a7434e8473f539b801e028c9cd86caa9571f443a453a1824e390274ece9d1db601e49d0549fa93e0874a5594af9cf6049c71e54ab8cfe52aca568127157a390c1b38bc8a95b3a041b38318a95719fc18b83330ca2191418654a9a95239c2a41c1cb290552a618f8eeca9370654037949a8f2720243c954a7839609caa52c28f1d751e763c2879ca94701d412b8236a9431004272549f9cee049c71c549d9c2a04b473b549b8682) (ReplayFast.packedGroup 6 0x1e6411880a7017202cc1e294d98b32534610a82c105c20d5c1a054c780a6028c37d87fb0f021be440487990dee206c3a183db06ee0f142cc8211042a06ec170822d298e0d02a65cc23182e13d4a64c4a51c9552fe0459489115252f628d92dd1ce152ee6fe8e0309ea52be2f18412a95b0c7496b544581165224a224a118d7a13d4508540d850a53929c8c6f910121e641ba802b00a60f6ca6283c4a6fb4ddc21793911d211eae3d587ad10121e143cc86ff078a028c1ba837d050a106c77252e18a964b82290c52108a14da69db8f109c834edc7204e838bc6103a205c285063e002c006814d081608ca118d4af011652ec1184bdba86a3cb2175c053281908c69be808b01263a04118808b2912024c9b8937d11524f7c0c480530d523a445bd80a30df2395c73c836f10120c7c5ed8bd70f32178c7414231a6fa3a4402988a901164df4049948926e23a049ef8189046239e42f18b7b01461be440487991d060bac72b4e8396f602ec05680530bfa3a2497a841b1d0e0dd41c483c507b63a0a175c31f26fa22a4045948927be062402980a30df61fec3c0834705c2522435486a526d239d4137823f15e10b9617582e525ad08c69ef92f11cf2062418f82310e86206c37b8b7b014551f697a8f3e846308c41528a5ea7d712949f853e38116522476f88a927be02ec0568053006a06fc007822f06ea178ca3e537d9152022ca4493df031202e405980530d521a949bb80930c4a0dbc9b8937d047a09bc13981c9280208442db938d27d20d649e9c1271c854e369f18f39084e3d029bec8a9011652249ef818900a6049c7218e3b26fa4f4c11f938ca7a709049bec35926fa51ec9f48b050c0239c29e4c6f501454e369c6808aa72f500478b538d824e37a49e48e34a6fb0d6418f8ae2a6ef52ec0455371a9e209fc76f5351a7be39740e08702a5df10a421693d29aef16c477b4bb7863e30624bcc97905160a3476149799db20a2479048d9a7d63cfa3cdc35918f11dfe371879a8e63188c77345ff8bc610421a1c5e3183d022e1a1808b1152062405c80ad00a638b471c8e5300de112ca5e85ff1c7608ec01581cb1c6a086c3988e5505161dfc38180cb018652fc71e477f817602cc2cc85a107a63922398c08b115238b41a18e53015a02ec05c85ff1c7608ec015841b1c9613d471c81cb1c6a086ca5e844b00de062402986a70c221664398870304fa38f430d8e311c9a158c2a58aae8e074e1c10345ff81160d0c72994bd1c72112c4548e2d00de062405d80b900a60a0c2ff8e550c22166438182070e721f4437e80a30e63032c0668e3d0c363932381c21d0c3238f22ffc08b1c720a0c1a18e53297a22a4716806f0312014c4bc8e4b09ea178c71880c901461bdc40d87a308210d0e04588a90ca219140d1830d1c8638b471c8343043a086c71e8e35290638ec18f86191caa17fc1018b710bfa2db22ffc08b1c720d0c10e8e3d0c3222a471681a31c86086c71a94831c760c7c225806f051238c4064818900a61cc42ff870318711cc672a864d0c8a08cc61a87430b7e206c97a86f71c9610ac0514703811638e41a1821d1c7a186472a88a91c5a068c721821b1c6a520c71d806f051238c40648189017602b402985e30c02392c051862325ea106c37c8e4d1c920dd440483df1aed17fe32686451caa16fc2f192f51c950d0e0458e390346390c71886510c8a0c341a193712a06112c4548e2d00de0a2406481890176014c2ff87390fa21bf40518409286a392a2ffc289040a0cd419c8a628687022c71c844b115238b403781a31c860a2471880c90ca219141868189017602e40298343040e16642ff86111c7a39542d08e4925ea392c21580a30dea1bdc40c881b0dd21d0c3818e3b063e178c11945ff889622a4716806f1c620324721818900a61aa4150836f28f2236472a85ff176d112e05c80ad0376070411d8e3a8687014c04581a31c8622a47168e391c62032422582890e6220643ab8343056252d21a1c08b1c6203244548e2d00de38e40d18e430512062402987390fa21bf4051873510121dfc3a286f10e0638ec0e0831f068608cc30093508e0722a4716806f1c62032405c80ad046e528c11e93771bd1112e0378289031202ec05c80ad272e1ce439887350fa2206440486fd0eae1dfc0518341063e38ec11d8237005608f420d82ab1c9638f4215841f2991022e0c480b900a61944322812729ce022c381833305120ba418692ef271a4df406194ad0896537c6f687352946202473c877f29ed52b619988a903494df619988a9034a0624174828925de4e3403780530896537c39c87d10dfa028c9be8b7b885610bca6c444b85d24e3419986a906de53fc2258b7aa8e722d4104538d9152395a977c8a91cae086c10e82e90512062405d80b900a601bc73d94cb29aa070418f8b7106821dfc3c088090ff61cd439b820b29823a42381c1270e063a02746c5e31dbd2ede14580530196533246cc27d017602e43088599040e22d697782b08e07049c1ad8e8f0116539c4548e57116a1c0c46c827d050639ec73c82bb270923664548e5700de062405d80b9015a014c73f83671cf6032c46c8e910c221664158875b10121cd4103940329b9236673d843128c21b2473c48b59152395c071806f0312087410d8e7f1cf6535445a87868117049c4548bb706b6)))) (q (q (ReplayFast.packedGroup 6 0x10fc20b544d84760f7c76681cb05123ab4454c0a3043600d409fc6f9289a01aa045c8a9027e032c06180cd0116397c6f58e6b2802186ca5f546d8b6e0f42a33c5bb1dee186c79853979ea6129472a53779dbe38ec7758eed094a1af46a74e019c0250047a34f219c0650047a44e519e823cfc35e94ca9bf33c7c78c8df709ea4e5a118ceeb1be63b9c27a94011dc9022e09f80cb0192022c73d8231276e39fa118c13f0192030c6f680cd1d165004744808b291239e49bb8e910bc63a0418f8bfa827f022c45480bb017204fc1188e6725ea16eca5f4dc98bfe3c5a1adce551e42038c18f814c84630d6c09f88a9011652249ef8189017602e40298dc90346391c9bb82311ca24bd46fc946d0e1e206c37b80a328ce50fc18f8c23183e049c3008e90a8db05240a580e3063e390a118d3771b92068c1ad80bb1bf208c46f392f5287e0c7c5f94de7a86a4e32118cdf926ee02e405d808b027e37240d18e4706b608c4454948927be0624053805301461bdc40d870f0e861e8c9bd8de725ea51b4071814d063e52daa36ce431c96102ca574de79e2a0c7c6f34dc9811652246e49377017202ec09f8e47271e0a1c1188ee9a76e3b726e4d377011608c409f8dc906b622a4a4493df0312014c05194451dd14df6a448edc9dd31bec3fd87cf0dee206c3d187430e1e4f7c0c480bb014e4df40a5814900163ba418f8f151e424bd4a578f169dd31bec3fd87cf1dbe3b8c73c8eeb1dda1af4296853f0a9615247738ee907ee11729bec189014e02b40ad937d26f651b4a768e80a8db0c7c6f38c23183e4bd4a34c6bd29d14dee7488f2126f60c7c11e814d001208b29becedf1cf23bac77686bd035a14b237fc6ff01452dee72984f51c950d6e09f808b017602e49be81a31c8e0d6c72892f50b76519c0938b7aa8cf39542158e4a9c8f391c14282871e2a16ec7904e47a9123b7c77185bb28190d6e1ad937d034604fc454808b29124f7c0c480bb0172014c05186f710361c3c3a1946725ea16ec6fc8e47028e0024071823327c23952723d37d1bf2068c18f8e46a8cf39247718f1501c651b21adc35b26ee519c5bdcb7b1d21519e09f80bb28d2519aa54c3d50795519e0a1937508122fea9e9d46508563bb21add37d0346022ca44937706b61b0ea0693d286b74df49bb8143027e08c4454808b29124f7c0c4805301461bdc40d870f0e861e8c6fc8de725ea1b0c748835b1d123a0e2058e828d87050c0ad82311152022ca4493df02ba057c0938e091bd21b0ca834de782b63a1c0ae815f1c4637ec3618de729ce3aaa9f1d48927614df69be9391a9b6394a9bec4f51ca24bd4a338e889ca304fc720ce87024e39226e4c0bb01723724a698f3729d651f26e4c5bb0c363cdc2118f3083f73c5478f92f509ea3c5a0d2d46509ea3baa09fc8a9011652249ef818900a64ddc9be813f1ce239746e48287014504fe0fd93770116522409f81a5183e39040d18edf1e42537c2f18f169c8304fc0d28c1f18464df49bb82311152022ca4493df0312014c9c8938f014617f47208c1d27c6172407186231ca22f8a09fc13f03f64df49bb88a9011652249ef818900a6069472080a329c64e46a54938e9c8307ec11888a9011652249ef81890dee206c387814901c6390472141a5a6fa4ddc454808b29124f7c0c48053034a4e4405154e383464f4e76f82871e414e460459489271e0a1c9d841a583f606940d18e47a7a60d6a0d2c231011622a40d293b71cfe049c9be808b017602e405980ad1ca613d4725841b27220e2472354df9152022ca4493df26fa062402981fb26ee3c8476f8287014602ec05c80b3015a537620d939107123c4a09fc13f27c552a61438e3b1dd612946a586031a9d4f8e9f18231011651169db93a0a7c7056c0fd937d26ee08c4454808b29124f7c0c480531dbe3c84740828702ba057c0518e1f1bee1bdc3618de710363a9411e86cb0e864f8a0fdd37d26ee22a4045948927be0624029940d014607ec6e4414fa7be5114611814d01c6053aa22d4a9063e38ec77586bd094a14c26e4d37d26ee022c45480bb017202cc05694bf08364e441c48e6483f7022ca448dc903f6537c454808b29124f7c9be818900a64ddca0680a30dee206c3a1870f063e051c005800901c608b411e94dd1ca30f7c7264e21891613a26fcc08b29123726a228e7883f722a4045948927be4df40c4805326ee503405186f710361d0c3878231014e02e405980ad02b637246fc81fb1ca20c7ca63814d0012037c1168e21047a01240444e519cf2057470b4df99b92056ca6f88a9011652249ef937d0312014c9bb940d01461bdc40d87430e1e08c405380ad29c60c7c728814d29ca002c0048df9045a08f404494dd07be37faa71c15b0116522405380ad1cf2057ca718df29b9353cca868dc91c6153ce045948911524f7c9bb940d26fa062402980a30dee206c3a1814304623944a72815b29e554360ae81271c1153ce454808b29124f7ca8381271bda39e4a798e74aa0f38ec6f48e3529e7379ca73c1bf2a0d53960af8e791cea06fc121822c9bf3022ca449377281a4df411888a927be062405380b9016601340228df3298e37e2728c15b011622a405c80b303921b0c10881fb00963942a6fc62304615376454808b29124f7c9be818900a64ddca0680a30df61fec3c086f91012) (ReplayFast.packedGroup 6 0x3d1c99c950d0b32084410a81bb05c208cc2fe8346a67301ec9f14f299ea60a1c79b80531dae07042d0820b05d2394a118d39100ce3d4c79092f51e6e10bc03d806f1dd60cec76b828b0b4208c40d28f1f032a3ca2118c0671dd63c840658231051e3c0a794c07b06763b5c79492f51e6e4ce41759369843a3c0a794d2f51e6e0f6c1ef8f29082a3d1a99cd2f51e6e01ec045828f1152538c1ef8f469e43019ca764eb78b4230d26fcc28f29451b2676b9369012507ee045829329e60d420d2c06f0116014c03c833b052e3b5c11d8355051606ec0e582e11d6e086c10287390fa21bf4a8980a2828305040074067a722022ca6781a50d92019c0fd80c9018603346fc829b182e024a0fdc1a52722533c3648067271e0a1c03d94d3032e01bc02980a30dea1be440c88090f4e1e64790809303f637d4aa28f189e434e44a69806f032e0694a6786c900ce4e3c143805301461be440487990dea20643d3808b0522538c79093390116538c97a86a72a82545c6fac07b00a637d2a6fc07b29bd3c86045829129c601bc0cb828702863c8499ccf19276e3c32790c29100a6028c37a88190e424bd4045953300a6028c37a88190f4e1be4404879900f637d61ef84510a325042033c19700de0c7c03382912a5a01ec03380bd083600ac148828529a6014c05193390df61bf435e87fb0fa21e043fe83470c160b8402d85990425019e6fa80c3019a3c8435e95211872298c03385c917d937d61428df52a3e54aaa6fd3e32a194ce6352933900f655147a44df5a9a6014c05186fd0fa21ff437d87fb0f02016c6fa86bd068e0b84a6f860a9beb022ca7194d300a6028c37d87fb0f021be4404879900b64bd479c8f4929d60d1c1708df529bf166410a4df580a6028c37c88090f321bd440c87a729bd1b26a67952f299e022c36480c9019603346fa8c17a9c63a2a364c1a52722305c9c78287299e4bd403d94d3032e01bc02980a30df2202439a95230d9254f4a9a95458866105aa9ed4d300de065c9c7828700a6028c37c88090f321bd440c87a72a7a1684a6f553da88e3b0a364d38f1e2a3b2c3648ef6aa474e44a69806f032e069460b938f050e014c05186f910121cd43cc86f510321e9c32294cf25ea19342df808b0d4e538ca9e95412a4630e4aa295179d0e158ca8b554587be1684aa1d4c31ced548e0378197050e014c05181432a4654eaaa0d2f5011653aca9fcf1506a20d9c784553daa6a3cc2a91c6f510321c8404595232a6754cc2a58e86aa77022c760cec31d820d42a91c6fd0fa21ff41439522aa730b841aa54e380f6538aa9ac2870116014c7678f19038216841aa82e1041554ce78a835106ae06e47434c17a7221914a6792f50c9a16fc0d2819700de0c7c14295350d7a30e4a8f8c17019a54ca60bc6bd29a6014c05186f50df620643fd87a70f02305c1a3551f886650d260bc07b082e1af432292f50c9a16fc61c94d30866547c2d08c171d9d547ea8f8eca982f0f7c60b8450aa6b54d406180cd1e4154d676c82850c8a4bd432685bf00f6534c02980a30dea1be437d881910121fec37187990f0254d4a94953787121062a9ad2f51e7201eca69808b2a6a53ac7a494e388660364a71841aa9d7014c1ef94eaaa6b30e41a3951f8406298aa75c07b0a4650461e193e386ea10620d2d3e3272206949c794cf00f6534c0cb806f2822547c05e8279052e0a3c20d81fb1d863bc41c485a101960874a758f12aa3f5044a8f94ce9d830d9c760551f80f6547aa99cecf0b423cc2a08c1a5299e4bd49c894d3032e01bc0298eed1d763b7c145953304625044a985533a99e54be03d952eaa631c04045835505c2149471d41a5a99e01ec0d2952f817a105aa96c0cb019a37d66fa94011df9305e28c8c16aa571a94312552980a63b6479c8f051e56087401b83db00d50696a6793910462549c0d2551d97da1724a8e5527a912534c037819700a6503405186fd0fa21ff477686bd0c1654862cc951d80b601eca8e8210846301ec04580c10196030c06682310476007405f84331dfa528c6ff41a5a722533c03d95212a3e0692a92c0310105069635e939129a601bc0cb833312f2014c05186fd0fa21ff40d28ebb2a471684305552180f63bb4a8fc23b2a3b00ac20c551b81461bf43e887fd0c15394621a8f2d063e3942a8ccf410c9a1914a8c46c9843a1b22a8cc5bf285230e2a8bc54b18591dfe0298079067608ec766801d005606ec0e5828b1d5a028c10d80350dea1c0c40c85990efe50a2a8ac0532706087478583671df1544e0c58e8eaa23087445a5507883e014c1be9506aa1f18442cc841f019a01bc029828501461bdc37c881b10121c3c3a18799081654342d88f36aa1b014ca83c3df078922d645a9382a9e70d9c78854ed9d1e049c5bd533d81464cf437a48a980a60cec11d8ed703960a244548eb69beb032c0618df4827f04fc05154eb87b60baaa74c1c129cf087438154e5a61e0d9c9b954cb80f208ec00e86a90d4a01e411b823b017e072ca6554df8846033402983df08a214641e354c580a606ec00681c1078a5314766537982b602ac058815d02be38949bc8dfca723537c9c854e3803e02faa6fd4b7299d536e11f82a2a99f13d4a678b7aa997035c13b54bf80f20a6411d802b087e106aa26c0531dca3cec03c833b05320334a2654b780f6)) (q (ReplayFast.packedGroup 6 0x114428f83c6829f0f7c21083b5089201bc02981950c3225e422380a3029e082261ec0290831053e037819500a6028c37d87fb0f9e1bdc40d870f017a02c4033813d029e4e5c45494830476129471a81bb29e638e2104c6f910121e6405883df0842014ca08414580a61bdc37c881b10121c3c3cc83c302830654033806f00160df40a6831f1c01019e04580670412050406080c90196030c0668e811cf637b4149835100ea3a2c1b38437028930d630b938e982f022c029829f06a20d54308835705c216642d88d771d960874a39414180ce022c0a0853c905704f4a1547418526305a2cfc07b083505169b980be8283019c3528437088a189404580bd0412019c220953f00ce111421b86a50c4a022c05e820900ce10dc0a08f1906a20d9c786414180ce111421b86a50c4a0824033843d1d06050478b93b71e1505060a28e830412019c222938f02820a1c1ef841d017a02dc28b806f00a60df42f18c3d17d23a1c61a859f0ba6084461d81bb268a08cc3a0882b0e8a206441688090f4e202c3cc84510d0212e41e14e8787be17245f44145883a01bc0338445271e05041438053028a028c37a88190f4e1482741c20900ce050421e80bd01163a0c7438f1706a20d9c7854e8780ce111432284410c9a16fc104938f017a022c2f18c350b423b02741c20900ce11149c78141050e10f420e80bd00de022c029814501461be440487990e6a54ec0e085a12a0e082ca9c8f168283019c22284370d4a05043124df185020a2c75f414184120504a448ee91dbd05060338445271e110432686450b7e05045fd8bff0dd717f45fc41418412019c20e80bd00de022c0a281430dd605046fc8edf06a20d9c76e414180ce11149c7843d083a37cc6f8828b02811bae01880810dd6206c3d485208413019c045820901923a0c9ab8e86a9b30ba45b6c5e316d93ade21b84411e613a0e10480c9018637b403a80cb1cf6536418f80c101163a0ca7684171d6d53b602d8291017d3a0e033843d1d053ade1da864d0c8a18642df8e891d2239dc2f18eb6a9b339e46fc8deca98b37fc6fc8ee69d07082406680c30196019c21b8f511e763bf46ff8df91dce0c7c2f1806314bd234e38787430f463a0a104c06701164e7c033808b0412107429e45bb853a16ea104c209050a0654033806f0116014c05186f710361c3c3a187a311a653147419516a98b234c033808b159614f29bcc0530b321c0c10e8d76846306540378230959711042228f3891a7019c045853d04120a14037819500a6028c37b881b0e1e1d0c3d194ed1d06234c02d85fb0df220243cc831f00ce02f421b8f3b07be5314116823d159602ac05e805b00de065402980a30df61fec3c086f910121e6437b881b0e1e4de4a6c950ca6f301bc005814726f23a2235cc6b925ad234ea7685fb076a0824142806f032a014c05186f910121cd43cc86f710361e8c3a1870f063e022c32686450b7e3a0c766951928520704381820b11a2234c116821d067208f477c8bd50c464c3c79d8e892a1a4de400581469d0706540378e82aa470a745df54ed84120a14037819500a6028c37a88190f4e019c290808b0a7a3d4621b84451e9108260338f510411502603d843d082d3d46045939e8413019c0458f2128123d44146819500ce01bc045805301461bd440c87a704125224a768ec7a9123b1ca90c08b0a793b1e21b8ee70a430f7c29042099ea20a340ca806729d605041048ec6aa2f4d5c7964ec780ce06540378ec72a27022c9ab8eca9d8f0a3402980a301163b1c03c808b046e08f49ab86f510321d5c1468ef7043a0ab2104c28d00de065402980a30df2202439a83b52a263b34a148ef9043a08241748e4aaa2701bc02980a301160df46f78ebf1c2a3b1e05e853c9c2b01e437b881b0d961bd440c86e300de014c11d8017004e06ec0e58e95006a087c007806b01be0f841ed8e151da64d9c7634def80f2014c05186f910121e6404585a12a0e14f405e843704763bf40dd94e6828301e403780530146019c045828f290637e411b823b047a06ec0a093570dea2064374806f2a4a37ea0a0c06f00a6028c37b881b0d961bd440c86e91bde00d4a798ecd1be20df40a054f380a6168410d87029bdf1bdc40d86cb0dea2064374806f00a63ab46f7837d006205060a0807ea9d70a34037819500a6028c37c88090f32022c7728ebb29d653b69ab8ee2a9d7022c2d095071dce533e21b853c9ea3019c790808b1ea250269ab938c9ea33bb403c833b1db20ccc4bc819500de022c02980a30dea20643718e6d1e0a08747a893571e713d46045940907c20f7c7a88f49086e156c29c540980f2022c029806b006200d429e8e031d7202f4a044e6d8df2202439a8eed00f20cec76c833312f2014c736821b037a08141748e54a9474f8c796841f0c2e3cc29f1c4270842185c79d539184fe0a2475f5369853216c4308533980a63b2c7718ef700f20a6411d821d0376081a790c08b0d91380630b944c8d93111429e423181c60ba49f84067a722019c79092f51e6e08c47008f291e3e544c0fdcf530d920a1c217806f00a607040fd85a126d21c0a794ce0100de065418f8f289c03030c0668e009e5301ec7948acb2a8a3d1a794d2f51ea63cdc217828700a6028c37c88090f321cd4794805b0df61fec3c086f710361d0c045829129c6) (q (ReplayFast.packedGroup 6 0xc7c0a6800b001254341168599047a53426f3d4891dd61bd440c87a71d8d35be1ef861900ce01bc02980a30df220243cc8d6f271e390c2528d4b078e17f46a74d6f80de11241da8517088e02ac058814f0522016c0338d6f063e308ca6386bd2a6e3caa6b7c14f0522549a508c195032e3c7a19fc4490d4e152c2b1833e8f2f3a041428e78867f30646ba8d7104560cfc76f41418df220243cc86f710361c3ca83950d02823c5a3bfc61b1e1906960d28eea8e63022c149835106ce39fa0a7c08b029e0a4c1a883672741102e9f780a2879701e47468952829f053c1e586231e310f2e033808b0796107429e840a8bff10746f3440b883a1864a698f53085e10aca3e8f0a87970f2c0a7952100ce193432280b1017a10dc2208445087a3d4475b8ecf1e7616fc2d08d7b183a35fc2f1833729d631cc15d82368797053c033808b081618641e58ed71d9e3b6435e80d91846255c4ad80bf063e52921e5c19500de014c0a7840b0c3225e405180670bfe0ed497a879707960c7c60f946918450f2e97a83b500ba0654037808b07961cc4a32828f0efd0f2e7a38eeb01b20f2a398c05d00ce022c35e895b142202fc1478730942304f435486a701b20354a628e8b030a057c5084797832a01bc02980a30dee206c3d187430e1e019c73682eb26e917fe4bc814f00ce022c32686450b7e3c2c2ff85a1129e30746bf831f0d7a35dc77545ff8dee206c3a1870f032a019c0378f491cda036418f937b0295102e0ca814f00ce01bc02980b1017a18644bc80a30dea2064374840b1c0210d47a38f490d7a308c18f8ee7298a08ec11b8031002e009c11e807f01fa056c0848e2688170654037805301461bec3fd87cf00ce193432283b50b7e102c76b8ecf1db2148635e85311afe12641de8ed3080632fa205c19500de014c05186f910121cd405e80b100ce102c2d08c1d1afe0c7c19e86bd1dd65014105440b832a01bc02980a30dee206c3d187430e1e019c7a48e6d08663944175c40b0819053e0a782eb083a5482175c2eb1d86053c045853d00ce01bc2208445087a3c549c78f170b420df4a83840d0f2e104640d87a285d70bac2108425083e18649ba42eb829e022c175853c879701e414780be8413014c1ef820885d706540a7806f00a61104222897901461bd440c87a705d6148476542eb80de065402980a30dee206c3d186f510321ba421e8441017a02c403382eb07be2b2c7968411081a178c0028dec85d701bc0ca805301461bdc40d87a30e861c3c37a88190dc61914222864d088216fc21e806705d63cb46b7840c85d701bc0ca805301461bdc40d870f00ce0bac18f814d183a038c2d08e5485d701bc0ca805301461be440487991cda53ac2d0948305d6541c10d8eac829f019c0378053029e17fc71a83cb1e3e3b0c78a819700ba4bd478b861912f2028c37a86f71032206c37187a3081a0dd4a548ee89c6b108c20f88d8879706542ff814f00ce01bc04580530c3225e405186fb0ff61f3c7858eab25ea01bc0ca805301461bdc40d87a300ce38d41e58ec1063e308c76e819500de019c37b881b0e1e0d6a760c6f710361e8c033806f1d8239b21e5c3d500ba0dd41e54e35a5ea1bdc40d87a300ce01bc71a9411063e308c5db8edda95e3b72a08c05d0dee206c3d1806700de022c6bb840d28c938d637b881b0e1e1bd440c87a70dc60654033806f00a60014005806b029a052410d831f1c693c2e79b8f390d7a308c4ab831f1dc635de1478d769bf7014c05186f510321b8c03580030e0535de03c8237057b0af405f45ff829e019c0378053016202f420e8dfb1e3e3c540cb92f508863c5c4bc938f01461bd437b881910361ba43d1840d000a35dc2ff8ede9aef37e411b8d771bed3ba697a8f1700a60dd4002837900d63c4c10d8ea507ea164c743c04f075937ee20e814f00ce01bc02981951bf625e405186f710361e8c70092f51d063a1c7604edd8d7a3cfa760cec10d7a33ea760c40d1e7d3a1e0a7805300ce37ec20e806f032a25e40518e831c021bdc40d870f0df61fec3e78ec11d0e0f5437e87d10ffa1be44048735016e0dd4005800d029a0f3c2cc820b067a182a741c6f710361d0c387819500de4dd4736840b1d053b060ca841d1d573b5c76c86bd0a5a152c73b4e878dea20643d3841d08993a0e37b881b0f461074033806f081a4dd2298c6bd0a6138d6a6a81ad08a138060338f371d963ce435e8c23063e3b8ca418eab04362ada6fdc195083a02f4058806f087e110c7968ecb0512028c37a86f71032206c374870f0e861e8c2068005081637b67718df9046e37ec6bbc23d010535be0ca806f00a60014205806b1dc6086ca418eaa829f019c03780530c9a19141da842107be053c30c89790b7e35bc78f8ec3271e065c2d080a31afe1bd437c881910121e9c3cc84510a3e08226b7c14f0c3225e4210806f00a60654051805308420f7c1da86190df220243cc82090dee206c38786f510321e9c0ca86450c9a16fc5db943508921a9c2b183df084235bca8685a12a863b5a5dbc4490d4e158c0338f531d2239b42a58bb69adf019c037800b06fa0efc0a48e89035a35ba104c3b507860f1c1ba837d0b3e50a47a0414f87be10841da806700de014c3268645029e3c7c76181970c324e3c4bc85bf0b42028c6bf86f50df2206440487a70f32) (ReplayFast.packedGroup 6 0xbe4292870104f61c146a5822b18191c061ef814f00de014c05186f910121e643808e8d0e0a3c443ad94c88e0b256c7814525876a3bac7728e3b06fa149425287050f3a0f0a0fdc3df029e01bc02981fb087e0514a44814f00ce01bc0298edf1db63b9413f8796828b11240a786a5028a1892372cdf1271d051605e814f0116014c2228145013a065c5088ed71e060d441aa821d06ae0b8415988b51dd50ace05e80b1047608dc0dd823d2755051622280bd029e01bc0458053028a0d5417082b31dae3c0c10e827d014651644a942b3829e0acc11386e511534f643cac2831d7d1b96159808b017a05141aa82e106a20d5c21f83df029e01bc02980a30df220243cc87350dca1d6ca8a8ecc8eb701bc02980a30df220243cc86f710361e8c37a88190f4e0f7c033837d2a0e104c2cc93cb0452114429f8c188dcb014c77c837d1c810ace05e808b028a0d441ab843f01620f7c0a7806f00a622a411d8237039608f44a9879504fa3a5401a821f00d61b94404875b05651e5605e814f00a63afc77c8e9d06fa00d410d806b0dc620643ca8e418786256e2528e3c92a702f4058808b06a20d5c4548237047a10fc02980a30df220243cc873512a64f2c9c08599043a541c7664953811602f41aa82e101623afc74e821b27f522a60298edb1d7609f410e94cc828b111405e80b107be053c033806f028a3b5c7818f1f043a22a4775833f863e29620a2c43f017a02c41ef814f00de014c19f81450476072c42a8ec31de23a9413e821d006a04fa42ac449029e019c0378053272251343cbc0a306fa1e5a19fc3df029e01bc02981fba9e24cf20a2c43f029e01bc0298edb1dbe09fc0518145094a38ea0a7c06701160a840a7805b052207ec20e833f10aa519c9c7842b1056036405f895b0c02254a5edd3570bfd215619f841d05220ed4213882b29c6186c9c6482ba86a3cea19fc41d0842109420f93750b762f6a0fdc82b067e053c148948900b60a84033813d01161aa435381fb1c82519c9c793b11c8e0364a7180bf00ea254c0c285e310aa3a240af8dfc9c83391c21a8e409c8f3a2c0938e4c9bcf3adc301877f113637245db83429b933c6421a8f14976f0c7c35e8c229137180c7a484351e711dfe77384351dc5180e21c84431e6107ee19f814f05225224033808b11360d549db82e1176e1dfc9c78de70c0614f40fd4bb79136053c045829106aa0b8419f948900ce01bc0298bb7271e379c30181fb086e10f47738f3b050e37226f3c14f01160a4419f948900ce01bc0298e4d1c76538c1438e4b1b93028c75584110ded180e03780e3094a352c6a7860327e12ede03786a7088a10e470085631dce393460c80e3094a352c11593f091370cfc0a782912912019c037808b00a6226c30c86c301461bdc40d87a31c8e2edc0378053029e5224148833f1136186436180a300b6019c0458dc9063e308c46686bd017e03647a4489b867e053ca44806f00a6226c70086c30146379c78c84371e3d379e37b881b0f460cfc700814f2912019c0378de70f5610dc21e8f511d563cea700c44508723d1a44dc33f029e0a44a44806700de022c029889b0d86028c37b881b0f463804723cedf1e324e3ca718eab1e2d3806037805301461bdc40d87a30e1e145c055833f029e0a4402d80671b920c7c61194c7029a1af4795800b1e9210542068e509b931bdc40d87a3067e053c148948900ce01bc0458ee729c635be7008ee4913701bc21f84391e763c64773837d050a028c3cbc6f710361e8c206433f90560cfa20bc53d14210cfe19f814f1ade105c9db95211e21105e19f8e83029e022c14883511ade112403386a70a2e158c60c94e50576254c114889a867f35bc0a7808b067e105ca9187971e3e4d5c78a4797a912019c045853d06873cdc7758f5325ea0c7c1a18f3e882f01bc0298d6f029e0a4419f8e4701461bdc40d87a32912019c30c87971b910cfe6b7814f2912019c0378053067e105c36180a30dee206c3d18bb71dbe4e3c75594351e2d2ede37b881b0f46053ca44808b129b14f43d5c06700de3d4c7758f291d563cfa20bc14f05225224a908f1f00ce3baca87831f082e3cfa19fcd6f029e0a44a44805b00ce01bc029833f0d86028c37b881b0f461e5c76f938f1d563c5c03d94dc8f2f1bec3fd87cf0a2e053ca4480671cda2eda19fc3df029e5224033806f00a61e5c7408517067e4b823cbc14f052235bc30885992912145c1ef844900ce01bc02986a70ac61eac3cb8e7901460c7c0a08417919a105a3d5c54b298625343d54d6f829e51146b74ead88863c22755c37d295d3a361e1800b06fa047c7254e83829e4edc9be41fb83f63baa6b8cd831ae239fe28f8d4a9833308c60c851f181935be6b78e7f032a28442208f149cff35bc0a794890c321b0c033806f00a6028c37b881b0f4639fc6e4cedf1e2a4e3c97a8dc89cff053ca4486190d8601bc02980a30df61fec3e78d6f00ce3a0c73f8e8d063e307c61185e30bfa30742db8f37087a3cb2746ceeb08823b8a73fd4891cdb1af4611852d063e152c73c4d6f9ade37b60ca81931c8535be0a794890c321b0c033806f00a6028c6b786f710361e8c6f68f1f087a3c5c700c37d081937b60a794890c321b0c037805301461bec3fd87810df220243cc86f710361d0c3878d6f01560a4402d80671bce))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c4668c2300de02ac21b84330f5652ec35e80891c56012c75c40eb800a0004a4480671dce03ac6f38ee30457016c1fc946c81d703ac000808d00ce022ca44853d26ed03ae0009489000a3b9c6f6806f00a605040a7937101461bdc40d87a300ce10cc6b7408d800a37b403780530282053c000948926e2028c37b881b0e861c3c14e80eb0456023478c422b800a019c037831f119a05340a5800901be056c116823d048208fc30b8e271bfe3ac4a91804b01560222075c29d29123b9c046c439177d00060028ded0282019c037805301d625e405186f50dee1be440c881b10121d5c38787a30e6a08ac000808d1e323c54761938f25ea087478b9403295e16641bc85371e2502360338005044e379c4bc831f183e50d40468145a8923b62046cded00de019c18f8c2300a60874a0182b106b5000611580051bda01bc02980eb12f2028c37a88190dc605040008f191e2a37247618edf00ba087404685371e2600dc3ad408d80f216642904001845600146f6806f00a603ac4bc80a30dfa1f443fe80011db23b2ca898ecf00ba10d40a28ed6800308ac6f6806f00a603ac4bc80a30dea20643ab814100ce08743808079011a182c05a80bd0b32000455b82b18bfa307c19b82b08003050410e806f00a6028c37a88190dc63ce4000875b80d60f541e84701845603ac0a0814f00ce1aa47769465080e53ac1a186bd06de1e6c73c460b80f2028c37a88190eae102c38182e10376540c11c823d0555023603c808d028108ae6f6806f00a603ac4bc80a30df2202439a86f710361d0c38786f510321b8c0a0814f076a54ac115860b063e3b0c9c7821d0b42500a305c6450c9a16fc0a7806700de307c61188cd029a052c60e800901be056c2fe822d1c5654a411e8241009a380c292c0d7011108ae07589791bda0504037805304563b0c76f938f043a01e42d085218e06105e0dd8239047a4dfa115c067029e03aca9586450c9a0ed42df8ded00de014c4bc80a30df61fec3e7814104563b6475d833f2a42148476b433f817a10cc70a837d1d9908ae03380eb0c8a19341da85bf1bda01bc029897901461be440487350dea20643ab8141043a08ac03c937f056208f4a81823905c206ec102422b876a3bb4a2d85a1183a0cf46bf408d8476023411b41fb80a6028c37c88090e6a1bd440c8757043a51c2075c1fb0c2e050400280671d9e03ac78c41fb8c2e05040028ecf1dce3c641448079053208ec11b8195011b06ec11e808c828300140a7806701163bf40a081fb1e0a08ac77b93f5086a0bac76d85e3156a0fe40348cba85d70a5ca65422b81263afc78286a90c9a191435283b50b4216fc6bd8c1d1566086c11582270bc608a477c8b3f280209ca115cedb052e3a720a0c005029e3bf403780531de206540fd8f05051a028c37e87d10ffa050477b843500ba3bc4782828d2a423c0c0a2c6bd0c160fe42cc83d08283053c778819503f6001403381451dfa050421b9520828b52240a241fb829e001430b8efc828b07ec76d4005800a1084212841f1c6a3c849ba40eb843a0cfa002c449029e1a94002862481d30874a23400180de014c05186f710361c3c033802f0002000c0188149011a380c0ad823d01210236037805301461be4404873500ce08749c0950104090016002808b011a0a7c1aa80e92a460be475640e9829e03a40758c1727b209f49b48eca81d7022c14f835505c201bc029844508863b2c79b821d04fa065ca3080a328b23b8a074cef708864da42dd8c170f2a3b6a046c005029e019c0378053028a0234a44952326e2111421f844314223cb478a8ee301461bdc40d870f0e861e8c175408d800a05140458525082e00140a28525029e01bc02980e91e2a3b0c9b4821d04fa3b7c0e093790c2202bc054937f047a090411f8df71d4a011c04640e9800a05142fd814f00ce01bc029869304fe028c37b881b0e1e08ac18f8c1f1846053400480eb01d21c0460e85710cd61694a8287ec8e0316c49bc8eca8457053c0378053000a051413f80a30df2202439a85250e023b8c115805d0b620f541f283cd070e3b82380c29926d218442cc93388a4b019c0378053016202f4222844314223b2c78a8289043a028c37a86f9103220243ab873526fe0ac411e9503046e0b849c18ee2828b17ec0a7806700de014c3498ef11dee065497a844326d23be42dd8edb29163afc9c881c1183e308c9bc80a30bca307437b866b1036169438787ed029a208407580e9275d0016224814f0d4a00143124141876a191432685bf1de23afc7828f030d7a16846bf4005828a0f7c03386930bf60014199829f0c2217242e38cbf259232f2002c1452a46022c20b83df029e01bc029814129e2028c37a86f70df2206440d88090dc61c3c3cc873503f6149418f8ec3043a4e0c035800507860474721452580ce01bc0298be3029a000403585d3293e30820fdc06f00a6053ca7880a30dee206c387822700ce522c0a680e31c7905060a781fb02824e4413e8ec2828307ec0a283df00de014c051822b297e0a64a608140845701bc02980a30df2202439a86f710361c3c37a88190eae1b8c0338ebb1dbe08740358001000605341028335056107ee0a78ef11db652fc42a41458892053c3528625088a4f9421f8445028a522405e83df029e019c045805303f60d441aa835705c2) (ReplayFast.packedGroup 6 0x19341da85bf12f20284000851b011619449c68209088e0504186828f05d601c429b85e328523cfc72586bd06b514de03b808b02b203740468e55272e3b6417493f101923a42223c6450c9a0ed42df8001011639ac7388e5b1cde0acc06c86bd0b4201e4147896f017d082630c83b5271a000404689790142146c04580530ca21914066844700ee05640a0830d01da0a3c175834300e2028c37c88090f32082429084a527c1111e06683b5271a00047388e5b1cd2168400241418d521a9c0a042b3800252f2050c6190002146c04580bd014214c404682b329125034223889b0efe178c2a18f2d086a3cea223c0bd016e1864a4485370162022c0ac802701ba14c420e83b51a820b8422394e3029e3d1c7268ee7094a01c49f844478c46111a29bc0010a36022c7358e7129c64b72159c001014214c405e80b10c32022c159853702b2009c076823b093e150e97a94e31e6114de73584351ccd14c605e80b10002146c04584371ea210f47358f3b02b2178c013823b1dcd0ace32286190c9a0ed42df80a1017a022c15994e31e923b3c7a385a10d7a39341adc4a51ac90ace046861912f202f4058808b0566056401380ed067f08ec24f42eb8c8a19341da85bf1dd60cfc17542b3883a02f405880010a3639c472d8e6925ba01cca418df9047639646f581bb018653ca050c0bd016e02c430c808b056602840468537291250341ad8159004e03b41088531089216dc223453785660284046861912f214da050c0bd0162000428d808b15964d5c21e80a10bc63cb229bc0bd0162022c1ad8159004e03b411d849f0a634bd4296ce490246388a24fc0010a36515429085e307950d6e066841d017a02c4000851b00a6399c73892f525ba39a4a418df9046e01cc72c8deb047a028c01a941501050ace05e80b701621864000851b01160acc0ac802701da08eca068145042216641ad843d0a5a127a1adc61906b60aca0a2c0bd0162022c0ac8027047603b4000851b06b610f40a2852d8332395472585258bc638ea0a2d40d0002146c24f833f028a1684290ce550947048c715449f819a107400283cb9c96048c712435b876a02c404581590052112420c84468687394c0918e28867f3bb42d08eba85d73bb475d8e3b0d7a0ba45e242b387be033420e80bd0002146c02986931ce20a34159948927be397496e85e10bb610f40468e6f01461af437a86f90df6206440487fb0f4e1e643e78df52a3a14b4298831b0a86128c24f92d685670004738828d07be033420e851b1cb6168415992dd087a0692159c00100a6520c6fc8e591bd6086ca0941a5800239c472d85a1076a191432685bf051a0334224841d00a602342238e6f0d7a25c405186f910121e64a6f414180ee4e640ac801b01da050405f414f81920334745414181aa061a075d39d0dc50286000808b1cce3b8c9fe8158811b06640ce8e5280cf01cc1ef80532679001602980730db2541a000c0010192032c73d80050002032439840058002032c0648e7b00ce000406580c3019a00143118efd1e323d24a62831f176e307c7a385e31e7610f44154005814210e430d80010196022c03380cd011a001477840a18002033406180cb00ce3bf478c94c5000b0c7c52c80630003019c045814f0002107405080eb000a4e3c0498141056610bca2082eb27a608740d240eb8002053c03386a901d600140a0833f063e307c611860106de3a441ac8bd0867f0004002943f25ea17fa002c61700020014045833f1e624bd479d842928410cfe0008005084e10b479d94091e8d0ceea8194fe81d7000404580eb29a64e3c217842b17b62362159c001000a3d2421585ff25ea3cea0a0d3f71e0903ae00080e901d651942148f211dd503ae21693e328123baa074c41d297e4da4a51408d9dfa3b6c14c94ca8003053c0338141000203ac9c780930dca023407481a580a619343228a59156e2ad42fe82290bc6517c559408d829e000407580930dca4e3c0a0800500ce01bc09e808b00a61934322808d034a0bac75d821d156e2ad42fe8ab30b7e0ed4a3293c3283a028a0d2c00502820004046814f01d6024c372938f00de014c21b82b30146065c0d242b38116000405e835505c20d441ab80050282023421a8437029e03ac04986e50df22024a9882b1067e3b2a158c053043a0aca046cee7052e0232075c00102820014045829f06aa03ac13d82b10c2e0b840378ecf2a4639343018e0101c6064c9f542b1828203ac13d808b000208b614f835505c20d441ab814b80a65442075c001053e05040028617011b022c1aa82e106a20d5c0298ee700f20cec9c2823b1d9e08f40dd821d04fa4eaa000c141000a053c033806f0116014c6f6800129124dc405186f710361c3c3a187a3011a03ac158814b1e324e3c78a92f51e2e0f2c2f194af001600340a4822f02b608f41208df701ae023a0a5cde726e237b4037831f183e23340a6814b2a56002406f815b045a08f4120823f286a0d6c5db85e32a2e0d0a158c0eb011a00146f6806f00a605040a7800129124dc405186f710361e8c03382b11e324e3c755951f1e2d0ac6075808d1bda01bc0298141029e0004a44937101461bdc40d87a30e861c3c033808b063e23340a6814b0016002406f815b045a08f4120823f2a560ac41ad8bb712990d6e7158e031d72012c29242b180ce)) (q (ReplayFast.packedGroup 6 0x8260338095013a0014045822c829f0014045814f00ee056401393f904120d0a175c0670002146ca3185e31681082604586c9034b019c0d2812703363a3a0d2ce310322394a0a7c14500ce025404e80050002022c0298e5b1cbe08740a78079270a0a5c11d823d06a20d540dd93b4829f00040338095013a001404582b3045a3972064d4b70125019e0d2808b029e0014064820900cd0326002808b019203343a094b880cf06940a7814525ea001400080530c9a191472d8e671cbe087413e8067271e16fc21785a126a221fca30414f834a00140a7808b04130a6c1aa82f9000239820a7c0050ca219140a78209297202869dc80a12965082606480011cad053e002808b0ca219140a7827906a20d54104807702b20c240138367047622a49d84209800a022c13c83510002396c13e94771cbd053e0a781a581163c1a0a7c1450002397c7348e5b029e10ac20f8c351cd5053e10e80011cd201cc002808b00a6028ca3086f905663974404829f0e6a50941aa4145800a022c328864505260d441aa80a186ce0c22002c001000a390c731807701160822003c4452a450016050808b000a001ca44814f296e051497a807b0002022c35281a51cce056401493bc834b01ec04581a5187a05620d2c0010116014c72f8e2d27be39c4065842f01461be44048799034a167c1ba83891cca0f6c1e184a50a7a39ba0d2c6a525c9001e002808b000e05169cf808c800f001497a807b0002022c0038e6702b203b42964007814200149c8806700f6022c3288645000e0564186802908360514219843d1c9a3b3c7a48f4705d21af42528bae800f4e4403384070002014c7388e5f1cb6508c21780cb043a06942cf83891cca0f6c6fd86d7000e081a0d2c001086610f40d28e6a80cf4bd4000808b00a610fca5f859f00520e249ac8e651cbe399c72d93df006e0f6c065821d00d61b8c40c86f50146108430b8e6a800b00140339489056601dc045815901da0f2c002806729120acc03b808b02b203b4000851b29120baa033c06701160cfc0cc808d26ae392219fc0a1000a019c4bc841700ee022c0ac80ed079600144bc80a100ce105c213833f08564e3a19fd41900ee022c0ac80ed2972111ca4e8073067d111e71e81231c31105e000808b1ce20acc72f8e691cce396c039842b082e4d5c0464417843a032c03c800100a6028c37c88090e6a38b417484170409019e002806729120d0a213c0010a360b8c03b808b02b203b49b14343856601dc045815901da127a175c2e305d6178c25142eb8246385a171c5251ca9030677c8edb0bc63c12033c005014225e403380c1011a109c0a2853081830284002897900ce01dc045815901da009c171853d000a25e4050806700ee022c0ac80ed293a0014050897900ce0d0c03b808b02b203743288645061a52e41da938d01820baca0c833f847a0cfa1a1c645076a19342df80731e82392c79f9429094a24f219fc21d00a64dfa175cef9296a38f4382807327e1030603394b9076a4e3402980c105d6111c77c8071038250a4a7342e3817a0cfa033c3b50c8a19342df938d000239c41598e691cb6019c0c78e5680cf168403980011cbe08740658def1cde1af4566400580ce548c033842700ce022c29e800483f728a45138337147100160508067000a07ec03b808b02b2006c01482e31d9616c41e942e38142019c00281fb00ee022ca5c8159003603b4171829900524e44290852d07a60f2c0e0807126f210a41a142e38c2216c429641fba72200040458e691cb614f40008e6726d239740e0851b0bba17940398e5f043a032c0298693011a39bc9778703014607ec37c88090e6a4dfc9c182290ce60b8c611835b89e613ac96b400580ce548c033835b084e0284a5c80770116056407686510c8a0c34002829901820f2a213c08b0a7a0232060c37d084e01cc9c8807701160564076805301461bdc37c881b10121b2c39a80c1293a01dc045815901da037402981c1001e00cc70c8e09043a0ba49c140c180ee022c0ac80ed0a41001603b808b02b2006c0138611017e08ec2cc80c10c2e14f49c8808d000a3be47668e4b1e7e087425282e9148900160298073084e00147738ecf29d23bf21adc067000239a405080011cbe022c29e8001084e01cc13f80cb00a6023405186f510321e9c30b8e6b07be1132033c0a1011602c4221835b02b203b429680a1017a02c4045835b02b2009c05b8067087316cc108414fa9e24dc476d40678162022c050835b02b203b421c814f00ce0f2a0a7ce4d0246389a033c41d01424e44222808d0872053c033435b800211140468439029e110c20e8e5f1cd239ac733827f00cd0286000808b0142398c72180770413056407681231c3d028630c808b01420824a448291028250d4159420981420004045820906b601ec97a841b1cce00a40ac435b84121864050808b0ca219141ad8141061a14f414780010a36111c29b946511b23b3472586bd05d22dc411482b515c114de03b808b02b203b4000851b0bc6148670b81231c75111e03b808b02b203b4290435b8002022c73382b300ba35da104c0a1011614f432286190c9a0ed42df8979014200040458053011a0824203807b083600a41ba838926b239947388e6f28460f6c21786bd078a25c43cc88090df2028c061814f280237aa104c6450c32) (q (ReplayFast.packedGroup 6 0x13c6403863a8947200c31d44678f5e119a007c6d5001d127e369800e892f1b3c00744958d96003a249c6c7001d1246a51938c845710d4115448f80b63502225c699283d111e34a946a887301e4983442780964bda048c0750121083e02d820e883301ec20c421380b6084a108c05b0421085602d8214847701e411d423580f208d211bc079046d08e603c82388837197c24843cd80ba0f32044c0750111023e03a808e882f19742cb44138cbe125a1e9c65f09250f4632f848e879f197c24a43cb8cb61a420a9c07702a5054603b815082af01dc0ab438580ba0f3a1c1c05d07a1028620380a086eb0004a25421780b6085a1adc0011bc50d0e0008dda867f00046ea433b8002374218ec0011b6d0c6e0008db085cb00046d642e38002369a0cac76710021d4a0c0c32b04dd05fe0c086b502fd05560388195063e05540a3423380ba0f4a0aac155046506c634784e682ab1d1c38940a38fa21e0a050c0050ca21914050800501461e1c9f641458a3e2cba051d3ed05c20014149807306ce0d44a1581a302aa06c417080a3000a0a4c1b383510346029ca1582eb00e600046df8de31b8210a414181c1058208f411781450e85028e0aa800505260d9c1a881a3285601cc05181b1a90637e49c2823d000236cc6db8af71b76369c071803b02be031403f81490dd2056640c870c814700040514155800a0a4c1b38351034602ec053942b05d60a8403983330d2638e47168e310896394c5bd8429058208f40ac8e3b02aa0a0c63a822f1b06307c3a2874906420d7440487d10f121cd43d288210416104c402866b07060e1431d4159800a0a4c1b38351034638b45bd8e310d521a9c6fc81851bd2057c4f0415580e638ec17182830c361844726859901a24e1c105409784fa031c9c182411441001600293ec80cf01b40638245007601fa003c00f0eea1ce2002c0011b9a00046eb8005012e5224354836f00ce00046e28db11b6e0d6474c80011b82371435486930d4a4ffc0768da704e64d64120947b15f206845828ae30bba17940038de2812f1944322830d0d5200141b78310800b05040338005027a025c17294890002375c051cdc10c32178c6f2400585ca0a44a44805b00ce00046eb8db71b623704039818f00aa0a1430c8de50856178c00281551bc61af40ac8c8d0c121ff43e886fd0362028a0acc42b050a00046d880551b6e063c0398159014604840628dad27fe369a0aac07703420322002c001291237042f1842b050a36c402a8db7031e01cc00280a30dee206c3a187a302b2055411e822f001a103a0acc6fb0ff61e0437b881b0d960a140008db100aa36dc0c7807305c201dc1ab83450d7a378c0d0935702b22b446ea80dd01da36ec1be8dad037e00fc00742e58282019c3288645061a0b92175c05500ae38e2172c13d012e00046df8dd71b6e015c1448073031e18646f2842b0bc63704a0c94831bf208f46dd8da7018a00ec045406780ce4bc2104c1c9034b0a7402d843880cf00046e6806704121aa41b781a48563029c118c0ab0a790696a4480011b8237140d28db684130504116861900ce52249ef819529121b0c0008de51b8210ac2f1831f11aa234c0a2c81b0dee028c311800481b301e496a4067a5e2019c0a040c1817214f2033c22d056202e405686a900ce0dbc10486510c8a0c340608237056609740a28e771cf63a447188e7505d20864a8580d8828b08f43288645061a0cec27884f7272206540378693028a0d640679479081208c42ef85d905d638e417280d885d7015c9f442319db23ae402b8219270105163288645061a3afc78294b501b22d8c19b8b9a81b30cec27884f70d260364a3c40c18ca2191418686a906de4e4406082311cee39e47488e3105d20512118c33b09e213dc0ca806f0d260d64067947908120b8c02a80a30df61fec3c082eb0bc6177c2ec8ebb05d208c45af8b7f0cda52b2175c1951db23bb417494f681830304a4594b08563019c10493d105620baa06cc5df0bb22d7c06c8b7e856314f435282b085d71aa4033836f041200046f28db715ee378c1ac86bd18f10ace03c86a90d4a4e8c11b42b1886e1892104c067041201e414c82370476072c11e80e92722065403793d1000236fc6db9433289e015c1ac9380845b00046eb420980ce1aa4328864506de0c349d9831f000236fc6e28db71b620d641748b5e834b0c7c1ac8bce829f1bec0514067800236cc0008dcd0002375c30c897900ce520c6fc806f000236fc6f28db71b76369c02b842b00760314a0b40678ca21914186861900cd051618f8b6c80cf00046e0831f00cd05060008dcc81b30c7435c40c981b210dc05f409f894a338a045d4950105019e0008dbf1b6253646f240078d760c6c1ad4005800236dc0688dda8003022c002806700020a6c003809f2856069421e8140813f001c00080c90009001e002800101160a6c1aa82f906a21aa41b98007000a0004045829b2912050417581a5088a4e3a003c0012912019c9f3800705650006045814f00f600040ac8029083610f40d24001829e01ec0a28067012a027400280010116396c72f809f1cba0a5c1a8835504760d5c170802b0562106a04fc1450002397c72d821d029e4bd4733840700ce027c04a809d000a146c029864d0c8a08249c785bf28464efc5199403274e1b5ca0083df1cd5) (ReplayFast.packedGroup 6 0x23526ddc56d0b0118ae315862d1b75382628985629c071acc35881850f471e8c0c14e018a0a147427c4dff8f7a12aa07fc50f01fe36fa6fdc11d22c137e62e984e0900b199c4024df781fa52026fac80d0d0537c686290b102be410a6f7c763290137b616d8deb8d86205c3424de989ae0f426f3c5831bcb17fc3b34db1865601d403c82bb1b61378e16280fd05b5376e16282da9b9b0cb403a80771b99375e2cb8a4e9bab42fc0af903e9ba31d8ca284dcd8a2606126e4c4c71b8b118c23b4dc18cea4c926dfc461096a11da6ddc4771b6f0b6c6d9c6c30f751f2603a8021002601dc3e4817e9b6317dc1394dad8a3617fc2c04da78026008c0fb4d6f8d3614826b2cd6f1aca431c0b090749aff4c644184d6f9ade462236fc6df102d35ee16392e69aef147427d4d6fa166058c8304d6582ba057c8224d4182c241ea65dc29503a20842646c29118e9092e3b1852104960b7a63cc6950be217f49ad41d98be208a440e94390645075e0eb81d90cb131d60e48210987b1d0419793ac8927015c0de8492986b031c0678f5a983b15242a690329833032c06691f4982f19ac3604bdba4e60f949414bbfa1f20f9487a4bb788860e0a5cdc0e303260154a48940f27e21254a2b83bf04152dee1af87890f161d8c40792bc90bb21744054b6da5a21a0a3e2c7c509f52d0618883ca967f09f414090e8960b00c40404af787d20f948b5408b8482022a571c04b021d2b8614d820e95bf17dca164ad181e64d62565c04f00592ad62bc867b0cb12ace06a942c944f4c443c54a1194220dca510d2c50d7d2846064856692f3080c90d49718ad6160a4adc461095e11da4a9c56b2715253628886b6927b14441e8411381da0542086c113002a043246cc6f50fed235616e86370b0d234e2fa86b6919b196c1d9c32f0bee1ada1d4c3a900320eca45ac04907120eaa292c63b0a4922a628e85050aa1226e2f787fc8a03148c280487f866e0c9a42ac3a508251d362f2874c8ef320943bc9311290120b63e3882b901e1a0a414c63905b5209e259934c904b01bc03887fe90470e6c1e8482185860b6a27ec51d09f90ca631c8328903f198c342481b852e0d42408c81105b520662bb8575005920463168684857b0ad415e47fb8a0e1fea404c63f06bd201e232850082db040c0b6480589661b6a401c52d0c4e1a12400c2bb0c491ffe16383288ffb01cc03885ea8db72ef4342444b88961b6c3e345eb8ada17aa3fdc46309fd1fce14b943c8fe300540f843f3870e0fcc97547ef80924eb21e2c04b03ed03ae1e280eb00d51fb632e81f68117031c01e808a8fd7144c0c347e58fc6496c1f392548fc70f6c1f092568dc71b8c03547db809250b23ecc4370a75099613286b68fa3145435b439387260e4432c45438a86003a3e7c43507991f26087851503091f0601887988f7f065412747b98e121ebe01381088f5b0da435b44518bba11423d5c61f0d6d1e9e2e683188f470114a1647a18a0a13ca310c6210d6d1e7e05e845c8f2f035402387968f370cbc2fb827481930a4c0d180c88f2f098ca16473183461e5a0dfc1bf045e1cc40f543c386ee0f0a3ccc081284e1c8a3cbc29f25c51e5622083828f230e1c3c7c44125d51e1e959843125611cd601880c30e691e1616383228f0710d497547818b6208ca3bfc43508b909ae30e86b684d309ac13486b68efb0e1c975477580560eb23b5c65b0d6d1d6e00e81f08eab011c9d6427189461d82136c2710d6609b23a9d2e90b0d1d3e01381f88e930f5422e44f18ca213c23a3c0470e8b035c9d647438b2607ca3a0c0d72859024602280908e6b01fc56f822e871b09ec39a438b871a0e2c32c473985de1db43b0473784f608fc39ac1bf277608ba398c6d30e891cbe063803b048a1cba185c4f3262251420d8c3d503610c0e181864b06151cbe03693c6812f01b404b408b80da022a381c0570e05102e02b840a8dc31a54370472d85161cda0a5c27d02951b5e02c86d682ab0a140aa47278a2e383a38fc27f29c11c7602c945c8e331a54964471380964bca387c06d2a49149e34d85268e1b000457b4709809607c2382c69526c11c0634a93308dfb02a49e2406b80a601aa2f5c6970bd517a634b85e88bcf1a5c2f345018d32140227ec69909f913e634c84f8828f01bc0a3420580ae0812041c06d010508be038822e829301bc0a4414d80de05321e2c059078901fe036807e881f01cc20743c380b20f0a1e4c05907910f1e02c83c68417015c105420780ae081a08fc055023d1036039840c810301b404046bf8d2a1afa191c69b064513fe34c84fe89f71a6427d43298d360ca2193c69b064d0c9634d83248d831a5436046c58d2a1b1237dc8110fdd1be640887be8def204438446f590221f8a290c8210a411b66410874e8dab208438c44979012125a369c8090e591b3e40c93c88927206424946cb8f221e3a363c7910ef91b0e3c8876a8d771e443aa46b98f221c7a351c7db0fb11a463ed87c88ca31f6c3e0463b8fb61ee2305c7db0f4118263ed871c8c0720043f8460190021e7a2ffc8010fc9128e41684a28bcb20b43f945e1905a1faa2efc7850ffd17763c287ac8b2f1f443fe45438fa21cba233c7fb08cd14de3fd87ce8a631fec393449590361252296c8290d45149641386a28a43207c351451b904a1a8a279c8230d45)))) (q (q (ReplayFast.packedGroup 6 0x21bc04c8eed2061026629a900d1bb20f54770886f1c42408427483770086122441c809920020eee30f86b706d20c6204ccfa1031a016c7f581bd0432033c04c83ba907301b40378f6d1f5e06b40b88838877709f40288a4f27120454102409980b63fac13e8fa10166014400d80990776081c399849501c64d647d74f1982123c4e19683189c63391c29a83d51e260f847188687102a1a8c2a980b7014a117478c4f218ad6160278cc12722f538c678983e107b638c429a886f00b60074794896b1e323cac7908f2d8b260f12795d2a10c2e4a92794c05b003a17041e28f2191023c7e78f821b043e48c431192189e3f47ac907821d0c4647da78cc3e107aa02dc052805b0b4211749184f1390de3bb429a886f00ba016c954922d0c46496c10e888100ba3c4c8b94f1788ba4aa2781c76305bd38c629a83d5016e029402e8e3108ba441a718c53507aa0f6c1f08e2b22063c0c78b8e3121b93c5e02d90e5214621bc10d88811e271a1c40a86a3024e154a788ce4d21993c0e02d90e50b263c0c86e4f0d831a4612785d159024e46f2784d2791e0f0f6c938408982f60222782c5931c613ba6774918d02c241e2774c16302ba419229acee907ca0fa429a83d510de0174273929d00ba016c916801f00220eb42c992091e07086c4354efd8c7218b42544ef9824e472a469c65d11a53bde02e91290246432a778c6630d7d3ba64378ee91ddb133c25b89409dd3017429a8e4720553b9e19b93449d97017402d86490ca6195c2df830d1165103605b801f0b3d0df61be840c8a6b0f7405b80b31c8e14d47654ee3865a0c52770c0b7016614e41ad4edf901a3b763b182d8923724441de891a9db70794a284ddf9bbe1a1a769ced31ee63d540af8f709da73b4c7ad81611f513b4e0b1815d1eb13afe0f385f30b113a2600f80111c93163c1d64e4787aa21bc2734e2d851609f480986191ff521be7248e2d0d1e21bc7448e4707be0f5c803848b1cd9391e3478e469d130f5402e801f00223a2476990089d130f5400f801107be0f5c75f4e519d864022437ce2d0d1e21bc02d801b002239b407c8e890606043c19984db117a238c7288ed98eca5202075c7b30faa003628585508007003400180ea9daf0cac15d83729da70f7c1f285cd075e49b275fcebf200d3b3602e8ecd1d9f0f7c1f291009d9b0174495cf8107ae3dfa480c5ed0d6d21be4378e2d0d1e016c495830326e60ccc2568e490cb602dc05984db0a763b3448188ff121e19b422388350d464d2c425832d0a2a1adc2f689010a0a1b82766ce5707be4042495ce2d0d1e3924437892b1d120f7c1f2805d22b649b4091848b21ed3a26716886f09b61a3c05b80b3115623fc08e853522c124ae716868f00b63f8c716886f09b63a24455892b11fd3a26716868f00ba3a2449585c711660ef4804492b823a38b43478f9690df37e47164119925621ba08ac119022a4e6a761c3df07ca49b202fc05f27353a660fb8e958bf21ada73ac10108f938b673a8ecd1d2a3b0c008801d1d22086c7168e989ceb3a5473a90349d9b3a547248e751d97017481a83df25593b1e8b9812723ad3b0e2e988689d83016c0958133223d3afe2e683ae9d7712748994eb983ca23c275bc05d00b63fa4758d1e9043e485a756c05d00b60f741f48fe89d573aac48184b112693aae25784c311fd09c613882d89d4b086410d90029d3b379416c4843908606bc8eb4e99a2763f6c09391a49d2b174c7414e9180b63fb48a2812723593a3e02d8e8f1f2604c484b4e8f80b604ac0928f769d073a0c49a84d111fd3a0e25d84bf120524ae4958203115939ee8bd812723bd392673a8e491d0645f473d8e811d1b049c8f14e8b877a21f2741ce491cf63a0c7408133225d3a0e73d8e4902563a0602e90351f4a12748164e7b9c9239ec81a8fa502523f1a73dce491cf63a04741830f1d1321cc45782030b8e24ea741c93511ce3a0c0da912e9d0739244738935036a04ac8f14e8180b648cc7f7812b228d39ee73a90111c9239d402e928524fa45841f0849d1cf3174c47f4e77927622bc10188729ceb02dc059853a9cdf403c0948f969cdb39ac7368f7b02423e5a736cfb91cd739ac093812d213539ae8628123224539967d081211f09398e00d8011021d398609391c49cbf048c09390d09cb33e947e381211f1138a62858e28944328843e94e5780ba49f272ac6cb106d394e3b182da9ca3240c0da88e29c9b049c09690a29c931a3c72448a183c207944504e4b9b665202724c5d3016e029422e8e389c8f0174721d15b2012049c8df4e41843a086c8f84e3d90d222ac10189069c7345748068127238138d610e924c9c63004400e81f689e319c4278933a9c5b17340fb4e2b816e029422e4e2988c2389c98a930c9c4f04044ad4e25897a12e4434845710ed1c0e13e87028daf1b5c10341db8ca6195c0ed4e23821e042470fc51507a1386600c801f004a00ac95f83d29baf110c1e647a583a2096421c474b8712167a39dc40f0c0e165c3d245df872e1962153c0590b4201cc2f181c1054e081c2ef873a854f0a9c117874b0bbf177c30342a7854e375c3034e17874e012c20b4e158bca1d824f9c0fd020227ca707c01f0022213ea4783ac8e2f03f4080884e82d71c5c0b548d5873e235423c86350c72161c6f282da91ab1edc3dd85ff0d86) (q (ReplayFast.packedGroup 6 0x7417383db07be4a84918917b1e5a1294907821b10e5151e00d80110a26144408542ed8016145c1768c1d1c1e151c718855f05cd38c628b83d50abe3a0a2a3c05d0a2e40a48158f9d0a8e126c2af89349c1f017471883811c920fa48b892590936383a724c05d1d8d38c61f083df1cf538ae9a186829c1f08744394c1d983a37ae1ea8e2a983b002c460c5170ac1152602d8f7700ba3e0400f80110c2e0eb47c585c118390bb61768623081b0174206854922120fa4883454987c20f7c887440d80ba38c47c042ed8016145c00e840d1bd623042af8e0f05da0264173849907ba24d42a48fc285db016c17683e107be45ec78f8843894a21ca176c369016a029402e838105da086c160887310ca21dc19784b7108537ae28b83d5016e02942b0845c983b168449d48c180ba3cdc46083e112430f7c94148c1a4f6217e1f49278881b0f5402e840d075e3cc4311885f07be0f6c1f092a090bf3cbc1f28f22881b24843d542e79f8a40c47d1854b094a24d204cc51700ba3efc8158c1d1f3a126c49a400b87aa002c04c82e71bd623041ef83db07c2103442f8e258c46159a206c40d25461564950485f81320b9c2b382e71bd623041f083db10be473c093916a90bf002c1738deb11820f84712805b003a39248a891451e5a087489d8eb70112415c122885e9d6f006c008832f021139261738deb11820f847248127237139261738deb11820f8474882e71bd6230410e8e488b1317cc0f382df1bca1622724c3e107aa007c00883ad0c2e170443e85a1024e4792712c3d507b60f8475b8e491c493ade1d78f269c9300041354e2587c20f6c1ef800107aa007c0088f432542392435b48c1801602641738deb00ba230471283e9025645c2712c05d07aa4aa41f28f392539383e1308708918337ac173805d1d8e37ac1f3809900160b9c4608559003a3cfc2538f2d1c1e3adc2e688811c4a21ca253c05d094d3cfe311805d0256453a75bc2a1043a3ada460c3d500ba4ab41f388c1253d3cee42e8eee9e7310342b34f3780ba402480783dd20193ab60948fb89bd7026400582e71bd63ab2073c0a50022039a044c0a500220222798c05d1bba374c1ec8dce9e5302d400e823d046a3ca47ae823f1ec13caea178dda9e5309041228fcc9e33090c7f843af803e004432f865d075d3ab61ea805d206a40b41ec902511831584206c01f002212341d542e78132002c173840d0ab61574808835b1bc22f242cec61d0fad1036173800b1d5a103481983d70fc64092206c00b01320b9c75683d50aae23041eb859d081a1f8c803459d80b61f8c7f3440d8036004420693670b393c5ea6d93b28b3b37bc00d801106761adc3478f18881b10842ce8f9b1f7a063478b8ff50506184c206861f204e407c1538ffc9e2f02d400e85f704691676245859c9bdf006c0088dee9e2302d400d8011003a398c084848b065e08d47fa4ef983820a0c038801b0022043c084865f09161adc7cd81731dc63eb41708b9a9ddb02d4052801b00220b0449087d71bdf197c0874921816e016c00f859f0143028411648c185ce403434784ad124224443338681101a37bc4604ead85ce01746f5902c9cbf141c6e24deb816e02cc29e42e78132017417383e507b637ac723d171024e47526f5c05d0ab6293e8ba812723b10b9e00582e7013120e66f594808fc7122c731459d803e00441d542e7803600449b3805d05ce0f7c253cef922cd0b9e1739169024e4732173c55b22da049c8e840999c8e129c04c800b0b3a0f7c1f0883905cd167605b80b30b3a14ec81a42e787b60f7c02d92a12452188c17387e2913b0cbc44e44a79c8e0174253859d2055129e25383d5016e029402e859d253a0f9478b44a7813221bc4ae84a7001520e602d801d1e5a3c7c43b474b8c5a0b6a2cec09910de16744ae45a38ec6376a253c4a70b3b12f449a44a787aa02dc052845d003e00441d5848b0702017400e902b03873cb40e182ec8703017402d922d1d5a48aa176d20907d2481a005c00b038b01747c090a1024e432a073cc3d04d5002e005809907aa039c71581c485cf087443b41c587b60f7c88181c51e0a43720e2c05b21ca070e10d887681cf002c1f083df01a23c442ad90a5024e433a072c0b300364d62068ce5f214d002e7c483d5001621bc74184e71f0d002e02d8f771ede3dec05b80511ee606340948f870ab63e14766842107ae0344347800b077a128425380e50386039c039874b1f05070e02d8f77051609f47c586191ef1039e0c68a4f2712039a072cf871ef61a3c6d5805b1eee06f40e280e51eea1f7c40585930b0a1a044b240e7823a082a072c1c50386128a005cdab00b63ddc7b78051107a2504173883905120ba4a0793f12816002c07280e70792168c2ce8ee085cf1684145940f28160f24005838106fe4fc417682e71dc31a04251880a9c633e1c1ee8f8490731c644a2409987aa02dc052853f0a6a38c404c845d1f09026629f8e310a6a0f5402e80991c5640a23ebc01b00221adc1968108813321bc77680988def1d9c39f822082ab07040aa460b9e321ada04cc5351c6202641ea8ee10036004400e8e2b1bb23f648188ae3091204240fb87090b224b622a9c56d0bde160a04cce310a6a21bc04c8eed0aa61f5c37b813a81330f5405b80a51c62117404c43ef87de182c40a40998a6a) (ReplayFast.packedGroup 6 0x22471880970016026401983ba812b0ebc722403387b600cc2ad83d5079204b404a831b0166016c00d9127223e44bc421868f0c463c140cb904b2242447488a821d02a2056c39743c987b600cc2ad831b07aa016c028812d224e447c89788430c4610b4825912100da030c13e9491284e3c1488e80fd0eb50eee04c80890636025c6d783bb0aba3a2c7558f570112026404b855b1f4a383c2168f8f001600e406281630791125627a8f9e8793016c7c980510c463e5413e9491284e1d6c03f8f91047a0f221ddc3d50d663a2430542078dda1b4c0f540998112246c04b80e501323c147c840998112246c7d083d51c620c6c04b80e5075e0264347800b07763e54069842100b63e4c2568051007e06f410c8881107621cc13e83bd076e199c38182070d021ccc4058815092a1ef438580e102720644255491b812e022400580f907be06c6726912a81cb391c1ed83df22d10226005812312363a0c0058e31012e04840d88089016e007c2ad8fc7094a24cc0728fa909ea167c7e044758a0e118c23a4eeda58e1afa771c3ab075a121c2c786b69237025c1ea801f00220eb42e0891a983b307439542f585f60bd432c455d8aba1ada766c1f1082d3b1e32f865b09bd3aae037806d00e202d4059801b003a3a2c7ac8f61046a0cbc0a84e8b814a004461e4843875e210a742c16302ba41a2741c00b0246002c092800b02423f1273dc6490cae0c32718c00b1c5b03e47364893a7da1ada421ce89016e0294008845d187a026435b472f837a09f4397875b06ae1bb4a2b820505c20c523adc24500fd1d2605280112859025e00580970e9203e477b4749801604b404b41158a7e04522cec3371e7514d608a8856894f02cc00d817702a1102e10d91f2879300443ad41c5816a02943d682c0822b152c29a408182c60202073c07103821252040c0c50101026600f80110a220eaa04bc05d00163e740908fbe807b194c1e7400b87aa02dc052800b08ba102c0e2805d007a402480383d72019022602e8fbd1f860f5c7df403d813206c4005c40b038a0264005805d094e00f404b8fbf1f7a039c04486231f6d02267c784a51ee62e6c2168e31112609f41e486b7108602247948c3502290f2628b874881cf0f5c7e14097807a102c7dc403d894e102c0e28099001601740c8803d27da371c8049007085a0f5c1bb900d0aba025c1e480e71ec90f26028806d018a38b437f409780ba40247cb84a5085a1e741e485a10c2e404a01ec4a70816071404c800b016a0174028801d112638c42ce833f203a3e043478e7b1ed200f474286b31d6e210c7418eed1fae056c7718fff046a0b8410c80971fed3a1602e833f0a2e09ac2b14e7b80ba0cfc28b80e70ac5022675b80888b3b02640058517038a102c71887490b3938c600d80110aba1444289810b1c61391e7cd83d71f4116760e2840b0132224c0058b9b094e167435b4e319d9a3e125cdc517016e02cc00f801b0636167c9ac84a50e1a24ca449c01b0022197c0878da88e931ac430e85628c170c6c6d78f9b07ae3e842ae826a8b3b16747b78e830d1e3c4a2cec59d0d6a1abc35486b30022007434781f125da0c622cec4a50a2e1ad42b1842d014a004461e86b50ac61a3c2ce8623016a00747bc8fcf1ec63adc44982351e31167635a86a90d66033c13e8f29022a3dfc7b38fd51e2200ec77c41158166014400d837711260cbc74181511eea3d547b881bd008601b408a8b9a894f102c0e280990016017402d94431b7a3fa47f18f931eee3f9c25283d71fd6157425386b31d6e210c0448eed11263ca47f044a780b636f4a21826a8817017402d840b094e450c09391aa894f129c01b840b0132167471887490aba391c3058e7a9d07006c00881089cf70174093915a8c17157402e860b1c93049c850460b8d1e000400d80111bde182a723c001016a0174028801b0022007486591bf1d0a1a3c42186b723463adc10d810901123bb40ad8ee320f246dc11a82e1012e46ca3a4c0b71c6202943a44e31894e0f94205805d1c8d210e347801b0022007408783190e121224976459d8b3a129c1f281c500ba1874784459d8132002c1ea868f0c3a1ac428b856309cd15261228082894f071420584a6881b204c343440b87aa002c04c81c507b60f7c20685490d1e13942448def085a000402d806900ca210c8b491410c2e1674073916f224e414c14585a103220c5403682e10815210e0348843001515261ed81c51e15103684f8127219107161ea801f00220eb40e2840d0b8201a47458872881b0264206868f07aa139c008801f0756122c24381c50016145c7b784a50a92158a707c19103363e3a132c0b5014a1eb413282c0983b177422747e384524ae20e2c0990fc60712206c3d5003e004420683aa8a8f1b0c16f440d8132122c862909b024e3dea176cf7b21ee0f7c87c42e7803e004424383aa8387070c80483e724d9070e1f083d9200d026617683d5003e006c00880990a2614441d582e70222070a1c0c6670d090b9e00d8011022201741738f8107ce4402173c3e107b23dfa04ccdeb0131070e02e8f8722120f6c882409985da002c02e801d081a151c17380990702307495491d707ca152c0e1929c983b0f5402e8eab07ce0fa494d9171091a126c49342e78a8e0f541738eab07c20f7424c83d9124e123481042e780b6))) (q (ReplayFast.packedGroup 6 0xf3a3a8ce710ea1459e34a86991b0545760f08faca2b71e241b050e9835e43a40b740eb895e03aa8acc51f2695450612282dea2671be43e351279dde4456969880d0c6e3b72887c62d1d3944267008686a20306b40b450f9897233aa874c71b0d724c44296863305b543966f2897089f3119427c47f78a3a1fda86ec1e7164d28c60f381e5146143462e784e6a18f147481f50b383ce079451b509f8a4614746aa509b80d204ea84bc1e7145d41d602683ac905720ac7cd4ff781f2376a560cb4b03c22b02689c6630cca344a587cb0f097a2cc26f3c1e1157120062f78ff6887f379c16f4433a0ea33521cbc5f5286a1064219843f10020e5a83dc5f7100141e699f868296db17bc5b68dbaa0eb141466b50698bfe078a514c1e703ca28a2832c50719e5415e9748dbaa0a7040423b504b8d864aea822c50719f5410e33286daa07f17f433586be9dc30b1477050278a463542812ce312869407e283850b19e135d6283850b1ae94006080862a9fef17c457e447d9b6e11f26f5c5710bfa37aa7fac67b06113a2e2308e8b1bb53fbe25984c919593b7e76f92c09fc336dc3d54fd5895a1b6a7e0c2c51f7f3efc3b382d89f7f15b42ff85829f7b11242fd86249f5f079c7d6c2c505b1177e1ca85de9f3f079c34a85478a8e14b27c5c5ef1f150e5e0158019072d3e6e2b885fd0bcd342668485f316453e2e2f88b1e9eff03e43154397872e0e247664f6d882e173c1d54f69820618aa756c00b115539ae6f282dc81330264633462b8c563ab24e5ce6b13953d9e10c835c9ecb17bc67e4f5b8bde342a7acc6650d053d5e081862b1e7d3d4e35e835c9c6310cc7184f5183ca25c27a4c4330b3d18c63b486c30c7614b4318847a905320a423d40eb8a3e03ac4474f47a5d2160a76fc2c51dbd3d0614f86249e7f38043424f39a6821a1a3fbc51f1a8d1bd63fb86f51b75208e25688229e6f03b40844dc9866a3722798c00b121d3cb6005890a9e53002c47149098016242278fc1430ffd1f5e33387d69e33009c014823b017a167a421c0b90176210a789c0290032043a788c0f905b53c2e16282dc9e13040416d4f05a90a1a122f5c5ef0bd53be633783390d8137d634b85710cca54146fa4ef7a64e1e126bdc69b1af53bb619b8eef26361e12771d31f0ff5210e421823a9a8335044184cb1896613246584eb1a6521b02756c685101a256e3b187b312b53aae31c84769d1736cc23b4e899dbe1a1a04dc695013520ae331882b0fed1d2e29084f3101a4c443a586829d0b148c6a94e83835e05ba292c52508f539fe3478fb8977f2efc7bd4e71a6220b7a735c20305e539a628e851f1a353806781880c905b118c70086631059399e6c28da319a235ac1de85192559397628e8e7e9cb7147479d4e479b2a14746c0482788c2209a5edcbdb201d391600c81f69c6310fc31242b9857209da713d3010d0d383e3ff932728a1217642e86849bd70ef42d248278206199c4134de98d860b6a6e4c809258136fe0f784169a83203c777409b8a42026a293c3370a4d30f626184c5199930d6005884a984f11f45decdb305bd2e6e00588fc95bf130c26284af1965269661385fd1859256e4148476926b1a5433186da92532ef434347d789721b6a39dc8730fad10ae215873a854f09ec153414b8196052a2a4c03b0a91247e2858e2681cf015c073491b8a0e3722397c0d715bd1406232850089fb141427e471f819e1c7a38ec2870e39074e2888de88103074c39740398072020248cc0cb1869227619c8700911f142c4ad470f81ae30f2061c0c30e1d1bf606a86fc907701bc0398e6925ea399c0388e5d2912396ca5f8e710c9a191441d487782ae00a49cc80bb0b3e067c00248738166017419f80b7173614f41ad43c983420f2204bc5af012d215e0d081528007168400148438056167a41dc5a10b7e24721f9c44107e51ff61e780f905bd1d362fa89190bee17b40368071111e079c48f82510e9a1ff23d5c1011b7d1d6e26c83ca83c7078c2f989708e930a4410a4733804e00540fb472f85ee084a381c1c904251b5e40a93488da7195c184400380061b5a338c4450c83068c29c411180960442305c5070a1e27822bdce851a82463a29ac5110835129e33886670cda368a21cce6b1f2e39ac756440b873e29da1e4c0f526b108160de828904090eee0d08112876714249a343af8af600b2173c6631dd909962d88dd6838b074421c41b19d6208742054197832e07840f289a4832f25fc0f38992822b144c1d94099813231842598c7c813312bc25c8c62812f191c320864d0ca607541488210811312d425d84c11a6500ce01989290972249a019c4c5096624d2005c0330112025c005809907c20396096912c81333e8c04ac12f1f1d00ce04480970066026408a8f8f06360f5405b80a5003e00441ed809508ba3b8c0724115801604b40448daf013200cc18d809707aa37ac0728fa105ce04543d58f9500b63e4c1ea801f00220eb42c98f91043221da04cc0330112025c1ea80b7014a02641cd83db08ba391a04cc0330112025c00583d5016e029404c8f8f1f36065c22e8fa0832f0224718800b022a3c147c881971f2a06c47ab84a70e923e34197815d10ad06c608a800b02c6091444e8534832f1ad435786b3063609940e28f57065e058c42b409981f20f7c6f581b08067) (q (ReplayFast.packedGroup 6 0x235a531c1e11dc129465288a63066a29d29bec1e11c1d28f69be950914794e4691d91f9047e4922481c9031fa239048f3538da8a24c628e8c4d323a131e654981e118c130f62618c3d18f2332a69ac4cf17bd34be0f09450956f34bc69a4a9f953e11d455b538b8152029c1a85389968618929c3c1e1159e08a453051f583c2299a5abcda5045230fa559c04923ea2acc5ab5339866e41e22cec59d05cd48561699386a087016c05a9338986f30dc35b4b57a3ea2d2c2fa92150c492d2e024874095ff2c4c5a484c31659167657f859d15d72bac2fe8aec962b2c545ae4af195e22d2c57f937116b217f45aa4aff95fe2c025a5c2e716492bc65788b4b16ba2d5c8d1869b1a5e410a90ad1f5009250b45a1c0a901561842584cb09242d2ce65a58b430a322ce2481c903242947d62c991f4a70f0b540165383886e11729bec339067a294a9bdc00b10d14d4e14e8210986f4d4c00246c58d7e1b143358c37066e321a8fad1f5071210629bcd327268f0c649f651f5a3ea145419785f50cba0c644494e61a02239848b04b7d97b20cf45be51f580920cbc2fa865d075600ac9a3937704de47d411d9327052e00129bbc2b50422028435b51f589d22b7c18c91f49cd3427c6ca851f1a9934967348d24a68f144c9a352c78632235c90f91ff0436403a90bd217258e34ca9bac26f0c4a1e7c11d5373858e30a29b8c2e71e764da619b86eaa6cf11743124c2997ae17f45ea49a5934a30a2375c6eb17f54c6661d85fd186d240e10f82191fc5238e0058f2d11fe240c47188bd0a3e16724afc95f12ae14644a2492f925e12bc4a24ccfa632333a46bcad3153e2b3455b81010cca235a9b1c4650a464cea915c515257e00b4082841a9ccf4d9c9b1922a9b23399c6cc4d7d8d8a305c6be851d1b2131865ff8d19058e3a22623cc471892318c2618c7c988f318426484c5188d4d9e6688d43098636629b1c4c9098a330a9b0c4c917c14d6e19b83229a4b34742918d24a5a3131c96853578a3e14745505215a42a39047fd535585ae0e2a5b7c339066e2dba9a8c5130ed503be07780f10cb14d3608080eaa6934d640bf4ef7a8a20cdc77b47658eca51429a3c17d09be2b7c18c9328a67f19f432c533d8a3a33e299cc0b306a20c0a998c3370e314ca680791c3025a43ea993c5130d6d35066a08ef0961b2cbc25f8b0c98bf317c265932698bf348c25f8ca89887310c26593289887317c25f8c42a08b41146704ccf999e318a98cc4cd26314ca625a8c44a64f12d465a53258022007c02e83b1080931b662584bd18d94c7e0f3843ea633130462f4d1fa632132c25a8cb2999f12d46354b15a6aa2c52658cccf097a35a2138c66904e12c2658484c909662c2a584cb29097a2c22652ccb1194a12f468f531b988612f462f53199a4212fc653512783ce449a98ac00b11194c3622a853c9ac719ac6b1530b86320c0a906d1ef241a178c90945e78ada179a8d0cfd12272049c8d046f38a461bca983c50719b94c06231846118c91bce232930a889f1bcc22752f788aa159a27dc4fb10391f16336852308ca1f1435f52f399f2141c66f52ef873e3272974c51508354b962608d50a5c714742a8510f81be526a7dfc5ef1f7d37fe8878582875f15e41d74b318a462cc242ed4870955208e331885c881b10342c145879bfe202a138c1e70be609c422f81e70cd20b1416c87670d8617fc40b858710461a12770c0691fa1112e25c844a8db31b643c44d758be617bc5ac440d8bfe103237ac6f525b114de3348ee08a57053c29b852a84e30b141384d359aea34d2784c2c51e11425e0f290969a5f142c2828d2e9a9f353c28c891b1a45353e6a7891f1a5d4b8609e8182a5bb131c0808eab89e64b9c3da8eaa944328842a841458a3a05128b8c51d22e12bfe2fe8afea5b315b42f4475183ce1d441284fc183ca3f0282bc69720ad4b5e99791dd944e0b6a8bcc2df1f171d8c3834d099f163422886d10d22f204848ee4db7820236da96ac183030a011408752d189a212ec65052c9899612d465652c789a2329a225c667089545a605d845ca26744cc95b482ba2d220aa27dd31d09f54af6232851926194aee013802b08d93f860808fe0a573204c30185a69237040448d52b3a2ce24a2958d295126940062669000a54b1dc46bb501f836a0d82219d01f08654a8e3348bc6a53f33742f88b16a383005c01583aaa2cf1a5c8b3480390061b0c8e082d8a52b33dc2f88b1a9aef118c6bb52719a0217c458e52598a3a2be247dc00b11f51b5e31d86d6974319a43328ba0a42f131c90b522b9a6a133c6544fef858a19a41774c619fde318290dc2a506b93fbe2678c429b2b33046cc8d951aaa36441de85fd255d2b7e7f78adf09a602246904fefa4363fbc90b521b9a3a34cc25e8ca2a42f33042588d54a3eb457c8078127238547c6942928722be49ec90f924f247e4a040cd82a6a3bf198c334866517893b3601580190aea3b328eac4e707a1474626084d5195947368e492950a964a5a8e5c6990d2e3602401c81710054706319862d0db546de3338669174d46ce99482daa357198c6f651a39a2e17c4593518f8972133c65a518d9a2a17c45925189895a104a738c45f0c7239c28b8c51f18c945b60f082d8a2d7148c77851699dde026c40592c509d713ac81f4f118a3e12e41734e719e22) (ReplayFast.packedGroup 6 0xd5c1b78619012e0c5c17080e705f7399c58482fb242d039e27480e717962bc48b386e5234624a440e46e585ea4e1c59242f5a2ce0554777880d0ee2198c14286db253e4a543158b7b1aed0556938893481cf47bc8f5920d21be46440aa920481c717d42e0832d06ae01d40ad865d0d6e193443993ed27ae105c45a800506ce4f4418e943301ce060c978818b0636038c17a853f03721c8c39493a90eba05243868569047a021413782af0e6232ec3724569a70a3c5a17ace2105e9039e45a800525f64e4a020c02f065a0d5c2fa865d008e524c0738513264e164c18e93ed27661704020807102e24bc40c5831715c6009c0f8831b047a0aec02a93d106de09eca1993cd06924f2a073c593005e0cb42fa865d01ce05f435b84e905eb2b7c4bb40e78b8200bc196865d0ad2010435380e705763b5c1b7858d05ea0c5a12bc2c72645039e2fa82568083524c023832d06ae17d432e86b706764fb49d982e50082318c0f8823d05760e5c9e88005045a09ec9ea83792886060ca199393055e0374073875898c70cb40c18c618056009c9ac939301761b762cf80048ad31704017832d0bea095c0428ed7292617d42e0825705760dbc199865d0c9e1adc281845f06ae01d418b84e905c20d241a593d50ad2399c6828c3720f64e0c3bf86dc986f399c27486110ce2110c36ec3951b221a1c36e8d4e8ad313a415d85c106ae15a47969217017e2acc83d93830efe39a41ca4ab3888a152c1ca45699dde3cec40687b315be414c6924257808e095a0bdc3cf0c92195c95f81c9061100be2b4802f0a2a2acc2fa865d02f60f3c61b8653082d05ee0bd9378986f011c32e8569005e145455983cf0c9e09a43a08563056250b2614c51523a92f6695f91d48ad31974559802f0bea15a4273851507a2167632786b68ad300bc28a8ab302f6139c209454ba13e353428f8d7288c70b1c0ec40f78bfa241a017c0f7005e118c25685130ace1d0402283190871129e289856088c700bc07b8ab30b8217d42a5841708c634648d190452565118e8b38569185216748c684a7186e31dc6248bd9190e318c6358463058e13c261bd2f3273a1b82614c5130a2e13942b044a7894e358a2ced1670cc63bbc79d8d410b3a2034375833718524dcc0f09505260229a2615c35d047e3bb25e5cff921da04b48da4b7b863e443a5abc29f0c212bee22083cc95e3472487f812d20312ade92386bd248920765ab8b5c8d8b30fc19a8bca805f00bc2a5c04701ee17042fa82578e8250b4117c0d5271100be07b85c1156e00bc0dfcc47274606fc8fa8af0837f4e5c0f0925915f500be2e080f70a962adc0df84330afa17d455985c101ee152c20b8577005e2ada0dfc2a101aa1864160829315be02f41e680b90a72137c0df8d95267a08ba0dfceef26e2205c3658f5327564a62017c4190472207431280d70e8211749c1802f017a02ec1a8821115be1b140df84df04ad06fe35e831924ce48ec481939123f2178c14381be903b17ec56f86c5a2ce2dec8c6881d258a1b146be833718552dee9b893ab0e092ade07b89a59cce2adc471d167234624a468c471d866e0d7a2edd3b12435152e07b8ab30bea3b32236d0192392049c8b24395a06a491492f814b24650bee65285f101350a9e8899037024645fa12bd1e3252e0d6492f422f97fa0cdc94b415581be055207bcab30b8217d432e823d065e0e5407b8513264e193420b841904ba098c61b822d000a4ecc31293d1271e0d34049827b0f9e178c1709443067e070438e941b045d03de56f82a70b1a0e5415384190aee19543298087065e170403a85f50cba095c1379377012e05f40bc84df258e238c07b802c84af0214197825704760a649ba42a795be17d4559841703da0e542e0865d0a960e14131825d03ba106421982fb08da176c8cc832f054e4b3217dc43309be25dc20c865905f646642ed42fb8cfa31849d184df12ee0cbc9b88e8927561c64153826b05f50a9e0428179054d152e2fa8ab3082e07741ca85c1070a0b0c9204395865e17d432e937915be17d42ba8ab3082e097413181dd00520cbc2e09223072a37148cc863908661a1c40687b318c24e8c9b883831a4a02ec23b935901f2060a1cac65d0bea2acc2e08575082e077412e826307290bee28b82c716f626942a591cd05f64a0a1cad223005200ac197924124a60e5461b91990a66137c31c84330d0e318440693a30f664dc46928477275603e438c843103064d6405c8319042247c2929c029073250d405d935925a9490621985daa44702142818179204a4e7c01585db054e46661638bfc9b2314cc6c842a789be31849d1937127561c642fd84310c4a117405e80bb04220d4494692532446466494992412392062c15353ab866e2fc428f8bf48bb7137c8b38c6127463a2416c87610d864b1429693ab0bf64c646ca83371dee111c2ed8d6698531a1c173880d0ec65144614539f976e1dfc3124dc58866459c63093a3273e4ebc09e818301f23a2498c94511dee4b9c3b485db0c7634fc6e28d808ecb0cdc3b253b19ba21e229d7ce890a4e4c629d5cbfd28a20cdc3b092c51af94e8e62d93a19dde20343b19451179d4e7e74482d90ec24b146be939d866e2ff29cbca6d0a3a29aa559c5c115652df633d92150cb12dbe5b78b7c9dc30cdc5b04c2b9856147c60a48d783c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f6237dc41900090eae09e832f041600bc28a83a30bea19742c9827504ee1adc65d8419014103de07b8f30841717040718319027a0cbc2fa865d0416224a129c187030a03b4571420b81c60c6409e832f047a00bc2fa815b0a260eac0f686fb04a6323445a82a109d2186439a8c471cce485c1058663267122d620c943500522b8c45a43ab865e17d41d548b581764d2239ad23f2502487c846900f250e0a0c0e085e30e691b163628c8e8f7f02ec372d43500090eae372822f8aee08ba07bc00b075603dc48446fb84e608ec05480bd05324d9a15ac5f504ea09dc20b82b50aee08ea372c27504ee0ad411d413d8b8204f20aac3371d62514209ec0e3027a463437d87be827b038c09e88b518da055425686e519622c542b3856108aa0c6455b82290a7a02e41aa81a3046e48d491d835923612ade26a8bec916b038c0aa813d095a1b9445a8ab6849f08a41274ab795e6299c0f093a0916b230479d93691a811fc698d84b309923112372c13d0fe234648c78d930dca2076332942e8fe3038c37d91d1027b170409e8ab68f7f323c5ae8ad3187e207415281e10f7e34ba09ec0e3027a1bea2f4c2291a5e38542f4413d81c600bc09e881f102e1b2c40687630fe22b0440f88170d96204c39f8663161222d209ec81f101a1ddc573813d15e51bee57886fa85474f4415182e296ab0b1c37e4b09854a07847058225025a3cfa09ecd61058e04f437e4aff877a35aa1f5c3bd00d20faa578cc5b17fa0cdc54885db83c2176a560c33718565142185c69b06151b963728c2c956f31e45934ab38d321a6c6114a37874611a41e748e391c62fd24d2c5f117f5238e2828bf291af0774a2848b594be297452c85f1105520de2f88c5890631af48fc47f1903e20345e7876323ea51423acc2270f091c9619b85da8df72bbc5818a3716aa2d6419b866b0ae217f4360882f106220dc3b186fb0d9651447b385a687130cdc90d422f8bea08ba09ec13d01f205fa03dc07b07111c2638492392112090c8fb47098e1208fc12290828e1341f412091ee8dfb0cdc1924569a7a200142b493d68aab142c2aa46e5958251422bac04b030d0a3e14782368a733c740c24279817a09e217ac28f0469055628a851315be144c07185150a0617040aa41bf814e45a20aac9a5037e055419b8bfd26e21af417a43ab9e623ca4796800b0e320ce4455435581724e5213cc0ab0581038e01785f5065a038c2898185030e0d5470994f881c70cb41ab802f0bea197407185150d6e0eac11e82bb02e24e9c13981ed000a522411d94bf1e32101c97a88431c62501c13c938f26b24f440a083750a7210bc41d9453011a4fa21d5c5f50a2a0d52151d385054609049d943558cba0cb435b864d08c6105c1968185030e318438442f585ea0eaa071c0e3065a00bc2fa8575057607b41aa82728aeb2b7c2ba46e1815202f49b3457581c6124457184e901c9124601387f081c70cb401785f50cba05c407186b709d225dc17193d71612091412193d127660adc11b446390e606140c3807718c203b4709804d000a0e261c4802c875749c404d42f585ce147494a809a8417082c5f284c91809082e2628d3483b310642ba8389082d038e28185f5005e0cb40b885c103b20db419991670416399c23182f515fe038c61e8d2c8417238c0aac15522ce0eac1058b2483b32b7c0ec4463a4e2026c68142f5898a4a7c04d41d9805e07642fa832d02e2140c47141d98bea00bc19681710b820d5c0ec82e109d20bd430c836f06662d5c9c282f90eb10bd60ec85f5005e0cb40b885030b82056c0aa84e90d2a0bd48c68b2515220784279921326224e3217ac2e107560ccc1b7853305e90eae79d851d25610bd61ab82b706ce188c11b91cd05ea2ada17dcb57053e50da117c01700563db20ecc5f5005e0cb40b885030b82055428181d9045e24d409e929f1efe05fa0aac1551a0508be0ec8eef126a203494f92a52529076634a8b2503b2082e0718c2108c636020eccbfd067a2e62072c0e5219e3e1c09390a482e30aec13b40e581ce03947d140e78242048c7e24041862e3b5a017c02f0082039c1cb802f0cba17d419685150d6e00143268417009205c476b86fd285905c6017865d0bea0cb428a86b7045a01cc002864d082e0e8c9eb85c106ae0d9c9e894330ad208f4137839519763184a21942b05d60e1413e849127d1039e017865d0bea0cb402085150d6e08bc07381710dfa0bea0b8c02f0cba17d419685150d6e0c7429f9493276601c4327835702b60d9c9ea93d128864f64a198057038207640b8831728560b841a493cd03721c9439094570d9e082c20e94c085f7011c76b942c845f00bc32e85f5065a010428a86b709ce2af20ecc593079d039e32e85f5065a145435b83970009038e8c68b250a3a2ff4370862d0cd607646d04041805e0cb42fa815b00821704071851302fa05e40738049075600ac1ca85f5169608bc3ed40e78a0617d42e084170aea15dc1ca80e709be0bec9944395857609bc1aac36f054f0a5c11d40e78832140c11c80e715be0d9c11c841906ae22d431280d708ba4e0c05e80bb04220d5417084df17960e5437282a711ae2ce2153c2a7221a178c7238e5d02a922d61b3833306ae4d4c5ab829f01760d5426f82e10eb230dc68247598bf61c1455946e5a3ee3f6c0a591ea81cf) (ReplayFast.packedGroup 6 0x51440f285c512d11096019805100be244406889170cfe02dc059853b062e2494256838110164b1440687630cce017402d86950a3e111c17383330bf60c3416184250b4224bc8ba812305b50e86028805f12220e84068442580ba016c91791470b36128425143a180be0b84a3742018f260e82068c4ad122e0e0440592c5016e02cc29d820101a22492100c4ad122e02dc059853b124a0e0440592c50016017402d851f088e49f491083330b0e0c0c45985c91155034602d851f0402111a02fc051122e017c4a0886f01a2126c00d801109b6043a1e3c5cb1ced017e02f80d180a202dc059853b122e0f1c6028e59084a0342225c127214d1096091812d225d0f1e3478e6c80bf014448b801b0022043c02f8c0509b6126a02fc0f9016e02cc29d8033122e017402d886f12f619b402f83c1116e236ca408761258a111c35f83330bf60c3432a85bf12d640fc4b943c185c20c5a1a0c66d1afe111a02fc05f1bf622da02fc97b00b60c0c1848333058646cc223405180be014405b80b30a7620fc4af405f925a245c02f84bb0781017e02f8051016e02cc29d8341078325040058e788683245c02e851f1d0245f4091910a80bf01444a2891709760392028c0f900be2514005890f00a20d042e9897a86832514333883911bd0806100922080bf02dc059853b00be0d047408051077f3a348be434190de03e44a088c7125a0b1c8d5405f8782245a019c033107e21ba019c033125a017a0ffce550e39014625d8916806700cc02881ff016e02cc29d886f0682245c0da8319238907fe01980510682245c05a80b3077e250433c835317b2251419c800b03fe0f1c345926a878f006c00884db12150efe1df8051180a245a1dfc03300a20d0433c89170a3e22e40da811d22461a348964341922e23d443788f70a3e239a028c83f00a106ce19a83248353034c1b04051806602cc33f80b70a76014418a8e6080a30144019867f00b6208c199930a80a3251401980b3122e198405b805d00b6014433d896f11ee14ec42081b5001644bc8d791d91f8e3c1408b83bf0246087406584932211014601980b30cfe245c05b831511ee14ec0da91c48067198448b8033107e3084028894512ae141423292c3101a202c40a87630f7a1a8c25585510242520446f4051984202dc059853b107e245c019867f06ae1984028844b107a24cc457850509ce1a1441182e7101a205414687630d464d2c2a8854f10a606a40d98425065a053c37f94d70f3a0f1c170890106810f1e1ea867d0b320f1c18b8e56889719fc1ab86612586208c173880b051a1ef449d867b11621bcc22548b192ca22c249dc82305ce0a3433f83570cc219f4170844b129e17f44a8444ba5862054351934b10161ef440687630a0a119422585510956045c0909481293522be02e805b24664ab42c3893b0cf622bc5e58822984324b40194bcb80b648cc174917c92cb0c5c6fd495fa2fa40d40919110925f017481685a1207124b626989169203198431e88730d36520408089270db614544804325858e0c92417c4d31125161e2d082e68933161c1c0420185d24582019c917093208044bd8c05016e02cc29d892d0a162504019805d00b624bc919917d255a257c41787b30f55257e330932b0d7e0ba42d088b70cf625aa497c49909c6080648b801b002221bc100890b8d1a043c736483f922e257c1e0c51f0781126e00581fe840319e45ec867700b6006c0088201124e39dc08784c70202439a100c05b0a3e0804497896f269e221224cc91700ba016c005805f10de19e433b8bd903fe136c24d851f040225bc44282030932451224dc94507831474499420180ba016c28f84a5093625bc4428203245907fe47f851f121d017e05b80b300b625041e0805f227e14ec5e5405f87822204005890b0022007402f8f971842086c45b9139040607dc2e2896a80bf250441f8917016e02cc02e8051023a045c08d88b70cf625ac29d8c0503fe0804808805f24f90f06440800b1216250441f8917016e02cc02e80510022007461185c90b9e25ac4b281f703ca0f040ff82010a76301408b811b2416017c7ee43c1816e02cc02e805b23d2129429d91ec80c71454984405f877e0f04031805e98470c5c610c917016e02cc02e805b0cf625ac29d8c05228e3e948ba85a1043a460430c9152980b25ec28f894097cb21cc059801b0d6e0cb40a84bd9915e147c45c4bcb80ba016c90e84a524412e6632a864706112dee34d82c7094525763b1869b058e128c29085031ce11b8e7f185a12011124e01a84930dc5126624c9142840b17e401ec03d082d00ce019892d095e2572003c1bd000e08122f3c5ef0bcd2d662f792d88a9317bc6dd40c7818e152258acb1504931a74124824b22b52c5629084f30f124c448a0836096131eac1638db695e3013497d810a9583135c2b04ab78766242698994809013202434148b5858e224e07e8dec8fd70a4c7a04735a3ba1c721d5c1af0a1a154215cc085057105fe024804d02fd0df603b807503090ad627a837c841735a46cb85191b0504f609681211f2903de19687ea805f170401740e388d64d62017c13d065e038c2fa865d063200bc9f69326805f00bc071813d065e082c1d58319056a07b40f785150f9203dc8218bd881ef038c07b813d005e0cbc1d582b503da082c3e481ef0a2a)) (q (ReplayFast.packedGroup 6 0xfbe094900285ef0bdc099812722950ed60348491068b3f6c0948f9085ef1c7c7e642e58266049c8af42b5809a1ee2155c21504220bf40ea4289a2a23e541f0914e846b03bc08440df865a061201cc1d7046900c6018812f01ca00c4090828901be156c1f980c50a7e3e847ce8421089e00e206fc4d7006203140b2807d01ee14fc1ab8121051201b4288865f0ac62ed47d2831b1f3a39b40c88059085a06e4391872127521b3c06f8f8d076a3e6413f87ff0279037e7d280df082a1252144c12d00610a1625e86670d024d048b64031818a05941ab85110a7e0a142b1856709ae13641f98289055600c415a818d068a428a155c511018a059414285670ac60fcc1ab853f1f0a3e042108f6f031a30740dc42898ac6159c1f984ad0a2e01f407b80c506ae14fc4e989d905123e147c084211ede06340dc84510e550a26333812713aa119424c428580fa03dc0b2828505120aac29a80c502ca01f407b8285051200c41ab853f056b1e640dc42ab824e156c09990a485130bdc28885611f12135c5da89d31f0212947b742858892031403e80f702ca0d5c1cd85110a7e197c14482ab095a13642ad82b50a6a06e414287211ede3e243e6842d094a14bc502866307de1a12142c2b50062016417280c500da0d5c0dc87230e42509c03f823d024e429c21683b50d9e0a1484e42b587aa2ed43d2428987aa2ed4062816506ae14fc41f818b03721c8ca138289160a3e02144c357018a059429f883f031606e4391841105120ad417bc55b05ed0ad67c48415085a0ad47c1428986ae03140b2853f051220fa17bcf8705d304a47b7428983161f040dc428584fe0a2414282f70ffe438c0e290ea82cb124c0b282e902be058c2258127212114d60c8818d214d124e0b282e902be058c7b8844b82b60ed60cf9398855714441da424b848209ec15541658a220594125815b02be0ba424585610776112c1b184930a6a3eaa38fc59303f114d60af853507c24652225c51102b6197c0b2815f0e0209aa1e0c3650c410ed62b0885708350ba60b282e905ef188c1b842e982b6057c38081650a22197c3ff8511076a158432f81650496122c1ea8bb50782056c0af870102c60d5c1ea8bb5091611fc26c865f10b20bdc174884085ef0c5c2ea82f705fa16bc32c42e98f4a04f4225827f00b2063c062806d0d9e0ba43ab8f6f00d21c7a174c18f024e3e247bb84a505d252349f8485980ee0f545da800b0a22197c51b83a70b26162c30b8317242a196417e8841031e1e9402c844b027a03140368b3f27d2091484a81271ee921067be81272139112e216844b1f111e967248f808783056c0af870102c6031403e806d217a3dc46b290b7032210b4029806907821b3c3ab87ff0e3e42ba1e0c27f05120a1485790ab215a1e943d643b584960f540b2816302be056c288855b076a106c5da8857216e3dc41f090ba876b056c1dd815f049605942ad83d5076a0f043c8919a876b0ed44204853875a00a408448419082049c0948fb090833e3488d83e122311ffe1b486208e0321dc978424b8496122c026815b1e6e1c021f8c3f117691c060af82ed87820bb229ac15b0e010f0609981291f190bb67d881272235092e1258535095a135c26c81631922327402f8bdc8497058c0af815b0a2211fc2b088571ee204cc85d41658a22159c26b84d902ca327432f85110ace135c26c848b02ca092c2b183f302c6057c0ad82ed03420f042fc8840878314442b3856307e6122c32f84d709b2059412581630782163c68590b303e63dd2125c16305ca159c2b183f302be056c35b92ed04961094176434587be4282125c16302be2fac5898e6d29020da43b094390ffe090409e416582c614442b3848b05ca13642b183f30cbe092c0b286b7068a056c212c1a127310f0672683df1c910d160b1815f018a01f40368357216e42e4858805908420da41b190af1aca09fc0c7814f29ae0f041a24165849614442b3848b02c6059421285ed0736214c314862d0cce0b6c3b385ff0b1e16046af48538bda14447ea85669083054421dc015087510966d581271c0d0bb685b90b907be3dc2125c5110ace12b40b286950cc6092c2f686da8497092c0b185110ace122c256856307e6145c32f82e505ce17ec31287ad05d9092e0b185110ace122c17284d7095a059432f89350bda4bb440f880d0d2a35841258ae4827b109409e8f78907f42440938f70907b01c4037905c887700a41d6438f805600a49aa42959cd63afa0e8c1d1052a083a119c43b071e08ca419c1b5035a272204bc097191a105a3c9c05500ae0bca0c0c5f703010a7614e82148ebf0404729470182c6057c87d83bb232d1bce37986291bfd1bce88a86828d7f107c22641f9809e07e2346c511158119be33285fd0d7d171695f83d08b570d2c1b8459b8c0620ca2c3c6c328a112ae19594f8894319bc6bf8700827f014c09f449b83aa084a156c0d3055a11342ee875e89270fc43c840df81be062c0a44425825a049c84c43a5840616aa1d0c12722750346a408db3111d017e333883880a3174c7944033884a0e84019805100be244406884ad122e0e0440a86a310164b1440687630cce19fc02e805b09c6139c18b84930a3e111c17383330bf60c3476586550b7e234443e934b1072514442c80f903ca14544b183a5079d124e44288df12de) (q (ReplayFast.packedGroup 6 0xbbe99682ee93eb1cf4110451b83ca0b6628d852d0bfe1b0c16c45838be6079c3f0876305b30b642c1413980aa014c09c4545866e24d440f8823102e1514365871c9343525c40f450b8a164b72309c337088d036e0f981f70bee529a03bc445053e27d40d18a211462184c4d08077261e185c06d461393ea28c419681871bde28c414f81a313ea28843098be494630a7c0d183509443037c1a849f58a2619c24d0c1a3053e1cc41a88dcd1341102e2058a8a93ab01f411f9135048a45224e8c39325d5102e2058a82910b03f4442499f866a0cf4625477f87f21dfa4cdc185008a060a317c4f30c5e16023a2c0450e8925ee07e81351f16376a4b9c393070910fe0f2843e92df1474510496b8a9636624a8c1e512a20b7a4b4c96912d63edc10d91a692d7087c10c8fb492d3467c7d9821d233925962fb8e0292c70794163943092bf17bc67b49578c5e4b4a4a7c6670cca35244a785c11a8d253e333894f08a217bc6a549519bca16124a7c6671541251601480190211250608080fd13e102260448941099a134c68e49418112355404484c71a4110e621c93289277192432b830692670cb41b6492f85760daa496d035206e1af480c46c591a20f94815418f831e1b12492c2c51125245e2fc8416813b08a404e43058caa191c1824911821a39b2132c0cf04c9243e196836e813f13d404f490b8e8200647a445bd8b622eda2dcc1d504210996140940e81eb0e1c13240f381e603d42dc85bd0cb124061fc878291cf0f5c1e143f787ee06e246fd03d1eaa049c81d48db8a220f3a1c5c38b159509961fa826491a3234481183df254123461eb83db2061231e2f98b26917313342698d3080ff01fc6f84207840e30e419a8bc4916f2f0c6418335186522ce4598b77067a2f4a459c339066e2da23d4c20706720cdc5b546c5a3863ee4095912284872dbc3624241825604c40999092847f0904121823f20a109068268241226d1cde6e183591b9516ee07e8101133d113606787368823110c2dd440f889a1ea4208840e8e57196c15d83190e5638fc458c1271cf91cae15d86f28e3f197432d872b0e3e12cc6c581e5157d1cae32e865b0cbe12bc25c872a915f197432f83a8910b04044fa487d90fa06d40d6898490fb29b40d5899090df21bc4f784cb13a521be25f84b513a1217619c8ee08f8b28a4537457b82861f1206ec57b01b9216626b948e90af144426b88548f3701d403c879a909f46ec09391568e6b0b1c39a48479baa42a20b0d06f2306058485f484582c241c2420cb5b28a120fe3b18fac818f3ba406347ff8ffe20fc7ae823f1ec520fe12082431f9d20260f28fd28fff3d847e682451fe11bde37b82dc8fa307947008eee85af00ac01482d68f9b17dc3b547c18bde3f023dcc54916da1fa43168de88f4b1a8422847998bf20e9c6df477584ea03549d640fb859603ec16d475d8a1a1482390c65d0e411d5e76e86370b09033606680cb1df51cae69c81e515391ca6334942f1f591c8e5188de716891c8613181f285b318dc16c471f8cba197c69881e515311bce32d83191b8d12562f984948de30f9c1f48f248ddf17bc82b46df83461582367c6691011171650b81031a65165608089f889430ce425045358cf60c32298c1e5293114be04282768933197c19787d0892b079c379420f8cb216fc0ea820e89273f641f0920685ff005c3ba420f85360bfc107445183ca1bca12bc33d0cd2095c36f8eee889f0ec426b83ac87e7014c1f9444b85920b6a217c6a90d4a09bc2b443f380aa01647ce43ef8326062c7c743c18d621acc0c243bb83920f121dac6630be6449a1d0c51d1de10d16333851926090c8e336885d265505462898150863f1ac435a827285eb14542e242e5808e1d0215ac66316d90abe02683d085134bf42309316813b0cf4166832280ff0a2403f809c853314541e7428982c60272125c16302ba416a103cc8917aa0cf45bc4003885e000a0fcc299047506e621a83828313143c290416582ca05840ae907682cb418c0b1918a818f031c82340c5818a410206ed0492176057c86740c7a196057c85b40c5a156057c860409da0e6057482f407f82c2461a033c1e503c22b6a01dc03b048a081c063403186ae144429f865f018a0594018848b157a063c03f832d0d6e037417b818906ce051c03382450dde1bc4298875d0372027415741898062122c288807f157a197c1968567031e1ffc1b740dd809a17dc06e4113843a451206ec59503f200ac427407f8062122c55e851102ca0d5c29f865f01ba08f497685f900fe1c4c17b407f818a00ec03f86ef0a6206e40c4818b02260bb206ec0310916037412582f6831f0b9473740dd81ba1444018848b0ac2159c0b2853f0cbe0d5c01d818f04862af402687ff0212009c17a82e51fe5063e0628845108e01fc06486ef0a6206e40c7818d1f3204cc8b240dd81ba1444018848b0ace05940a3824b05ee09141ff899a84970ad401840dd8062122c28885670ac2059429f865f07aa03745da824a828f051c099812722a1051e1f78f9481bb2af402680c506ae1ffc1e081090776009c06e82ed031606e439193a9028e0b9417a8ff3063e4012125c2890ac214fc12542f7868a04cc1d0424b809a03141ab83bb02120bb4013818b03721c8c39494270eba019c1da823904960bda144c289024e) (ReplayFast.packedGroup 6 0x4bb43f6896880bb01442e7832b014a004428993ad01b5007e2e7801b0232115c28884d70aae144c05981510022007c00e81f50036042c05b859f00ba1c5c450909521b2436c854809f21c1046642581190022006c084801d03e2014443985cf0c3e228442c87171c221eb486b41198022006c4258109003a07c42e788a10232216438b484b80a2029400d801110b2043ca1680f68fdb016c09e87ed1c6e08746d747ed824e04846d446f380a20cac4398011003a1fb474c43c5899a3da2160c0fd1c55046602d90d31eea087486a40b589ba4cca02fc119124e22b402d811d228a016c08e8ec11f25014602f8bc900a20b0444083c51fb6241c05a9002878b0f14440821d016a25e21e2c2c11d21044e098812b04364252028c01d00a200440fb811300bd0b06028805f003a0f141608ca11b150f1605a888100b6051e4b48147026604a417b82191f250b061e281138ba20c6205ac03300a2188c2e7885926490146019800b00a221cc05980a50036004405a81130e56188c08a884b0ace06ac2888151275a042c6c580dc8227044c37980b510e604544844113816a220402f8873003600741608113024635fc4bc90f129f60f1445383189aff02d4440887300b6006c483821d23d63b4487385f71d6e4c9ca7d411380b6044c8a842c191020b0410e8ec0858304ac0999120816b220402880b5014a0b0498a82a5028e3edc890812b237125e6440805b12f204ac8fb821b243125e602d91370fff086c89e423f8ffe1c24095823e90d3172c434488192f235fc4404d8b84823e3c0928f729aff174c9bd490980a2006c0088908986b0b147f04979a876017a484cc35021203f448480e4920f016c10f82191fd923de197826e870312e41c048f58ad62542453c32f0bf24d4226bc5cf2649017e02f88a7031e135c019405f91ea3cb473680f90016063c25688ff00be22f247ad04300a202d405985d306a623d42e388f706723cc247bc00b00b6241c4bc886891eb174c75648f38cee0f2a478c4d9114f398c7364865a2aa497424e926080a33ca402885c911e50146028805d00b6229c478886523fa479c2d0920290cb3ca42e78eb910c923c6008801d1afe3ca2453c8f500a2016c47b83330606229c2fd86651e52173c43288f104063d642b592b891ef17ec47a871911ed23d679485d311e9309e10f8fec80a3014418c48598a222162318c6650cd22932292c63105b618cc31c852491b31a8461348478a2a104a0b1c65f01de12140e6416191b2179a0aec84702c2058c0ae90588127024c0024d859b0a497414392369b0b09ec14092429b0701b403990669aff173c0fb4d7d8a22104a6bbd2bf079d20164ee89eb13be182c40244c5896613145514d75808e07da6b9c4c11bbd35a622d862485fb0bf432c418b9ad2062c0c9911e9ad33c3488b43ef87de3ea40c68f8c9acb04ac8f24d638a1e040c2a34d4f8ad607942c24d49a04e363269ac51d0a3232d2222c4450c4934ce038827b281d33068e884bb198134b6038806d21012d6e5ad82249967474465984d11aa910f60d0843d26b200a42cf4d219aea2d442f88d9c9a3f07948728eda9a3b0cbc4f54cb793a216fa278c4b708ca146427842ef85de0d7a658c4d1213532ae42e8bec8c7f0cdc31f48238a3a208a652c21d0815328e7be812b21393286120812f05d11fae3f58350991f0a7c1a8434f8d6a10d41a7463f86be18fc7774c8d842232ec148826c990f00840844909835609047b9429b92760a6c36948118a12050c07e890902d11e2e1af87890f161d8c407881098f3392c72f459581fa1652631c0fd18c531de5fa850d136d305e9628c1698db0b1c0f28fbe98c706ac39a4c4b97de13145fa4c478bde345a61ed0f3237604848ab48b782ba1c7216ecdb305b9208e19b8822916722cc45b44a988ca148c2544c398a96361259fc66b167d093e2f8824e85730cb415c416d8a1e05b2473c42111cd0a8e9d382a283030aec0c041718bee05c241ec06d107930de06b87ee985b3c5497a800482f714440bd43958bee0e52615c50f1ead118e35484628ea317cc3a8473b9bde1cea073c12501cd05c6195817098472c1468f46f58bde1bd2610c38707220f3a18fccab197e147c65b41cb83e607dc0e5831e839b012c0e6436586ca1ada369c6490da523460ce86bd2a351b1636288d107c20f741ec90208d8b1b1461083e707c640a2610d29b07d24072362c6c5253930767289278980b144426c855e97cb041c08283ae97b30a6c10a4bd589a6389c9a54bd38bee12625dbc335176d1b3608e8bd287031b341c040db8bee0aec06d817097a70cf41668340801b06d4263800c9797119499d43a58cea0ef41d24bb7859a3702508c66d066e218472a932a9267144c1968a11126513ee284814309f52ed62898566823703e497041178236045c9cd4b798cba3a525bbc68f1dad2dbe2fb92ec904f143c413494d8cbe2532362c6c5255124be195892e909f213c8024b69a38e458c0939012968b17bc2f98b00967f15c42fe85a6964f138c22b84e4960b1354572c4c1099a328256dd2d12592328c25f8d1c9597122c97c49d580e24f0211fc9d5047e413a1c9c49102210b5e16b839292f704744bd4ac1809a122c97d810e94db0b1c16e4a3785be37942a94a31860e0c2414d85b8944346a489f81271fc5)))) (q (q (ReplayFast.packedGroup 6 0x3fdc42a4537801e135433f84ef0a6e23c2277c4d3098219a4341880d0ec61f8434b84ad1aa2376c07c8cb486f7003c33f8ccf001e134c260867f06f6319c29b802e86f70b1400784d5098219a433f88f106f613ba29bc65f022a1a341a69409000913be00784d30982319a1bdcc6902431a0c40686970ada2db4a82839b0241003e0078b9706f6003c34e437b8cfe077c277800f0cd21a04406876310161db4547837b09ae0ce46cf44ef801e19fc27781df190113be0078a730cd21a0440684ed8ec6135e0f28fac894703f425182de881b1a1c40b86cb10261cfc1528e0b03c208940969108801f003c20689b101fa377c5b144a3843e04ea206c287001e29045ca856d0bde0794206437b8cd23eb483c82191fdd074e8ae8a688243117c0e9400f86f6003c25186690d02202c3b6880d0b82135c3b18ddb058a19a46f184ed023a04846e489b889db0bc41798335040626fa26bc7631bc6260c5db898c894719a4340880b101a1d8c25185c10eda27241628de3023a272a251cde313090a763a4829d0c49127e9f6811488cf041c08284d686f7003c143c67f03bf173c01741b3843a4922007c1b3001e19a434082c510161db466082f1066a2fda070c50d1251003e0d986690d0220343f085530a921fd42f7880b0eda1ddc3b186970db607947d780e1001e2edc52b41b38cd21a04405876d036631a408e82c511660bc20d9c681101a1f842a981e514cd03862f792c110161a5c33482c509461b6a007c043113615b434b8669058a376c0ef85370f260dec070800f093e52ac23384ed09de179c2f581b3050e4daa594c39f08f11f8e59487e3180134c62f8875c9393378c4e44a019bc628023d4c7a913c11a762b789e887230e441e844a98cda12a225cc6270d390d1625c834488c71a9c231496f80de360a08bc055022d001e02b800692af14144b7439586560e5234ec69d12ad15be334892480070a2c001439d873a15bc2c04cb58bde152465a839b0a06104a691c5f71299331e1cf8b8d023a334a660cb95023a339a251c56d16da11bc251401f803e12f42648d22996f27a42848cf6996b24a45e384d3236d2a6626992e4908b130466944fb88ca148c27d469f8c161a7c3fbc50919a91ea628289e28d3f1a7c40242738fee2a62125c32b0bee09cc0c042078f52081a062c0c5049621148c24cb38d361a5c52f4caba0ca3362654c8ff19b1329e2fa865d261132864d8850d172532564f6850f19c12d16544850d1311234621888d090032d144008c80813b02744c14c0f8982303a647cb8d0a1e26c25f2ca830a1e26225f0c5f1151d2f36139826e9793143c081847c960f2c1c2f88c9a977b1d843b692fe9737078476f4b7d81724cd2576c69b0d2e2bb22bac0470ae928c62899308933f191c32a864d0ca6197451844c5898a267a5b9c50919e91d560cf8c8e84e71d541394b598a32364a148c29105552c3e65d8c7504dd24264848d30927724ec2dc4a999a9235b21fec41b07fa0f3a3d1c7a301bd036e19580da854702841514a279d0a35c24cfca9509722a624bdc4c109aa2f824bcc26f1aea09ca05bc0b7192d0abe157841a9267198c282851d2609249e26084d31aad10d621a89d09213027c6124907834602fa482c5231dcd23fe2878507141523f6a288a2710c123ee34a86971b3d11de1a580be85bb118408182dd08ed0e0628f8380910322044e748f1915a327245ec3330955007e00f8ca8915b327c5ee8c970a6229da42ec31f0a3a148c656409f899a027a1a0c11d06811bce6e686f3094d08e611c8b730472267c5e6423999560cd442e8b8a83af075c11c40638cbe018a455c0fd1ae505ae0b584fe84e315b413848a7835a12ec4bd48a1873603e48c4488d8fbe17945ac48818a12324a439c9cf0a1a3252435c2f710d64694095911c90d70bdc7d94869a29a44e410f8f969097145420d841308d20eb402481869033130464843458a0a0d123f6cb0f09722c2a39dc6530cae32da06ac0d5011d058e6f28d4e8017002c0b14731801635da0e6c00b03991c5e0058be48de7002c49943af80160eba1c5c00b0715161e0058b7c89af002c40c42f580160bd203dc00b00f505ee005817a896b002c91543c78016485215ec00b057907d600587308193002c06440bf801602fa016c00b0059054600592be822717cc0894119977a1eaa089c1e71ac5042e2c387e8816f17bc64d405f835603f476c405186560dca019c3a71c2e0f3a00fc4b31969007665392ef198d006e6608cb280231a6c5ee400b806621cc02880110036007c0058109065a4d4402f8511021618742b3400b816e002c028801f061e00740fa8e8f0231007608c801f016e3a3c00e85d30016014400f830f1c790076747800b00a2007c187801d0b86172c43488ab120a044c08e81e51f21017e08580b70016014400f830f0036004408781511d1e07d425a805f0b9623f20fac01f078e23fa0a8c0110036043c08cc0e5021702dc347801e816f063c01988f1003d007600f801d002207dc2e888fa81671444272401f803e21aa02ec32d06e5007e00f8f2d0016007c028887300ba23fc961880d0ec600cc45e851128a234bc0f2888d120a02961958b78813f040441c405d97361334272801b0022043c072405b843236f200fc03300a221cc02d801f057617dc02e86f30e76) (q (ReplayFast.packedGroup 6 0x3c019823d0afa376c7d6803f13122a3454380fb01c241ec22483451509038643686831026180c2fd8a8f0ae237d42d385a506fe06f40f5403380662a2204ec033013a17041d280e10b460acc31386650cd2328469a42b38d0620343b1915d22da32843198bc681c30e9415985d7133a2bb407045d780662c72159c3a5013a00cc343934105650e962e0809d00660e942eb84d50fd9175e2eb84cf899e2c1a2ebcb9319fe20748ae43a5960e0274343880d0ec61dd440986030b822c8456b866504062c641d283bd0b52175c5914775a2ba34bc5b145a3963a133c008887325462b52159c1e122ba3284401409d806617043188b45013a32cc5e3409d97c228aa019c5cf0a22003c04e832b0bf22de4327864d03b200cc48b80050eea4dbc0e882970fde0284159409d8b82027433f8511062e188c2b185670f2a12b48ef8681101a1d8c73680f91582376c41c873d16c102762e0809d0a2219fc18b93ed11a6057401e8a010426477c07c865312060f442568681107220342d18a3a813b19fc18b93ed0cba0e9c2c5809d12fd26068ff900f043e493a4bfc67d046a10e204ec58b0cfe0c5c9f685f50cba12b465791df0d0220343b187771a72240c30582c305b603f44bf8999130202744ca4d398cfa126a69ad2a31776133c5c349fb9cea27ea11ccb7304720ef41034d318d6a09da667c01110e624a2633c5cf23a1182e23f933e88eb182c633929f08ea2c6a661d1a312510fae62b8c4f07d63102660c4c908e932d62f98a2a97ab14745ea49a5934a2b9a43ec4bb22b11c2630f8708800721f40014caf8ca6105c23f94a08db306c47f482191ffd093636c824c911b22342a94cad8e92243a166c5f7059931a66348a88981f27ac2848cf889a7134c6074c7d89a613045514c698a0a2a1a262c4c5157e2aac2578a9c98cf4a7c2f8847519ed2e062608d528f87061c5c0818281ff1f0c07f4aff95fe334200ecb95003931167268e648d1b1d142b3462f8d1a2fca09ec13d21863edc09191208c171b6c305862e9873048c46f4bdfa3ca40dc093917e918f231c686415982b205325c0c04917bd27365c089cd036a285a48ccf5b1a29000e7e291b923ca46b48eb91cf12320f6c00149cd97022732095c12b026604a47cc412b9f7604ac8924c27a2de45dc1ed8fa6869f0d3c1c14c1d897e49ea5efcbdf030d2d567dc8b5523792f7ea1680a726b12ede69f8d3b0bfa350a5cbd319187d1dd63ba826e972b2e5469c839f1a152e561cf8cde970306b40d58c7c96e733bc5c78339189d2d561ed91be961714346784af7a7b635e257ac4cd108925ae9f686588a97152c4b58c390a3235aa55ac4c109a63392500c5f5082d27be0348a86931b0e7c66b485f931a217a0c6c18d06352726310856682cb122c57840c5818a3b4a0afc0c71da60f6c0b288df1392057c85a49d39d9e440c1ed9106939710b42119028925724ac7c249c9a1920f6c8654921a2f62bdc7d145738ae6267a480c515075116fe48085be8feb513ca21415d8bea15dc20b40c582ba086c06247e38fc624822bdc57b1979006e00d91d10fe9261628892ec8d3f14cc4c241c383861a7a4dccfe907b23f9a4c6c98d1fd60f9c913498d87d20f8c7f34921a4f624848074985863e4a124c1c48f15c20dba4bdc97b1d4a3f6c10e91f692f7486461391ea916f3f6c90783df2411217e7f6922907ca48c242bc8571fd92176926924b07b63fea3f2c7e5043a215e91483db24590c7e42e831f1a6a330a0b0c1610aa51fde1a1833b07ae0cfa39ecc1d0e7a3c1c80647f589a212fc6aa47e38fc640341ee90088fc70f8442f469f8d3e49ca3cdc069026d1cf676183d7200d1b3e05e94368d3f403c1ed927a844b1cf4112469d9cfe3f1231ac8810a6e1a7429786351bd614244f6452f8a5e338a34ecb7313cd1a365f8851917e918d667d8c931bd633d2317c7f713b917ae2608ce68bcf26742848b1a8a872fcc28489b68a6f199c4a7852f8a12277a277c50913c50ebe55a83af0b0d0dee5aa88b7290108161bd8204897b1a0c406880f0fc218ba23dc63508f50dee0f7873084eb01e403a8274862b17c449442f1a506188c92742cd8f360af429780be85831a8434f403d8d6a1acc01e427197be12f460041eb8a8607aa090c6971a61003e007812104e213045d64271801e19a433f8683101a1d8c25683151bb6074e07c8438825f173c5c04121801e04842608b8e824304bc090800f03a6133426086690d0620343bb87e283a7003c2668121025e19a457a8683101a1d8c0e94121801e09c4166897b0b9e0482138c121001e134c26a84c118ce19a4622885701f23caa090c2c10a22003c26a84c1025e1a5c0908b0b04e232ba090c00f058213046738669058a0482160c4ef001d04be097800f05e213042668669058227ba178c2f1001e1354260812f0cd212b4341880d0ec60dec2e78de313a50dee28886690d0620343b18a0116da0e6c7fb841285e3003c269812f0cd21a0c40687631bc6278a160c2c5058104be007837b0a6e04ba166c6690d06202c3b682cd066a0bc409486ce825f133426086690d06205c365880b0eda20343b182c51f5a376c092812f05e60d8410c8a948a6f003c26a866906f61a0c40687630a2a14dc2f385eb04721b3c0978dda8bd73fdc42b45e789a613542608cad095a) (ReplayFast.packedGroup 6 0x40c4d545bb8be63e7a2d1ca69073e29922bfc1e50afd0c1e1849365060d15fe0f38a348a8719e432d893b060514ee4a28c208a6f03f44d544f193a624aa20cc5df083113be3598372898717cc0f38f468513130c33583bd0a3e0a22267c14317d5133657f8da2899333b41de8d10897b02e405d8610892b4bac3c184411c11073619281cc852f0a5c79943258056391208dd48102360c92182c67f092a0aec1828040892b15f423ac1f3004d119e18b892e880717bc3ae40418afa01021c6c51f13f90e061cf8cc08083003c043867f008207ca160c04b0e9e0422043c033010e279467388ab17ed021e04382c108a20e0434d840306ff0dfc1c64403978e199c542438d96161ea21c0cc7717f62fd434b87d717e10b062f78d170be617bc0438027071a3bbc4068763102e1b2c3bb866305820dec163882f18a50b063508bcf17ea06bc1c08bf0810f0b04288802708ce459c20185430a6e021a233c5ef18b227a45fd895f03562042201c92907d622841e242c18cfe0b0433f840313d21a5c2f788048807100c22883c502062a0a201c5ef19ba209c67543fd82060b7c2bf8828871b3bbc40b86cb101a1d8c4e389b710c21c74776853128a2033c1c64087996e1a0c5b6856d010d0fae25e86290c4e36b21e2c74b0c4e18cc71543a588360abc42983d08233040408c437f8a0a13ba1b2c32f109505ae284816a85e31a6427842dd851a2342124c6a10491092e15d824a859b143c16e42b982b6250214bc3db1e4d03867098186813f114424a8a2a804f009c54980331a1a311c2284087901a202c1cd895c804f038417880330cfe17dc15d818102e20a5c15c8087013e14545e9864f0c8a1934a449025000a0ccc1538719004e17ec312877f259617541fe840307fe388a04fc3a505e20384019809f06ca2a2a04fc2f101c217dc14b82bb1dde202c962803311720dfc16686631836027c69343a19bba3bfc10f8eb286ff198c48440e186fe3bbc406877705e200cc0c08227078a0e8429880e10fa10f16777880d0eee0f144de88bd0f090f16777880d0ec637dc6128bd518350e8652b89891e3e2a1a1bfc2f1065617dc1d083a5129a0dfc3808a57150e050c4c443a58cc60e942668101013e3cfc0f28a56874b2fbc2988a8287430bc42fb832b00660e844a6837f0e02296c558814313250e8665489f31ac226f41e28c06872b1fcc1e04365857606041b28bd286ff0cac2fb82bb030225341b2d4890fea4f421a2d0f917010c1618b805c859b0e847de8932852f060415d832b060a243c199829706963cec166851708aa3822182c67f00810bc601982f1060a231c24a845114710c1617883b5145614c457342f1806634340198b1f1dde20343b18033151634bc5fb42e38c3e018a15bc01713050ace4c68cfc850b27cc0f385ba84e332d4545423799e617cc58d422f84e212cc9b040338b82173c1a2803280ff048c89440338066173c0de40338066344c340880d0ec62ffc6fb89ec806701fc019867f045e0c6429d422f9a260e6c34088170d96202c3de92c51026180c300880d0eee1d8c2e7807f046e08bc14282b30bfa37ac8b58c9285672fe44828cf4850b2fc41bd89de845f08bc64d423787d6299a117cd0f19ee4d8c67541eb906e2bca0ecc0bd0ee5075e1de816583621b647eb415d8ca6119c14c407f8b9e06f403f40d5899e49c203fc34500fd0316289832d0f4501fe2e0815d057605742fa865d018a035428193ed06ca01fa06ac165256501fe0ae803300fe0314150867f050a139c06a4165a346198c0f540d5a6be08ba062c5f50cba0d9c1b4839722ce001435b8503018a198c66140c583d61b6a03fc0c50a2205742fa80d50cba01fc1b2864d05c60c74018841680ff00cc0ae80c50a2207647128d1301aa0a140b281d700fe4e6431181a10ac5075e68981eb103e179c40688130ec6180c23a407f80fe168c4e28a071332075c4ed41eb9e7207aa0ecc36706d20762117d27b201e175c1ef82f0818b057415d803302ba031411b85f5045e0adc20b821117310a161b686b3082e025c1824237818a00cc500864702ba0d9c326865d0ca60a4432a830c83d713241bf40c5a5f64704578815d056e08441cd80d502ae459c0f58c9505661b5c062415d8b8205720ebc2c70509036633d81c5046e03640eb80bd0e75057633f81df074a17e41958277072a005c0ae93ad186e4e222f3c5e706fe24d229dc99f1401111629d87d90889175e5838cce8b47459c2f3837f178d0e9668986811026180c4068763074a132423acd1322ce2f1c2a1863508e913264d285f108eb34bc54743a59a26459c2f3852106ff267445a89a483b317d44a681d900090d1633f802e856722143158d3c818b2a7c06289fa83d7198c40f880d0f6611d20dec4d5103104be2e78c2281c303f44db403f8202300a019c287006603845c685cf007e00cc582403f80660384117812f037a1704007803f131506f62e0803301c22e84492403f8576084c33f803e825f00cc0708a8317362c5a070c1bd09661324070812e837b00cc0708c8f0c56040c4d840e18cd20b14341880d0ec638ac08185c1006608bc109800f0cfe26248ae899d057600fa04ec5cf15bd00ce2e7809d001e19fc01981810576074401fc317120500ce52085c10c621a0c405876d058a1e4c4068763013a))) (q (ReplayFast.packedGroup 6 0x123c05c8c75062e39ec1e8839387260252247c5f5261a1892189c6d100090c0e2fa85cf0bf618942e080c10ab202942e6859d181e2ff48c6848f0615096e5cb8241a31a34648b385fd1b02359c27d8a1e818317ec2fa85cd0b82030400783130c4a11542e7820d0a7a003c688855b0a2e02e410a81b90b361b740e140c18bf617d42e686250ab2156c22a85c10b9e145c32e802f018214f405c81a30aea096c120930a845f1fc400f8337045d0b0ea1882c7045e3cfa120cc7504220904136425b8372522412d8033058503062fd85f50c4a115406085fb0bea35a42e685cf0c4a00bc2ac84550cba0bec198857485870b0c688820d0606166e5678ad30b362aaa3e2cc3b0b362faa3e1c73d160e220404d8c9e872f0e5c15147c197d633345898a7f0ae2127a3dcc2a10a2e1db43b98ced0b3634623b9c7731acd1db6648876d19a11ebe41892008f534944901821f20251e8e4df9499143902ce2b280b30ac51e7e28885628f33265c3ae8164836706cc802479391ae00ca3c3cd1115560ef453f478580ce28940f38a4a8e5f437456481e116a5155621b86d0836f06144cd872e835306dc0d485548eff080c5104775806633b23b9cda51916284461d476d989228445f5475d940a0ef44ec475b8eb60ef40d58c488eb706ac63544cf91a6133c19f874f877a33b23a5d013043a4942371c6e320251cee1fa935e8e4b144c0434719a1ae43bc10f8f7a8e2f25943b54701858a2ef46ed46dd8baa188c36e40f1821a042407883d08dcb1c1c09d46dd8b26240a36cc4011d0d1a4e0f087248217079c08589708c331a3c92d461581fa262a151c00505464f549f645e9831a0c722dfc84326b115d637286b688f718ec23d40db8a260cb40b8857501b516be28b84290f0d167665385d489ef040446c88d481cb03944bd448f95220784592442f897e4cea190c0bb022a117217dc437120d095e1ea935f03722482125c5f711ed07d600b87ae80ef07d403a807682c315d40f840a1a1662b1c0f08b5080f7009c54840298056058412b8029000a02841a6936f054e10bc192935d0b9a00bc1254029803200a401592f500f6547c3fb42578d4a2b842478219a04a00120b0c2570d2600a401584cf11e2171c10994430b3a0bec5c28a3f17122e2c5c385ef0bfa19ac9c7861929ea07e49e8935927660864978832112a6058427b8b8285f700ac109944305f6331453d87c119910bee2ce820314fa2a042fe833d271e0bec0a0459d96c229541018be6899f173465e802f13b2133c38042578cfe22b40178701115a095c5f6859d03ba00ca12bc67f115a00bc2d78143135e261c4ed82570b82275a2d7c8ad170632fc53c82570b8232e22ceceef2932203441f8b608a4f14b48258bc6896b0b1419c92d687fb06d49a641ff83fe184a0c4c7b30ec6062428783fc893f17c42f4449381fa06b455b4195854a0652127c80d03ba37420cac1e1049e0654697446d916e124c1f483dd1fad11467e791f307c247da1f5cf5d1ec608647af437b8d961b0c363837a875f51445f6437d989232f466889d917d6050c2934345862219e418c430381ca33b2161c97b152108366658cd10bfa33320e6ca290f8a078457e402d8cda19ec01640bf8a2a4ba4423846b0f8500b62be81cd005a009c02783250b920eb2016c09f0cfe0c64016865f093d00b6016809f017e07341cd8687101a1f842a488150d4611b41f5895f18b2340468b81b525c5073604f832f0bee00b428a865f0b3a0f3a05fc32f0bee197c25692e9108e193c1cd9327124e0ad41a2409f8afa342404f402d805a1aa4196867f063203e4336865f031e12b42408687101a1d8c41086590b5e3fd2016c02d090a197c336867f0afa02fc18c93ed020e122c1cd80f90a2a172413583ad070e1f8c05b84510f7229f205fc105020e197c05f860f0c1a0732016c66d0a2a15f433f802d07a2193c106802717a607ca106c51507a211a408383190da608341be84b4805b00b428a837c805b041c336802d0cfe15f424080bf06324fb4082865f075e0b0c25680f926861a1a05fc107004e369c0f9832503ee1c5c83d820d0b7d00b632f866d020e0414240857d0cfe183c30681cd0632120401680bf271616cc18140bf804a1834307865f27da02fc2e48c28817f02fc993861512ca0684704402d8a2a0df40828107078e00b41068ff4839b009c6d381f3039a0c9406d86dd010a11da336c305001d11b63d28c6885d31b6c4274273a016404427a8faa81cf039c1398d5e82c7058c76d4241986e15da073c27315ed039623680e501ce086436c849d1f25039e7eb849d1f2103960d8821f043a3aea04ac0e504820ba4073809485d309041748f7288db19b424e91370ffe3e52095c12b08d9051e0a3897a8db728f452846d7835621ba359d1cf23ae0f6c7e246978f2a06e42b2400392f6000a092cca3026204947cc45a38b4629ba054c0a90f3d19b636c91f28cd343347e181232255199629d83848c8b014c02c90088383015c0e04283866624ba0e0c1c10506275231ac4db2665025e2fc8cbb0422025c0548bcc871b14741c645778bf215dc0f684168c63194c3cc815086ab251470c427986aa09e429e462b8cf21d6a166c1e10599166e336903f0b3637aa0aec58b02b918a60d589fe8bcf084495d85b88bbf4b3c07145d7965a) (q (ReplayFast.packedGroup 6 0x7c3168e88803f0094340880d0ec600cc0ee8021003e30ac01ed45117dd00c62e681de803f17340ef801f0b82173c4e781d713cd009600f85c10b9a173c2648c9c80471734010812e803f007c01180250c46173c2e680b2804b00942e785c10bea06e431240258b9e16f2011c0210b9a173c00f857d00461594a8f86170c4600c40198593007a009426a86b3024e45ca012c02500e6014c572929d255a475c957925b006e0de40c885af0402099201ecb05205500c60188c23205500c664e8069152100968e98133254d008e2e785cd09ca00862e085cd0b9e007c2fa85110ac606e43118021067e25340118e43062e009401885930066059454840318062236a012c0230b82007c28885630b9e06e401086230b9a03040b2807b0631008e2e0801f0a22158c2e781b90042158431186172a3e173465d8d8503be008c2458745004a0304019826d1a22096c81791db0f82049c6134025a11649dc32291bf24fa48f4926926d0852064404540239cda173400f85c10a22077c2fa85630b9e06e4010833f129a158432e8023004a00f42c5847f010100962c98c750e8e236c05c8153018e27aa011c5cd003e14442b085cf0b82077c2b181b9004212b422480331a261a040ee859318ea07244068813015e08143b18601012e0b7c03f83ec8043007c2888561095a158c31186172a3e17042e781b90b9a17d4012802103fa024c4a681df004600f446d81dd18ea07243a3846b015e02e41029359011e344c340880d10261d8c301809702be1e8c1de8a03167e281a011c5cd003e14442e780230b8200840ef85630c4632ec0608745006609b4688825b0e9e1f02011c01f0b82144401080250ac212b40118d13006607743818681101a1d8c3fe86490cae0c1a011c5cd003e1704288802103be158ca8f86170c46024c01285610b9e06e46888e6d0eba17d432e84811a7215cc20b81dd26ca0dc41be875b16a9008600f85110ac2158c31185c10b9a173c01083170046011c24085c10b9a163418b865d03be19f4213896a808f173418b8e6c804700cc48187868043009400f85110ac6188c2e085cf037217342fa80210026008c01984171a221e1c329815d0f3225a41e787450eb605c412d87c1077a1dd2011c021002a009400f85110ac212b42b185c10b9e06e42e681dd03de012c023820c8043009400f85110ac6547c2e685f50cba02b40bd8023004201d4151894d03da236c3698031806239ea0f6c1f1022a04220bdc0ad0b1a0774012801f0a22158425685630c46185ca8f85c10b9e06e42e685f50cba07b49f6817b14421b4c07c8399078e0c2433081df021212444c28f3f1a221e1c1be86e3043a21720f6c1dd004a007c2888561095a17042b185cf0372173406088db0e6211ac0f68741041b077c0ab808f1a261a044068763012e057c3d181d7877a277a047cd110eba057c04740c1803e14442b1951f0b9a17d432e831903be53ec3a2849105462612056c025003e14442b186230b8217342e785f50066105c3c3864d0caa191c481894d061a00c61b18318804b007c28885610ac6188c2e085cf037217342c983a7091600cc6888787099e1c3c012896903be27ac3ad803111be04b41f54025874e007c28885630b82173c0dc85cd0b2600cc68884cf0e1e1aa43c38623004a1584245847f0746162c30b865d197609b40408719015a192c3d4860b0b9a164c2e087870602077c57f87af03c214da056c659078e126a040c31701020bf203fc12d00fd025e4408b0701360eba047c20d0f81007e28b85f5018202b404785cd0b9e17043ca822f034612f4255801f0ab6189415080971a221db40eb8cec803f173411781df2812068c002808f0956170425e80b90b9e1e5406085170bea197412086250ab24b7c12a8033001e35042c98c7517be39ec1e8801e84ab303c6888d1d18b633b44328255099a0ef42bd87c484ab476c1ac92908483173411781df011e068c25585c1097a173c3ca80ad0182188c04b8d110ace316c6768511193a0ef48ed86d7255d08be364808f299e41ec2e085f501ba02b404b85cd1a22173c3dc41d7877a0c6493f40dd8d92533c312408f8b9a023c2e08d1101822a4468a857117fa127c592408f8b82023c28180c10a2e35048b38d1323462f1a047d4090cfe077c158808f00660a8c46983310b9e1704019867f0562077c04783970606123c064c4bd0d91030606080ad816202b429e4025815e008c108802501624bac019896d1286220c0eb890c818317042e78795045e030404b80c901ba173468894090a2e083467683bd04f209042888557176e12c493d42418542234c12a923d24ee178c3b9422f8f4e03762e680c1012e17d42e08d110cba032451882bb04b503262fd85cf281217d400280c9034617343f585c11a2200bc5cb907b0481025e2e794090066025c3cb82a2812f00cc33f85f50cba0c4c13082bb022a07b435b894d25be003c2e08593012e03740d1930a81bb155c15d80330f2e077415082bd08821b146898683102e273c36582c318820d74212822f01b90b0e07c82c2862709e42e0830380664d7457d865d0bea28c418185110aae0e4a181c0330b26188c32e85f514621eb43e140c18bf650242fa862508aa03041898303091f17d42e780330b2618942ac940908aa0c4c05285c10b9a16742ad86d106e2) (ReplayFast.packedGroup 6 0x2bc25585c7003e04240f9821501c904160878511094e2ed404a8107020a037c06b942d0aaa12aa082c10f094e068404a810526b1043e1328513266602fc012832d0ba62ed40af865b012a2af47898a31021212540db80ed15c6043c15b80e484e301a425f8f8684cb043404a426183a607d4109420d92ee0c6c24e833e80cf065c03388a70e45070e2e3821282bf171c546820d004a070c0af420da66629020e5d385051e243a012c025150905966f28f20804b171c2e98024814b072c13b4097870a4d7c70c4025804a03e404a4025992201a46748025017e4ccc04b8095128a0e140fa8213014a080c4d98ba709a206b47e240a59922196c14a94430d1603ba04bcc9100d233a40129333012e04347c384cb173a19cc101820d18be0cf4600409799d24ccc04b80a515b2078416f801f0ece41a45d440a58a224ccc5d6816505be1d9c2ff855301490596288933303ca02965d481650149025e9998511192201a46748203012e098405782b084c30b14648806904061bdc00f824684af06b46584025804a171c674424783ca091a0e9cbd91959011e13b839504d900962e9859904ae009412b93330b3200ac1098c9126be06e442f8203171d009605f9333157a3244196865b04c2329c46681d307520094345804684c34ccc01582130a2a144c56d82610b9a0ea2130c6c50b9a188c192897a84af173405f859919222af41c282570a2a144c56d93330cb62404362868b0c4602a42f382950fca080c8118fa3198e2ea212bc32d0cb6329c46681d3075241d401241d384d61b120e1c11d077a12fc12b9172817f09c41e5864911e64ccc2e985cd04c202fc13c8adb07a60f4470f8713128a1ad4299838504ca240c14486230fc60c7a05fc0bf04c207942e685d304e2074c1e5864911e6070c379893d1dae04340f990de8387070c34f42838e662b8a130c5d304e20f2c32488f314ee070c26584bf09a22a5449e8aa28387070c0dc8bda817f17342e9828311e64ccc64b826114962a941de84bf023a02fa130c5cd0ba6325c138828303a60f2c32488f304c21bcc49e8ed7021a0af40dc8bbe84c317342e98c97050623cc999826117522f0c5dc83bd0a3e12fc93d8795250909862e9827105060f2c32488f32666080c1308a2115b6099435a83d084e3173413885d3192e23cc9af82831dae0af60f982bd154a298c59942bd877a3072138ced711e6174c9af933304e20a0c2b5857d0736074c1e5866103e61e142c287df0fd217843618a6d05790b0e2dd8ad4857b2d8451d8b6508da0ef431185a91c823f5a158c32b0f9909c616282830ad60e6c0e982db12a21d9c2ff85810afa3b5c138429590ae26e41f383e124490a0e2e683cb0c9209e414a82b103a623cc9998283047a07cc15e8bc51b361cbc16285f31d424b9a15ec5bb1a0d0ac628183d108650a0e47982831dae28ca141c27903a623cc99982b117562f145e08bbb15ba07945b58a6d0ec24b141418446856309e40e988f30562079478587670bfe154c6c782b103ca0af425d88f319d10af68ff873303a643ec02582950796192471142b184f223cc6c38d591b36147c158853325090ac66ac8d87096e174c64b429584f2074c479933307363b5c2e985cd056207cc14a8b4d166a2c4451981e5096e47fa14ac5cd0736074c4799333052a3b5c2e681f3266623cc0e9827907360ac42e981e10b12325c8ff84b71ab10a56526829515850ac65dd8d87168e0a5616281e705290a8e2e983a885132884900821b202109e61e5864904f2144437985d30b9a0e9213cc6f3021a10e2132cbd90e920daa130c8f32666080c51087030e922602056d3330b8e0aec056897a84ab14ec975424783c22cca100cf651a0106f60de820118ce2a62100c1bd003e17aa0dec4c119d606f426982c71f7e079463e41bd8bde2bd40de84ad0dde0e6c1008d7c837b06f412a84ad048e1a842608ceb0ada09841cd8b6d0cc633ba130c84701f210fc54241bd837a095425685030bd600cc42a81dd01f20b7c361881704b73bbc341866719dd095612a8ab5003e32aa12ac255260e352c2598d2a84ab21142398507129e2db2123c4c10a5d082ea408bf4828b0dfc105881f101a051412389350be2289a123cb311675082e8b38b39062a082a0a2c38d0a3e14740a281211a9509167e48d65226109060348aae845f0e7c27b42258202149210bd45117e9083616287391bb508162b584c2840303e41e240f181e2104a0f8c30f27d907be0f282df12a211ec3b441eda5b60c2c29682a103ba1b1c3ac826e83af1f840f2875683a3040430a417b81fa2772084c369139103be0268945021241d42c580ee82cb136455e41618b8e2a4c2e98a8d150e29dc54284650a4610bc3288835207e2a3a0afc5d314ed054e54184331bf24ccc2e385d302ba054c1fe8a9282bb2c245fa415394ee29a42d18a71051229d2099c1b503fd04be0cf8ad0825321dc35486a718c205841318539033e1efa063c50d048a091c87440c181fa143488040bf84ae49ea059c5cd153502be01486fa815b1c0c10b8180812f2f647da8fed02523e4a049cb5b28a1023e0ee808681171a3c7fd408183ca0a942c1822480ff335c21981188083165402089f280f744cc95e4047871e41d2012c32d017d008e0e8936d04dd00861bd852c803f008c012803303ba))))) (q (q (q (ReplayFast.packedGroup 6 0x85a11dca4f205900be11d825b101a1d8c01781dd28a2007c0de85cf0b82096c40587bd17ba2fcc3178bf917962fc211dc5cd0b9e17046888d15003e340c5fe8571058e327467c82f119d907e62de862482e3278c1c689ec805f173c2e6802f0b9a00cc68c801f0b9a00cc68185cd006602ac00f89cd18b633b40ff8bfc815717e419582bb006202ac31280670bf20aec05586250b822d0a033cbcd03f2005c9d680668157173c01882bb0656007c2fc81710aee02a415880ab04762f32158c5cf05760cac00f85f908ba12ac06b93a482e300c42c98c3702e10a9613e825e8443210411042a38d321e8211ac1e704690a5615284508137096c406852101362aca147c5270c4e18cca18406d80da0b7208bc06d022d0a26036852a800f01b4003413f80da04fa13cc06d0dfd053e036814e84ef01b4a48426980da125a132c06d0e590986036937e84bf01b49f4425980da4e0212acd15164a08a45fe424d803e175211ac5f305b1083657c81b5167507de0d681ab18dd076e243873c83a71a3c00541cf92e233d20e5c4d7152d070e0058b40836f1a3c8154197899608ba0c3c4d9001505de25f84d11a8905d616f86a10ece17fc7a8416b8ba633e20afc2c7037a3a2207fc683101a1d8ca288bf28183338c5c88c3519a9022e10184ed03ca27d203dc08b200501c6080895a80df29345668aa7157604741a0851f0c720c8a036c07b00da030440686830cce01bc03888c910ea057c49c407b80f603fc036415f83ca383a07fc5c11eb22472060c77702bd01ee4618175101901ce086865f046901b607f80c110b601ec47c895900de01cc036894708ca06ac0b540ff80f6239446183370182017c42640c1924601ec06080fe82db040425a412f8202335a07fc16d01fe01bc0388177025e21fc19b87770f120d7438e8187054a06d444f4187a65e21e2097c06f00e204bc451417781fe2fd4444806d00e2218c0da82a503c20934705416d81fe222c45d806f00e205b20bac777104905b670781e110cd04be9be888681ff03fc0368073025e41544b7806d00e637f419787cd02ea30e47b5412f8a6603fc0c3812f107a01b4038875520fe01c4036904f210a4bd469684a502d904be07f883d00da01c46f9865b02ee0d340978679083105de03680ff00e2421c299908502ee41fa0c3d4bf1086206c0cb853301fe01bc036906b20da41840bbc6bd02da258428c895882db23a44a383371191057e41288c281ff03fc41d8bd300de01cc0af88e112b224c43fd87cb0d8e20920afc0ff10762f4c219816d02be1f4c48a806f00e613f43e586c702ee209445d417780de01cc27e87cb0d8e1474038887f001a23120b6c06f00e601c4477894b17ea335c771887e82bf01bc038943902be23ac4ac887f1195057ea1c931d00de01cc03884fd09fe0ca447040ff82f203fa060c513018203fe466883b18c203fc153823b2a5e001207fc83b00e601c471d8ee50e4e10f477540c180e601b403880c1107650646f98ee5280210f470440c18ba603040c3851302da03fc0af88c9097e22fa0b6c06f00e6225444488250ef61a4444c88c1100d057e07f85c7117e2324037806d123a0d3c1de908f02ee466a07fc06f00e2383c0f381e1003e21ea060c4d901fe04043bc8889003e030207fc06f00e222444628e0f03c221c2060c06d00e204043a88779119d01ee03d80c101fe0cb40af807300e205b441d93b3045a065e78c85be82db144c46640ff832e01bc036884d122603fc0b6419780f6030400584d910a203f43bc88c482bf057c0c3c74d26a1057e038883b28324eca060c07b02be25d444d80c10ff1057e00f896680f7057c03d895500de01cc4be84fd0f960306363882511b901ee48a81870e9a01cc037807b256e13f44a3407b80de1f1c3e586f90d721b1c060882500f624740cb88c908ca146421788be832f002c26d88c480f7065c2e5807b1921065e1ea88c900f7002c039807b09c2229442481f100c5061e039806f0ff61f1c3da891a82bf252c49b806f00e62fd4412877b0d2214044b0414796ee002a087c1b5115104261db842a820f15142a08ee6817f0d241b840138026321a057c34908ed02b6622866880cf529c13b404f8a5a4b9c36182c705be29840f08aee808f51d41b940259c36387435b400b8b8e173400582a30016013c9998025015e011c2e981b9015208540af862301c9011e2e9800b008e013e3998ae30129011e05f868b004a02bc0058adb12ee057c999865b015a011c36282d70709011e56d8433192e079489d8fdb023a327c09182c28017171c0058067009e387c4238107065a1f2417a933303a6076c32780630396096412f804706dd013e0338025009e170c2c7873b041a018a027d333009e019c08485cb03a50426999804f05fe070a027c5c70016019c012815f0e76083417180e48017019c28a800b009e164c1e8404f8016019c327859100c5002e03381f30016387c3278bd2801702fc6d3832503e6019c012832d0a2a196c02781f7075a073c34583f5041a002c134818680cf173403387130129019e04a85cd004a4ccc0af886b0212051c05782bb00cd04260fa80af02be0094999898304c20cac2e18066820b1c8c0d68196815f043c2888561021e14442b394cf020a02fc08785110ba60094999815f0cb602e405d81a304aa) (ReplayFast.packedGroup 6 0x122c332927520220f6c93e40898a6600440b8898f00d24042036c06b016a004400584d9061e01b4086806912823dea036cbe515422a5c5848a5880d701b40358cf880db021c0ee8729172101ae005806d09b201ac00884ad01122e944fe8d1b058a17345e4839f1a8d0226060800b00d6004425680890b9a2ecc52380c983ca08ba044c5cd01110306005806d09b201ac00884ad13e22e7c15c811d1bc61da40608a96811304042308f09186a1da447f863b165101b6044806d19f50306385879a81331734505408980d600445d28d4513fa378c0d680fd0ed21c2c6588aa080db01b404480fd13c102260358011001612b404489b5023a376c3b4870b026e01a44c74089914e21f43ea876329022d9a036c06b0022002c2568a09176203f46f1811d0ed21c2c120813680d7002c26d84dd0866030202dc5cd1a8d01569ab8aae80a72c6c021c02f19e5010668685531a2d00de20f8379081d00d61f18010804b190c01b8025006a18f41868042806f00dc020802508ae10dc3204025806e009435586250082172406440438082115c01b8437004a1abc32d865f0c820dbc0218127164e3c6a021c65d0cb6090a01ac041006a115c2998036806b010c02080370a2e009432e86af0cbe1aac31285c9041217ec9a9829d197609bc00b802b037601546dc8eaf1d363aa460c8e971d3e014c210827b05f238cc75181991a66502c1d880351d4e239c1bb811680ab197432d80550141010e021804107f637741fc8dd9004a1ab4357865b0cbe36d42b3854d00b60dbc39b809880b701041fd83f90d5a159c01286ab0c4a19c401b404380820fe402140559a821cba021c041004a0fd41fd85c9019a1aac31283d50cba196c32f8253082208cc192803500b601ac37385dd0086131402086ad291d010e02083d51e861afc79e404180aa0104008804307ce01b202ac0410022010c0e480250d56189407a86f080870104008865d0cb6197c4578dcf037a2e52020c0431bba00dc32f865b00aa374c00888af1b9e0f5c0208dd880ab00dc01286ab1d8e156c0fc404380aa00dc012865b0cbe022402180411dfd010e02a80430113009435581f8808700dc02a94ef0085015600880370a2e197432d865f0752015403683e507b62e54797855b08660384159406d8022197432f83a900aa00dc32d81d10083156c26f40378cba197c11180370022098402083a900ab0a5c1f383e11e4501060208261006e088c02a81c90087197432f83a91e4e08ac6528ed08083098401b8011004a197432f8eff0752010a01bc0550cb6197c593805508ae196c32f808900aa185c7a582ad1e6610b40208f1b033a009477f827f0446032c1ea805300aa3d3c2e4806d056a168401b8ed1027e32ec091821a80830ab402a845707aa088c02980250082185c0938f4b1dfe3ccc7a7843101960a0472784a5033609e41e1404180aa0a0c11182b508ae009432d865f07fe13140208ef3043a3a9c9ea8ec4856b0ffc79342ad87f20152141c0550392015432d865f164e3c3a130c0550cb6197c593422380aa196c32f81c9164e37720e4c65b0cbe022422b8c2280ab01540e48e4f0d5a196c32f856309c507467918f2507be373a02ac1c9004a1aac312822303ba082402a81d10cb633b20e8c65d03a2357c4d08c1083a317ec0e8870519dd074631e864306660c341828b7280ab009435586250cba088c192825303e608f410480551e8a37847808f351daa09f41ef8421043a0ab202ac055033612940e8425388861e020e8c0251e5e3bd46e98ec903a2108c13e821d04c1088e0e480250d5618942fd865d0d5e196c111825300b616cc65d841104de0a0c050872f05ce129477a821f1ba50a0e75a84a51d51094e32d8a91004a1aac31285fb04a62a247888a9284a71ab42b14223804a1aac312865d0cb6197c11185c90b66004402d8aa515562a545548aad073e0ad2111ca85004a196c32e85d500aa072435586250d5e016c65d841104de086c20082231b723abc75a8e9b1d2e3aa475380cd0336108c699940b11cd088e32e8246843700941d041d1804a03340698dc283931ab4256855f024f196c32f808880b7049c02d8db9043a3a4a02dc21f00b5049e0128dc31d36086c75e4123804a197435786ab0392048a021c0251b860f9c7794035806a373c0218db8824725e40f94035806e00d475340418cba196c32f84c50e3e079445c8d5c804b00940918041050636e2020c0250cb6197415e81230cb60104013831882471ab4357865f0e42094a012c123024e18f4321865b004a371ca3f8318824f197c086865b024e16546d4412783fa197c08682a104b6204c39f822303a236a2012c65b062e0092091c65f021a048c70681271c09048e091812d1c5d0a0e1418e72857b1cac05042798f3a09e2141c65d0cbe04b40938e05050638ca020c0411c7d0096356865d0d5e196c32f86ab021a0092121c2430cda22ca020c8b11b8d00960208024816f1a3c9f64011857a171c64c82bd0b9a325c53b82d9002202dc28d4063a7ae018a16ccc9f0d420af42e68c9705b229dc7a887df258a17943508be917c613ac7cd42d9857a173464b82c714ee1a847a881e51d390b0e34791fa857b32744568c9d04b620343b1803311ae2f7208dc33702350ade6fc800a81c34c0c34340df865a038406f42b18e46)) (q (ReplayFast.packedGroup 6 0x1572030c02525d9010e01281d4807f0094310403b804a09aa007c0250d6d002600485cd007e003c638800f007e29ac007803f00c20044034803b16ea002404585c718e500fe004800b095a00ec01f84d91722335467182c5020204743af8707008604da029c73d002100fe01d8b9117e633c467186cd19f500ee00485cd17e633cc54380090076018401f81f100a600440f294510ece17fc4b88d4f0bda08dc1cf849919a9014e00485c719e9010e03089ef002100fe007806100220024535805318de134401f80b5189900fe0308011001e014c63784d1008600fc01d8515001e29ac030801100d231cc0048c65077a1a3c036d02b00cb0e1439d839080a7003c5358061002201a401f8c730012014c26c8c65097e0ef4815879503723012029c009001e29ac0308011189a132c05a4043801e29ac030801100d200fc6398009008631bc3158c4d18ca04041de8f7b1e260e148044043801e29ac030801100d233ec29f91710a66404201fc5c70011003e021803f036a003c67d81e70eca296470585830f1100fe02180530012171c00781e70012019401f806d032e032a036cd2903c62a5a01fc7e90d86514401f82de80cb002400781e70afa08f426c85c70ba607cc00880650fd21b0c16f80f9012e11b4311829502c1019600485c703ce17cc0e74053801e33ec5fa83370bb62aba007cce3001e014c67d80650a6600ec036851f00c2138428a803b00120d6c466400f80a601946a2800f00ca35b404481e5155d0226032807f001200ec28a806d016e2332029c06500da003c0298d6d1a8a2abc0f2807f0076145400485d3119a00440bb897680a733ec032853300da02240298ce30076145419780090976147c7a687cc80a733ec0298b9f07fa2e92044ccfb00ca14cc00480430112174c060801125a201a40648d252069022601d806d0012145419787cd0ba625dc041c4d1002101b60328cfb06ae2cec1068b2f03fe2ba2032c00f00ca002459e85d303e600445178069212e002458680c91fb61364595406580c2010c008800900760cbc28987cd27da1a3c4bb84bf1a962a846368c0c80c3174c004405380a60ce400484b5265e04043c487630b9a072c6934053867210cc4a48cd7186a3c2408087610ec61c0496287891df222741ae835f0516064421880cf0511010e679800f8b9a002667d8cf90086003c67c8053076a00ec0ef8053001201841148cf900863bb4638406199f2002402985f10136010c471801f18e206f42068ab080a7014c01d8b1b065e2fcc0048cf904b620342f787770ec600ec6b7850302360182004ccf904b6205c365880b258a204c301880d0eee0b8433180430076056c036808315f2225c574863f10c24cc477381910502033c218806504ee27549d48009038e052437e408399f2096c036803b03be0ed4406876300862cf46388c1b1a5e5144163805480db2fcc67c825b102e1b2c40592c51026180c40687770ec60b84331803b02b6018431f886126623b9c067819105420a042188065044e235c1254065866e4d6c193863705a20b3c0a48715279e165c132814f0c0e01642d4406198a2010e67c804304b620343f0802703ba154c67b40438086077c01d404399f2010c23a405b873e004202ac8170d9620343bb871d10c211349ad403b93c200ec12d880d0ec603f404782de807700ec0b580108077016c67c808901fa253c26a808300aa06ac79f878b1e0a1a142b788b5112609fc406880b102a0b2416586d50ec61ef438584a3027204ec09a803b00c201940cc8167029a1c4438a93cf27e609a4051814f023e0edc1a385291df901560368055003e31c2041c4d5129e022407e805504b620e440688150fc21b543b185831e061c2c07d844b03d2020c0d58bd0810704e409d813500ca030c134839d0d4205bc0b480830326056437440c38dda1c44061816703260532044c98f0112016c507894f09aa1a1440687630b82282c76d89ba8113016c1ea824d00d9016e044805b13fa12fc03683d50b8e1a5c50683bd24f6263c03481b680b7016c044809480b7016c07081ab150e01a434e405b897e033403683d50112144407e8aa100d2171c674866500b603c402585cd1a8e079447a83d91fad016e07e839b11ea016a070c0cd00aa038407384bf18c9039e0fa805511da01b4288808907aa29ac034900f068a039c49e80f100963f6c0f281e118e218c457c40e7804a25dc07740e181fa022402a8c6504e229aa066c10d01fa022406680691f0e132c66a40cd8b9a043407e808907aa2a5c55884cb01330e7c1d49104811301b402a84ad09b2022404c81ab189a29ac05ac0c90b9a31c204cc06d09b212b44c789f101920262044c06d09b204344a0868f218901b64f0805503ee33ec05a80fd0e6a2fd4044805503ee02d467d806d019a004454380fd03ca45e412b40cd8ba60222036c0fd0e6a01b2065c5d3002103062e681531541022604480b580aa3142044ccf119f202244f08cf70afa096c406812100a5022612d880d011226ec8b38c1f0806306a044c0b503ba057c04440b5810e02265078cfb035e07fc6a6405580aa33e467d8663011e03fa036c5cd183501ae03887d480ab015403682b680ab01b4035830f001618d42e685c7011214cc67d801101fa02d4073805500d207947bd87131fa102d600890fd0912) (q (ReplayFast.packedGroup 6 0x3c00880ab120200748118069010900060288077000214cc0af80090022139c00d806700d240d2000c0770046002419582bb06ae17dc11e8d23000221dc10c834b01ba4fb4386835b05f24bd4a8f89cb00c1008e19580ad1a4600cc02884670052002419582bb06ae17dc11e86cf0046167c9e89443045a09f402b8409286617a412f40ad8012014419582bb015617dc23380ad0c4a0a7c33885d50b621834069800f287a00a42cf870c81a7004418b81db0fc502b602884670d9e4dbc22e406782460234249813680b3016476b405180a200ca02cc0af062d014676b805120f6114c22c83171b6202bc25540518b920cac15d80ab06ae17dc11e85fb02ee12ac14f8051161e2d0c308841d08860c5c17093a507e6019c02c800f02fa05e4056813d01a6045c13d825f07de052c0c5411782e2045c446417788a62d5c25540c7835e031a013c0270b8905c60138d0a82df009c12a404f804e013a0b5c027139905a601385d682cf009c68840a1804e02820b0c027181d0076013801c82bf009c2a5415b804e472a0acc0271a41054e0138594829f009c68e414d804e427a0a4c027182905160138cde8283009c592413f804e33b209dc02718b504e60138d02826f009c4cb4135804e27aa094c027142d049e01389aa8247009c55f4121804e2b4a08fc0271659046e0138b488213009c5814107804e2d72074c0271a31039e0138c3e81bf009c6b540db804e366206ac0271a85033e0138bfc813f009c605409b804e270a046c02714c1021e0138a22810b009c5484055804e2cda020c027153900f601389f8806f009c48c4033804e3452016cd0d17ee2c7c3498c54804f009c2e08027050e002401b8509005a00cc01340378012096c40592c5008200f4042805504b620343b1880f006e17c415181e1042d021601680ab004d00ce055825b101a1d8c01981dd28a2459c4d2852080ab26a44d689a3218e269a016c027005e021402a825b008207ac2e7801101aa468c93886a1102a1a8c0a28009075600b44ef40858062009a02ac67f004e077c0208027006607741bf828e8083007c0134037935234bc4e0402d90164b144068771006e0212013c055004e00b404340378a4613e42ec916a805b077477780411019009e0168bf7004e00dc0168027007a0234197825b101a1ddc3b185131a1a046c62a408d805a002412d88170d96202c962880d0ec6026c046890507122cca04dcd9f16a630cc0ca8c82811b00b46978afc80ab00b4686402780aa0cbc016825b101a1d8c3bb809b1b1a2fd410b81dd011a009c281811b18f5026e12d880d01360774020c7e10081026e016802717ee00b462a802d1a1a0cdc72d8008811b00b46c6866311f608045e34041805a0104a4c8bf680ab11d412d880d0ec60ac440592c5005a23ec68485211a1a2fdc0838c54807b00b4545825b101a1d8c3c98a56806f011c23a402d807a00dc04f8055005a01dc62e8c4f18ae3bbc40592c518b20024291866e80ef01645e94055810e077412d880d0fc2154c02a8bfa807b01dc01e8bfe80ef00f4677866712c62a4a02ac087049e096a01eceef10164b1440687e1006e00f402a85ef0ada15242a9839b03ba021c016807717e21bac7888bf480ef198c4ae405599d634043098bfa807b033c777880d0ec61f8401b809f0bde15242a9839b03ba021c065802d0012193c14c882b01f252045fc4037807a015412d880d0fc200dc0ee8553011a027c03b832f0a26026a03bc25b101a077425c8763031251444db4055807a10cc800403d806e077412d880d0ec600f201bc08d04b620343d98037002200241c08c4d00aa135466b8ce110462fba02ac08d04b620343d98037002200241c08c4d013e021c19787770ec61c94670811b17dd00de04f8087011a19fc01b9347019500de1ea825b101a1d8c2be800900ee17bc01b8a931db62ffa01bc25b011a205c36588150d46203402a8bef14ae2fd45e78c4b105a075c0d4803680ab023412d880d0ec6514429882c700aa299a067cbfb1a2e14c4547409b84b620343bb876317f6316408d8d16811b009c12d880d0ec6077401e81dd04b620340808f02810b202c3de92c5101a1dc48b58523010a0a349a2408588ca12a499d810909f100de01b893280ef002404d8cab0a0e1e94541405980b21a9419682bb04de522411e835727a2510c02b827d289e17a41b79433279a03a412c4059a7da0d5c03b8141000a0164353832d04c604a40c24059880e0dd402c823d27a209fc9ee943528121074046825e80ef1a9c352823d06ae037c1b393d50bd2021412e93d105d64f649e6943300ee0d6c812825f085208b2023c0ab008d017626e800a808f011c06d81d300b9011e289832d01b601740428dcd047a0d5c18b82bb121e011c057841d01ce018618e818d27a2510c17580cf05490176289805d27da099c030411783ba009c68581e51521031e0638b1521d1031e35082491d061c6c30493110f1a0b7c0638360822b49d493784f5232503fe3628405002103ee3588d30811f11a42bc808e804b009416b40f5804a0c82079c025086903be01285b881cf00945b740d9804a0362070c02512e5033601285b48197009408a40c9804a2742061c02501e50306012838a816b00942c340a3804a0a42047c025041d022e01282aa8073009401c4089804a) (ReplayFast.packedGroup 6 0x1ba024d35f0372498c0a39268808f011c0249017027a4a32024c12302ee4062023d28b202a052c9444045a00a47e410f9248808309cc0bb8190800700042e980010b9a000a01bd20b2422052c7ee4003831e02540008515006e0d54020851101220b0424181f50b8e0e1402280ff0c46185c001811f10d5011628886a70d62022c05181a50dc1010601b80010032120c02280410d6a1ac413a80190a2a0082022c0190a2a369c0108001090601062e3809680330f441e98e1f0032010401887450d6a1ac431180a48083000401983d31c3e010433b80ff128a0e12020c03307a21a9c07f8041019a0382020c3d307a2006470f86a70caa01ca019c5d30001006600085d300020abc00c804107a600cc2e38384808300dc157403da5564ad40a59032806f123404a4033809a012c02280ff0c4603ea018c5cd0001008600085c70042005c329864f0c9201cc04a402f97ea27fc6318d568047264450981631429008600086490036070c0a880950002002c242804b008a03fc64680a9037e0d4473d40038002002c001401d82860bb41d9401b80361aa400e801f8002144426c85c70b9a0e9417f843b0c92195c0a880c10386012464680271cf50076000851109b2104c078893d01fe07d4346804b0c92171c0e18623191a09b41538e7a803700042e6800109b21444691864f07490056085852304750006000802f00450006000813b0046007c0748141002a006c000813f027205ac09a81090fba1b2c70580848037173c01140158062008a000c001002a007400f80a102e228dc0194001806e172402380210002014402781f3014200cc0b88041007a00dc2a987e90d7605bc128807d00364f5c06c401b8042139c00d870900c501460b080210002011c0c48170809f011c0108001014207cc02840478b8200da020c021000200dc2e08158807b00840008140806f002401e8037003e14cc0a685cf010a006c0349034807b00dc00f90d0806f0084000815902e2008400080ab02cd00860108037003a00f421980470082027a023c101007a056c2198021003a00dc027403d803e05c40108033003a028400a8a36804f1b7c06240078596001a010c0370042009c21982250289009e0a28037004e1b0c067869b0a5a141c0044027804e0404a404027804200dc073801f0d2a05c401980090ada141c0468752804304ec0a28021006e00c40b8805b0b9201e2010c03702c200840a2809b004e0154023803d0a8e031c0f08136807b1a54319803d0242021c25782cc808f00dc02386950a150156083816901a603ac02a409b8042007c050816102a600dc0ad8546807b1a5406f402781b61a54094811b02c200dc01381131d5602740b8402182c200dc0ad809b01aa027c010803c8137056c0b08037015e13cc3da80d10136223c0a440d1806e05846bd815b0bee058401b8102815f056c2fb8161006e03440578103808e040c19b814f03d903460ad8161006e026c5fa84f3003e4c440b882df011b07940464037806e0564018803702b2007c09c814502a603440674037805e00da020c04106150346068813e832349f48ca84f524ed060e674852316b105f60be900702be49b20bec17d028e402202ec05d21e9011e02380d482f7498c0bb9264823f020c39140f78d96407a07acc170ec103766cf8b4f186232043498ac48137026c081809e818b158497b853c815f05846bd408f8ad60374102405d9ef605dc87b40478206021a00ac015011e011c07a8015011e007c0a9800b050a07cc4f9815307520b0c02d817a808f01740a94041823e078402040158a260cb407c8183015e06849ac80af01f2144c196818301ee011c0d08015046250b2057c51301f20cb40c1804701ee158c3a0890b002a02bc01f9393000902be289856301f203dc02382e512160cb42b4803a811f03e42888187003a064407b832d0306023c2b18b4b11b6193c071803f033e243a047c18701f2064407b88590a220cb40c18095003e0f241e78791009239b400e80a103e60c5c12687db089e4f5c33d80af057e023c48740af8c1a183c07c851103220cb40c180af0ac6068429e40af9b9a186c22d890f015e03120c8c0fd030e04d20c6c4150e190316062943d121d062e28f82c5023a12820a6c14d01b6146406f4189828203a434a8234830b06c40a5897a8213147c08483aa80230fb40084181877200420bec3d7002105e61ee801082ef0f6c008415f87be00420a5c3e10021051e1f28010827b0f9c008406980d20042093c4cb0021048e1ec8010822f0fa40084111897e0042085c3bd0021042625b801081eb051c00e40598b9a0162062c0470189029e05380f481bb1a8498f40d3824e06bc08440ad99d228b41028aa48157033c0858140813304ec2e68c5480f3059c0678d1f010901de8df868f23ad01d64008a73160232145eb8f511bca34ba033c9931572124c52d406180ea01e46d3826c80b3174c17f4057959639b2028c31709ce006c8ff40298b82171c011c1710066021463680ce803b12ac055805100020ea400e8023008e17dc00882bb0052189402b81810baa1ccc2d8811102a613c202bc2bb0bee18942fd80ab02e2089c37a80328053008c6d8845508b60162011c00100a20044055817109d22b7c0118153021a3e1c03480990081008e19585f70002014456f84e912ee)))) (q (q (ReplayFast.packedGroup 6 0x79450c805d0e6a03e408083651a6d017601881b5157a032c6c4405991fa3bdc3b282210552069c0e0405783e615fc17b876480ab01a403c40538d4211c4237816505b50126170802a801b01ec00640458146003201ec79f013200f2021c23f01b500d64bb8343006a0cea015c07300190096085806c801b00340c78025019e03ac9f6802b1c5a010c02e8053021a3c4c2ad861d08aa02240b9859f00c5010e0898024805700940c780cf00524fb40158382804b00a40124041811a035c314402b801a02f407e80e8804b00cc012802b008a063a015c00d27da00ac5be80d301d100ae004802b001a01243118617031e0fdc9f680c7015203bc03b8e610306026407d8058805700ac00686d305360842015c00d0092063c1fb93ed09c2031c01582d30612010c23f80090a6601547a4804080ab177c00640498092009405e8383031e15f402b805280934fb471c800d01d203f4024838302f901260c78025008b15f402b4025806200cc012809f1a0a06d454980691f7100960128045016e023405780690216147c808879520110116299818f095a01140248aa51aa2014603481b50205012604c8008808b47140da8ab900d24042012cce91b0e02946cd8133185d003601480e7031e009406084330092019c006808d016638a45848096801b039c012804900ce063c0608433095a00340da85510faa1ecc0228a450f56290a022c18f095a06d42a887d3258a2274549400d81ce0094033800d00a20114674818b00a901460c780c11719003607380250092019c0c780c1086612b4035800c808b039c0128067008a0142033c18f018210cc2568cd7013a019c045812f00fe07940188108811733a45d380451aad0126073818f004a0304219804919ae022c04e8067014233a40228ba6814310cc0ae8cd6813b0574046408b831e030466b843300ce355c0c780c1025e335c21984ad00fe079408281088093063c01280c100922a4c028c18f004a0304028808d016602841628675023a1d7c3b782f304060272028c0e7031e0094060843300a201560da80e7031e0094060843300aa33a461a8d3c80ab0b1433982030efe0bbc3a48703066a01544344051831e03045d18baf095a013e0da891f023201343dd821f01ed012628f808d19d201245c7804584060ce40228a2080930234522816d15290096012804f011603c40248106809f00c40c783a90916022c0788c3c804b039c0188051031e00940f983250bee1b6402780ad00a6375c31240ad81ce02a40df87cf0c2e02b406f404f831e00c436c8623009d0096018818f00ae039c01880511206188c0c780cd27da014c012838480a3085410980bd015200ac17f8050808b2f643a48703008904265dc8e8b1aa10126024900481cf063c04d80e71221041e0bd900481cf04240c7809b019e041c2ad8113022a039c0348e6d1cc23e5c78984a50f06402208ac08b27da063c067900524c605dc9328783019a0092089c1131cd9041e08481150052022c0c780cf26be046c80481072009046e0c780cf00d104560c780cf1c7205f49f680cd004a1e3c7044113831e033c56041098116042206fca210366037c07dca210e961b8c2d08e3480f7044c08a807b02ee03ea08ac123027a3ffa089cffd24aa052c92b403d807a044c81681792069044e08b815f2559026628c85231a09016655181b50119002e00580988003016400040dd8016037203ac00b00e900b6005802c8213002c1744107801608e2082c5d10001040e34e800080f701ec00040fd8016076207dc619000103c600586da81d718ac00040e98a860002073c00b16e50386466800081bf002c10340db801607ea06cc00b0399035e005883281ab002c62140d380164cda068c00b0661033e26e8000819b1a2400040c78cf20002060c4db000102fe0058c80816f002c53740b380163132057c00b18f502b600583528157002c53940a5801631fa051c68f000102860058b7e813f002c641409d8016322204dc4d90001025e0058b5e812b002c52940918002174c041408d8016313a045c00b0699021e55281e7145901de00084ad0d1e01dc34e817723790216019806880fb2f4c00d4079824e4062032c00300c901ce005831080df2a0c00085cd19b2002c00085d3189a06ac66980fd00dd00de00080370d1e4802037c1e5022201a499082de802b02cc000400b8002002c347801480cf292461a8aa2807f016c0f74015807e005448840638082002202ad4fd16e101461e68052807f00cc01f80010b9a00541d48ed703e647ec0288fd0807f00042e6801500660ea42e3832d1dae1cbc1b683730f920a4c15f93ed0012018c02a851d0e46144c01f8e0880c71e5417d805280ab0ea493a901100a301a4205404b80020f0406b8716802b0004005868f0002005400584db0b9a015a00ac00100161a3c73680010016136c2e38051128a0e140fa868f00a60054109800100161a3c51085c700a2061c25685cd0c46185c76b81f306e2240c19991a100962da408285a100ed0056000800b0d1e136c2e38051128a0e1402981f5030e173430e86231dae07cc05f85ab042211144818e6100122d14659818300ce02b48d0801521b90106020811480a3000428a832d0016014405b876a80a30004005868f0c3e13ba027c38500a5013608080710dc9012e6748abb0976) (q (ReplayFast.packedGroup 5 0x41e8801f07e2105401580c70c462d2c3a18569006200a430b802f086e14f40d180b905fe00e4108800d01ca0614674801900ae3f7a006c0430255000601580c7003e193c32b80f3008a000c00080310c4600ec06880610041000601580c7003e193c32b80f3008a2f4c01794cf008a00c40f986230c2e00a405c81a31cf60714108801700021d04006804710d603643978359048a08fc19b8aea805f00c40f980030012012c2b0802f0e46044404c9210804b011400180090056007c02580c7006a193c32b846b0792038c07981570ac202e40cf8bf51a0a00bc0128e7b066e0264018802917a631d406c8036806b011400183d108360abc02a93ff1e6e118c01d401f803e0022017c04b19c9007e025801f006a00f404c802f011900f600f8035008214cc8f08fc7008a045c8f140358056031c28a803d008a0f4407f80350cae019406485b701fa0c3201ec01f0056012c67280990a66011401e835b00ca16b43be83870b6e02c405d80fd00b239ec0bf80b4808301042998045000600f4014866480970114028400f8096003a02cd35901860b5429a405180a2112404180090a7e14cc02c8a9300d23f1481a81b50132023202cc5050a3a153c81a91e30faa04b403481b50ec6520404a405181060164028800880b32a4c004853f0a6614741df903480a300a429f853300ca00f4028808c80ab03b40b98156804b14cc04c901b252e052c947401f8a22026c2b34019848e021a008c033002217f402286950032007c01881f3004a2b1451a857f011e3f4c0989204804b07cc03488090049007e2fe801f01560cdc52f401f806217f400c8599004a007c03a402580d207cc0228b4f03c2356c0888fda803f01a40408b22803317f45478031003e00442fe80450c0a01a400c9019024a0eec7e981e5017e0164618401f8bfa2a3c034801f00aa07f4085803100d217f401283370442079405f40258bfa304a00fc0450bfa01542d0810b1fda510c0418123004a3f9c001893f1aa6038400f4055802201142cc85fb00aa24b43ca902a80ab01142fe8599010604440128065127e354c19f807c804b049c2fe80b3066e302200cc069008a009400c8c2d00aa406456d80cb00de27da012c59900ca405c00cc5a11fc9004602285fd0b322a3c00880330032000c60980690222009202bcfcb0b423f5a00cc033006230c4604856b00b604044a840118bfa01142cc80310022037402b8074802300cc01885fd151e0114302866b0bf617dc02e80bf00d215ac0f2822128a2024c2d087670ec20a842ff860116f618942c2845f08920e6c00c80d5002101761998059847a00c402f806900b2) (ReplayFast.packedGroup 3 0x3e01880050059001e0008015000b000400280b3000e0044335800f03ca05545f7400f800200145414007800a00046704005820200140038033007d001e0f28174800b040400680070d4200cc02d8f210fce18ec002863908f100360198126800f2a4c024803302020044335856b00b6049c73a87b70f6217fc30192c50b0a16942d381e9030211f400386c0800b016c23c805308f9000e28781ab009900060198009003e012c0228003004a00041e8841b07360fc407c800d000a004c00d8bf5041600c43b480290c1200740114005882a000c1978005018a1f640c6800e800b000c05381bf004e0012006c0450006))) (q (ReplayFast.packedGroup 2 0x357a006c0010cd600440068cd7036a02444ab8008801b0034000843300e21f5467e810f0011000e00080310006003c002801313e6286c00889bd066e03d4a4040138002032c0228977001a3362001c00100de001c006800100de02140014007800a001c00681010062002463c8a5a801f001400780311515) (q (ReplayFast.packedGroup 1 0x40409380050006141c63c803f14b9001600181270202002463c8c2e8003000466d4003800a002c0008007000a00c40018433001a33646c684c7009e) (ReplayFast.packedGroup 0 0x33006200a400180010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35971 : (runProg 6 (evenMask 217) (s35971,get4 s35971 0) p35971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h64 h68 h75 h76 h80 h84 h90 h93 h102 h107 h109 h116 h117 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s35971 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R Z6834 u68 68),(R u1 Z5 1)⟩,⟨Z924,(R Z5023 u107 107),(R Z7528 u28 28),Z924⟩,⟨(R u116 Z1858 116),(R (R Z5542 u93 93) u107 107),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2839,Z6092,Z2839,Z2839⟩⟩,⟨⟨(R Z269 u38 38),(R Z4182 u84 84),Z6975,(R Z269 u38 38)⟩,⟨(R u7 Z1139 7),(R (R Z5137 u84 84) u127 127),(R Z7755 u28 28),(R u7 Z1139 7)⟩,⟨Z2166,(R Z5639 u117 117),Z2166,Z2166⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6316 u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z4482 u109 109),Z7145,(R u26 (R u12 Z456 12) 26)⟩,⟨Z1385,(R Z5243 u117 117),Z1385,Z1385⟩,⟨Z2321,(R (R (R Z5734 u38 38) u102 102) u117 117),Z2321,Z2321⟩,⟨Z3425,Z6522,Z3425,Z3425⟩⟩,⟨⟨(R Z700 u80 80),(R Z4906 u84 84),(R Z7291 u75 75),(R Z700 u80 80)⟩,⟨(R u1 Z1675 1),(R Z5445 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2581 u52 52) u58 58),(R (R Z5833 u109 109) u117 117),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3610,(R Z6741 u68 68),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R Z6858 u68 68),(R u65 Z28 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5053 u117 117) u127 127),(R Z7594 u28 28),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),(R (R Z5564 u93 93) u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2920 120),Z6140,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4230,(R Z7046 u75 75),(R u7 Z316 7)⟩,⟨Z1182,(R (R (R Z5157 u84 84) u107 107) u109 109),Z7808,Z1182⟩,⟨Z2204,(R Z5663 u107 107),Z2204,Z2204⟩,⟨(R u62 Z3191 62),(R Z6363 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4546 u38 38) u102 102),(R (R Z7191 u75 75) u80 80),(R u12 Z547 12)⟩,⟨Z1464,(R (R Z5263 u38 38) u102 102),Z1464,Z1464⟩,⟨Z2412,(R Z5759 u107 107),Z2412,Z2412⟩,⟨Z3469,Z6600,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z746 71),(R Z4929 u109 109),(R (R Z7401 u28 28) u80 80),(R u71 Z746 71)⟩,⟨(R Z1735 u38 38),Z5468,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2632,(R Z5864 u117 117),Z2632,Z2632⟩,⟨Z3658,(R (R Z6759 u68 68) u75 75),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3971 u127 127),Z6888,(R u1 Z44 1)⟩,⟨Z1079,(R (R (R Z5091 u38 38) u84 84) u102 102),Z7656,Z1079⟩,⟨(R u71 Z2021 71),(R (R Z5587 u38 38) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2951 121),(R (R Z6196 u28 28) u75 75),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,(R (R (R Z4378 u38 38) u93 93) u102 102),(R Z7069 u80 80),Z334⟩,⟨(R Z1229 u84 84),(R (R Z5177 u84 84) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u12 Z2252 12),Z5691,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z3233 u64 64),(R Z6412 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z606,(R Z4614 u107 107),(R Z7219 u75 75),Z606⟩,⟨Z1574,(R (R Z5288 u109 109) u117 117),Z1574,Z1574⟩,⟨Z2455,(R (R Z5785 u117 117) u127 127),Z2455,Z2455⟩,⟨Z3517,Z6672,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4975 u93 93) u117 117),(R (R Z7448 u28 28) u80 80),(R u1 Z823 1)⟩,⟨Z1782,Z5494,Z1782,Z1782⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z5984 u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3722,(R (R Z6787 u68 68) u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4123 u84 84),Z6923,(R u12 Z156 12)⟩,⟨Z1113,(R (R Z5113 u84 84) u93 93),Z7729,Z1113⟩,⟨(R u57 Z2086 57),Z5610,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,(R Z6256 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4419 u93 93) u127 127),Z7092,(R u1 Z396 1)⟩,⟨Z1341,(R Z5221 u127 127),Z1341,Z1341⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R (R Z5716 u38 38) u102 102) u127 127),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3341,Z6464,Z3341,Z3341⟩⟩,⟨⟨Z657,(R Z4671 u127 127),(R (R Z7254 u28 28) u75 75),Z657⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5419 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z5807 u107 107) u117 117),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3563,(R Z6719 u68 68),Z3563,Z3563⟩⟩,⟨⟨(R u26 Z875 26),(R (R (R Z5004 u38 38) u102 102) u109 109),(R Z7480 u80 80),(R u26 Z875 26)⟩,⟨Z1827,(R (R Z5523 u93 93) u107 107),Z1827,Z1827⟩,⟨Z2732,(R Z6018 u68 68),Z2732,Z2732⟩,⟨Z3776,(R Z6807 u68 68),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R (R Z6841 u28 28) u68 68),(R u1 Z15 1)⟩,⟨Z942,(R Z5029 u109 109),Z7548,Z942⟩,⟨Z1885,(R (R Z5547 u93 93) u117 117),Z1885,Z1885⟩,⟨(R Z2849 u56 56),(R Z6104 u75 75),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z294,(R Z4199 u93 93),Z6988,Z294⟩,⟨(R u7 Z1146 7),(R (R (R Z5141 u38 38) u84 84) u102 102),Z7769,(R u7 Z1146 7)⟩,⟨Z2175,(R Z5646 u127 127),Z2175,Z2175⟩,⟨(R u116 Z3105 116),(R Z6328 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4498 u117 117),Z7154,(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1391 u75 75),Z5248,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u62 Z2358 62),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3434,(R Z6544 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z705,(R (R (R Z4910 u38 38) u84 84) u102 102),(R Z7298 u80 80),Z705⟩,⟨(R u65 Z1692 65),(R Z5450 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z5839 u117 117),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3615,(R Z6745 u68 68),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R Z6864 u68 68),(R u65 Z32 65)⟩,⟨Z1032,(R Z5060 u84 84),Z7608,Z1032⟩,⟨(R u7 Z1992 7),(R (R Z5568 u93 93) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z6160,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4319,Z7054,(R u71 Z321 71)⟩,⟨Z1199,(R (R (R Z5161 u84 84) u107 107) u117 117),Z7823,Z1199⟩,⟨Z2210,(R Z5671 u127 127),Z2210,Z2210⟩,⟨(R u126 Z3199 126),Z6374,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u12 Z553 12),Z4562,(R (R Z7195 u75 75) u80 80),(R u12 Z553 12)⟩,⟨(R Z1472 u30 30),(R Z5268 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2418,(R Z5763 u109 109),Z2418,Z2418⟩,⟨Z3473,Z6620,Z3473,Z3473⟩⟩,⟨⟨(R u12 Z765 12),(R Z4933 u117 117),(R (R Z7413 u28 28) u80 80),(R u12 Z765 12)⟩,⟨(R Z1759 u102 102),(R Z5475 u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2637 u52 52),(R Z5958 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3690,(R (R Z6764 u68 68) u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4067 u93 93),Z6897,(R u65 Z68 65)⟩,⟨Z1092,(R Z5095 u84 84),(R Z7688 u28 28),Z1092⟩,⟨Z2030,Z5596,Z2030,Z2030⟩,⟨(R u121 Z2956 121),(R Z6208 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4387 u93 93) u107 107),(R Z7074 u80 80),(R u7 Z339 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5182 u84 84) u127 127),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2256,(R Z5698 u117 117),Z2256,Z2256⟩,⟨Z3318,Z6422,Z3318,Z3318⟩⟩,⟨⟨Z621,(R Z4621 u109 109),(R Z7227 u75 75),Z621⟩,⟨Z1584,Z5296,Z1584,Z1584⟩,⟨Z2461,(R (R Z5791 u107 107) u109 109),Z2461,Z2461⟩,⟨Z3524,Z6688,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z840 65),(R Z4982 u107 107),(R Z7457 u80 80),(R u65 Z840 65)⟩,⟨Z1791,(R (R Z5505 u117 117) u127 127),Z1791,Z1791⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z5992 u28 28) u68 68),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3739,(R (R Z6792 u68 68) u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4142 u84 84),Z6928,(R u12 Z161 12)⟩,⟨Z1119,(R Z5117 u84 84),(R Z7736 u28 28),Z1119⟩,⟨(R u121 Z2117 121),(R Z5619 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z6272,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4435 u107 107),Z7106,(R u1 Z404 1)⟩,⟨Z1358,(R (R Z5227 u93 93) u109 109),Z1358,Z1358⟩,⟨(R Z2294 u76 76),(R (R (R Z5720 u38 38) u102 102) u107 107),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3372,Z6480,Z3372,Z3372⟩⟩,⟨⟨(R Z675 u30 30),(R Z4690 u127 127),(R Z7267 u75 75),(R Z675 u30 30)⟩,⟨Z1643,(R Z5425 u93 93),Z1643,Z1643⟩,⟨Z2507,(R (R (R Z5813 u107 107) u117 117) u127 127),Z2507,Z2507⟩,⟨Z3569,(R Z6724 u68 68),Z3569,Z3569⟩⟩,⟨⟨(R u26 Z884 26),(R (R (R Z5008 u38 38) u102 102) u117 117),Z7494,(R u26 Z884 26)⟩,⟨Z1836,(R (R Z5528 u93 93) u117 117),Z1836,Z1836⟩,⟨Z2741,(R Z6036 u75 75),Z2741,Z2741⟩,⟨Z3783,(R Z6811 u68 68),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R (R Z6845 u28 28) u68 68),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R Z5035 u109 109) u127 127),Z7561,(R Z966 u84 84)⟩,⟨(R Z1895 u38 38),(R (R Z5553 u93 93) u107 107),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6114,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z298 u102 102),Z4215,(R Z7037 u75 75),(R Z298 u102 102)⟩,⟨(R u71 Z1161 71),(R (R (R Z5146 u38 38) u84 84) u102 102),Z7781,(R u71 Z1161 71)⟩,⟨Z2185,(R (R (R Z5654 u38 38) u102 102) u107 107),Z2185,Z2185⟩,⟨(R Z3120 u128 128),(R Z6348 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4518 u38 38) u102 102) u107 107),Z7167,(R Z491 u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5253,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R (R Z5745 u38 38) u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,(R Z6560 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z714 7),(R Z4914 u84 84),Z7316,(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5456 u38 38) u102 102) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2599 116),Z5845,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3620,(R (R Z6750 u68 68) u75 75),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R Z6874 u68 68),(R u1 Z36 1)⟩,⟨Z1047,(R Z5066 u84 84),Z7623,Z1047⟩,⟨(R u7 Z1997 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2943 57),(R (R Z6176 u75 75) u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4338 u109 109),(R Z7058 u28 28),(R u71 Z326 71)⟩,⟨(R Z1207 u56 56),(R (R Z5166 u84 84) u109 109),Z7837,(R Z1207 u56 56)⟩,⟨Z2244,(R (R Z5676 u107 107) u117 117),Z2244,Z2244⟩,⟨(R u126 Z3207 126),Z6384,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4587 u127 127),(R (R Z7201 u75 75) u80 80),(R u12 Z561 12)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5278 u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2427,Z5768,Z2427,Z2427⟩,⟨Z3498,Z6636,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z4955 u38 38) u102 102),(R (R Z7424 u28 28) u80 80),(R u12 Z775 12)⟩,⟨(R Z1763 u102 102),(R Z5481 u109 109),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2645 116),(R (R Z5964 u68 68) u75 75),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3707,(R Z6775 u68 68),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z88,Z4083,(R Z6906 u75 75),Z88⟩,⟨(R Z1101 u30 30),(R (R Z5101 u84 84) u127 127),(R Z7696 u28 28),(R Z1101 u30 30)⟩,⟨(R Z2055 u56 56),(R (R (R Z5600 u38 38) u102 102) u109 109),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2960 121),(R Z6220 u75 75),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4402 u93 93),(R Z7079 u80 80),(R u7 Z343 7)⟩,⟨(R u57 Z1254 57),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u12 Z2260 12),(R Z5707 u127 127),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3322,Z6434,Z3322,Z3322⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4634 u109 109) u117 117),(R Z7244 u75 75),(R Z646 u93 93)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5301,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2477 u64 64),(R Z5796 u107 107),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3530,Z6700,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z849 65),Z4992,(R Z7465 u80 80),(R u65 Z849 65)⟩,⟨(R Z1816 u107 107),(R (R Z5513 u93 93) u109 109),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u116 Z2706 116),(R Z6000 u68 68),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3756,(R (R Z6796 u28 28) u68 68),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4151 u84 84),(R Z6933 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,(R Z5122 u84 84),(R Z7743 u28 28),Z1125⟩,⟨Z2143,(R Z5626 u109 109),Z2143,Z2143⟩,⟨(R u57 Z3032 57),Z6292,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4446,Z7124,(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R (R Z5234 u93 93) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2304,(R (R (R Z5725 u38 38) u102 102) u109 109),Z2304,Z2304⟩,⟨Z3378,Z6500,Z3378,Z3378⟩⟩,⟨⟨Z683,(R Z4707 u127 127),(R Z7273 u75 75),Z683⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5430 u93 93) u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u57 Z2518 57),(R (R Z5819 u109 109) u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,(R Z6732 u68 68),Z3575,Z3575⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5013 u109 109),(R Z7512 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨Z1845,(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),Z1845,Z1845⟩,⟨(R u62 Z2781 62),Z6052,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3789,(R Z6818 u68 68),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R Z6852 u68 68),(R u65 Z23 65)⟩,⟨Z971,(R Z5043 u117 117),Z7584,Z971⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5559 u93 93) u109 109),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6128,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4223 u109 109),(R Z7042 u75 75),(R u7 Z310 7)⟩,⟨(R u71 Z1171 71),(R Z5150 u84 84),Z7793,(R u71 Z1171 71)⟩,⟨Z2194,(R (R Z5658 u38 38) u102 102),Z2194,Z2194⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6356,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4531 u38 38) u102 102),(R Z7181 u75 75),(R u12 Z499 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5259 u38 38) u102 102) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2402,(R (R (R Z5752 u38 38) u102 102) u127 127),Z2402,Z2402⟩,⟨Z3452,Z6584,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4920 u84 84) u127 127),Z7366,(R u7 Z722 7)⟩,⟨Z1706,(R (R Z5462 u38 38) u102 102),Z1706,Z1706⟩,⟨Z2613,(R Z5852 u127 127),Z2613,Z2613⟩,⟨Z3645,(R (R Z6755 u68 68) u75 75),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3899,(R Z6882 u68 68),(R u1 Z40 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5072 u84 84) u127 127),Z7639,(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2013 71),(R (R Z5580 u93 93) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),(R Z6184 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4366 u127 127),Z7063,(R u71 Z330 71)⟩,⟨Z1222,(R Z5172 u84 84),Z1222,Z1222⟩,⟨Z2248,(R Z5682 u109 109),Z2248,Z2248⟩,⟨Z3229,Z6400,Z3229,Z3229⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4599 u107 107),(R (R Z7205 u28 28) u75 75),(R (R u12 Z571 12) u28 28)⟩,⟨Z1560,(R (R Z5284 u107 107) u127 127),Z1560,Z1560⟩,⟨(R (R Z2451 u109 109) u127 127),Z5777,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3505,Z6652,Z3505,Z3505⟩⟩,⟨⟨Z782,(R (R Z4970 u93 93) u107 107),(R Z7440 u80 80),Z782⟩,⟨Z1768,Z5488,Z1768,Z1768⟩,⟨Z2655,(R Z5974 u68 68),Z2655,Z2655⟩,⟨Z3713,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4102,Z6918,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1106,(R (R (R Z5107 u84 84) u93 93) u109 109),Z7713,Z1106⟩,⟨(R u120 Z2075 120),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2964 121),Z6240,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4408 u93 93) u117 117),Z7088,(R u71 Z370 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5213 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2280,(R (R Z5711 u38 38) u102 102),Z2280,Z2280⟩,⟨Z3328,Z6448,Z3328,Z3328⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4647 u109 109) u127 127),(R (R Z7249 u28 28) u75 75),(R (R Z651 u93 93) u109 109)⟩,⟨Z1614,(R Z5308 u117 117),Z1614,Z1614⟩,⟨Z2482,(R Z5802 u107 107),Z2482,Z2482⟩,⟨Z3546,(R Z6715 u68 68),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z856 65),Z5000,(R Z7471 u80 80),(R u65 Z856 65)⟩,⟨Z1820,(R Z5519 u93 93),Z1820,Z1820⟩,⟨Z2722,(R Z6010 u68 68),Z2722,Z2722⟩,⟨Z3762,(R Z6801 u68 68),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4163 u84 84),(R Z6939 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R (R Z5130 u84 84) u109 109),(R Z7749 u28 28),Z1129⟩,⟨(R Z2160 u58 58),(R (R Z5631 u109 109) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3048 121),(R Z6304 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,(R Z4467 u127 127),(R Z7132 u28 28),Z440⟩,⟨Z1372,(R Z5239 u109 109),Z1372,Z1372⟩,⟨Z2316,(R (R (R Z5730 u38 38) u102 102) u109 109),Z2316,Z2316⟩,⟨Z3385,Z6512,Z3385,Z3385⟩⟩,⟨⟨Z687,(R (R Z4719 u117 117) u127 127),(R Z7279 u75 75),Z687⟩,⟨(R u1 Z1666 1),Z5438,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),(R (R Z5827 u109 109) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,(R Z6737 u68 68),Z3593,Z3593⟩⟩,⟨⟨(R Z915 u90 90),Z5019,(R Z7522 u28 28),(R Z915 u90 90)⟩,⟨(R u116 Z1850 116),(R (R (R Z5537 u38 38) u93 93) u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u126 Z2816 126),Z6072,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3809,(R Z6825 u68 68),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R Z6835 u68 68),(R u1 Z6 1)⟩,⟨Z926,(R (R Z5025 u107 107) u117 117),(R Z7530 u28 28),Z926⟩,⟨(R u116 Z1861 116),(R (R Z5543 u93 93) u109 109),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2840,Z6100,Z2840,Z2840⟩⟩,⟨⟨(R Z270 u38 38),(R Z4184 u84 84),Z6978,(R Z270 u38 38)⟩,⟨(R u7 Z1141 7),(R (R (R Z5138 u38 38) u84 84) u102 102),(R Z7759 u28 28),(R u7 Z1141 7)⟩,⟨Z2169,(R Z5642 u127 127),Z2169,Z2169⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6320 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),Z4486,Z7147,(R u26 Z459 26)⟩,⟨(R Z1388 u75 75),Z5245,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2348,(R (R Z5736 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3427,Z6524,Z3427,Z3427⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4907 u84 84) u93 93),(R Z7293 u80 80),(R Z701 u80 80)⟩,⟨(R u1 Z1677 1),(R Z5446 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2582 u52 52) u58 58),(R (R (R Z5834 u109 109) u117 117) u127 127),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3611,(R Z6742 u68 68),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R Z6859 u68 68),(R u65 Z29 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5056 u127 127),Z7601,(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1986 7),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6144,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4251 u127 127),(R Z7048 u75 75),(R u7 Z317 7)⟩,⟨Z1187,(R (R Z5158 u84 84) u107 107),Z7812,Z1187⟩,⟨Z2206,Z5665,Z2206,Z2206⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6366,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4547 u38 38) u102 102),(R (R (R Z7192 u28 28) u75 75) u80 80),(R u12 Z548 12)⟩,⟨(R Z1469 u30 30),(R (R (R Z5264 u38 38) u102 102) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2413,(R (R Z5760 u107 107) u127 127),Z2413,Z2413⟩,⟨Z3470,Z6602,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z751 71),Z4930,(R Z7404 u80 80),(R u71 Z751 71)⟩,⟨Z1746,(R Z5472 u127 127),Z1746,Z1746⟩,⟨Z2633,(R Z5868 u127 127),Z2633,Z2633⟩,⟨Z3663,(R (R Z6760 u68 68) u75 75),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4050 u84 84),(R Z6891 u28 28),(R u1 Z45 1)⟩,⟨Z1082,(R Z5092 u84 84),Z7672,Z1082⟩,⟨(R u71 Z2022 71),Z5588,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),(R Z6200 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4379 u38 38) u93 93) u102 102),(R Z7071 u80 80),(R u7 Z335 7)⟩,⟨Z1235,(R Z5178 u84 84),Z1235,Z1235⟩,⟨Z2253,(R Z5692 u127 127),Z2253,Z2253⟩,⟨(R Z3234 u64 64),Z6416,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z609,(R Z4616 u107 107),(R Z7220 u75 75),Z609⟩,⟨Z1577,(R (R Z5291 u109 109) u127 127),Z1577,Z1577⟩,⟨Z2456,(R Z5788 u127 127),Z2456,Z2456⟩,⟨Z3519,Z6674,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z825 1),(R Z4977 u93 93),(R (R Z7449 u28 28) u80 80),(R u1 Z825 1)⟩,⟨Z1787,(R Z5498 u127 127),Z1787,Z1787⟩,⟨(R u116 Z2694 116),(R Z5986 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3733,(R (R Z6788 u68 68) u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4135 u84 84) u93 93),Z6924,(R u12 Z158 12)⟩,⟨Z1114,(R (R (R Z5114 u84 84) u93 93) u127 127),(R Z7733 u28 28),Z1114⟩,⟨(R u57 Z2089 57),Z5615,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3019 57),Z6260,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4422,Z7096,(R u1 Z398 1)⟩,⟨Z1352,(R Z5222 u93 93),Z1352,Z1352⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R (R (R Z5717 u38 38) u102 102) u107 107) u109 109),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3351,Z6468,Z3351,Z3351⟩⟩,⟨⟨Z663,Z4674,(R (R Z7256 u28 28) u75 75),Z663⟩,⟨Z1633,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1633,Z1633⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z5809 u107 107),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3564,(R Z6720 u68 68),Z3564,Z3564⟩⟩,⟨⟨Z877,(R (R Z5005 u38 38) u102 102),(R Z7483 u80 80),Z877⟩,⟨Z1829,(R (R Z5524 u93 93) u109 109),Z1829,Z1829⟩,⟨Z2735,(R Z6020 u68 68),Z2735,Z2735⟩,⟨Z3778,(R (R Z6808 u28 28) u68 68),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R (R Z6842 u28 28) u68 68),(R u1 Z16 1)⟩,⟨Z943,(R Z5030 u109 109),Z7549,Z943⟩,⟨Z1888,(R Z5549 u93 93),Z1888,Z1888⟩,⟨(R Z2850 u56 56),Z6108,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z295 u102 102),Z4203,(R Z6994 u28 28),(R Z295 u102 102)⟩,⟨(R u7 Z1148 7),(R (R (R Z5142 u38 38) u84 84) u102 102),Z7772,(R u7 Z1148 7)⟩,⟨Z2177,(R Z5648 u117 117),Z2177,Z2177⟩,⟨(R u116 Z3106 116),(R Z6332 u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z488 u76 76),Z4506,Z7155,(R Z488 u76 76)⟩,⟨(R Z1392 u75 75),(R Z5249 u107 107),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u62 Z2360 62),(R (R Z5741 u38 38) u102 102),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3437,(R Z6548 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z707 7),(R Z4911 u84 84),(R Z7299 u80 80),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R Z5453 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2589 116),Z5841,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3616,(R Z6747 u68 68),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R Z6865 u68 68),(R u65 Z33 65)⟩,⟨Z1038,(R (R (R Z5062 u38 38) u84 84) u102 102),Z7613,Z1038⟩,⟨(R u7 Z1993 7),(R Z5570 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z6168,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4322,Z7055,(R u71 Z322 71)⟩,⟨Z1203,(R (R Z5163 u84 84) u107 107),Z7824,Z1203⟩,⟨Z2212,(R (R Z5672 u107 107) u109 109),Z2212,Z2212⟩,⟨(R u126 Z3204 126),Z6376,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z555 12),Z4570,(R (R Z7197 u75 75) u80 80),(R u12 Z555 12)⟩,⟨(R u126 Z1541 126),(R Z5269 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2423,(R (R Z5764 u109 109) u117 117),Z2423,Z2423⟩,⟨Z3475,Z6628,Z3475,Z3475⟩⟩,⟨⟨(R u12 Z770 12),Z4935,(R Z7416 u80 80),(R u12 Z770 12)⟩,⟨(R Z1760 u102 102),(R Z5476 u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2638 u52 52),(R Z5959 u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3691,(R (R Z6769 u28 28) u68 68),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4074,(R (R Z6902 u75 75) u80 80),(R u65 Z69 65)⟩,⟨Z1095,(R Z5096 u84 84),(R Z7689 u28 28),Z1095⟩,⟨(R Z2052 u38 38),(R Z5597 u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2957 121),(R Z6212 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4391 u93 93) u109 109),(R Z7075 u80 80),(R u7 Z340 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5183 u84 84) u117 117),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u12 Z2257 12),Z5700,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3319,Z6424,Z3319,Z3319⟩⟩,⟨⟨Z623,(R Z4623 u109 109),(R Z7234 u75 75),Z623⟩,⟨Z1585,(R Z5297 u127 127),Z1585,Z1585⟩,⟨Z2463,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2463,Z2463⟩,⟨Z3525,Z6690,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z843 65),Z4986,(R Z7461 u80 80),(R u65 Z843 65)⟩,⟨(R Z1813 u107 107),(R Z5508 u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u116 Z2700 116),(R Z5994 u68 68),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3741,(R Z6793 u68 68),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4146 u38 38) u84 84) u102 102),Z6929,Z164⟩,⟨Z1121,(R (R Z5119 u84 84) u109 109),(R Z7737 u28 28),Z1121⟩,⟨(R u121 Z2119 121),(R Z5623 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),Z6276,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4439 u109 109),Z7107,(R u1 Z405 1)⟩,⟨Z1360,(R Z5230 u93 93),Z1360,Z1360⟩,⟨Z2297,(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),Z2297,Z2297⟩,⟨Z3373,Z6484,Z3373,Z3373⟩⟩,⟨⟨(R Z676 u30 30),Z4702,(R Z7268 u75 75),(R Z676 u30 30)⟩,⟨(R Z1654 u128 128),(R Z5426 u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2509 57),(R (R Z5816 u107 107) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,(R Z6725 u68 68),Z3570,Z3570⟩⟩,⟨⟨Z887,(R (R Z5010 u38 38) u102 102),Z7497,Z887⟩,⟨(R Z1842 u52 52),(R Z5530 u93 93),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2744,Z6040,Z2744,Z2744⟩,⟨Z3784,(R Z6813 u68 68),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R (R Z6847 u28 28) u68 68),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),Z5036,Z7563,(R Z967 u84 84)⟩,⟨Z1897,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1897,Z1897⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6116,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4218 u107 107),(R (R Z7038 u75 75) u80 80),(R u7 Z303 7)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5147 u38 38) u84 84) u102 102) u127 127),Z7783,(R u71 Z1163 71)⟩,⟨Z2186,(R (R (R Z5655 u38 38) u102 102) u109 109),Z2186,Z2186⟩,⟨Z3124,Z6350,Z3124,Z3124⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4519 u38 38) u102 102) u107 107),Z7169,(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5256,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2390 126),(R (R (R Z5746 u38 38) u102 102) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,Z6572,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),(R Z4915 u84 84),(R Z7354 u28 28),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R Z5457 u38 38) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2602 116),(R Z5846 u127 127),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3635,(R (R Z6751 u68 68) u75 75),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R Z6875 u68 68),(R u1 Z37 1)⟩,⟨Z1049,(R Z5068 u84 84),Z7627,Z1049⟩,⟨(R u71 Z2007 71),(R (R Z5576 u93 93) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2944 57),(R Z6178 u75 75),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4350,Z7059,(R u71 Z327 71)⟩,⟨(R Z1208 u56 56),(R (R Z5167 u84 84) u109 109),Z7839,(R Z1208 u56 56)⟩,⟨Z2245,(R Z5678 u107 107),Z2245,Z2245⟩,⟨(R u126 Z3208 126),Z6386,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4590 u107 107) u109 109),(R Z7202 u75 75),(R u12 Z564 12)⟩,⟨Z1553,(R Z5279 u107 107),Z1553,Z1553⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z5772,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3500,Z6638,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z776 12),(R Z4957 u107 107),(R Z7427 u80 80),(R u12 Z776 12)⟩,⟨(R Z1764 u102 102),(R Z5482 u109 109),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u116 Z2646 116),(R Z5968 u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3708,(R (R Z6779 u68 68) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4086 u107 107),(R Z6909 u75 75),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R Z5102 u84 84) u93 93),Z7701,Z1103⟩,⟨(R u120 Z2062 120),(R (R Z5601 u38 38) u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2961 121),(R Z6224 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4404 u93 93),Z7082,(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R (R Z5192 u84 84) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2261 12),(R (R (R Z5708 u38 38) u102 102) u107 107),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3323,Z6436,Z3323,Z3323⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4636 u109 109) u117 117),(R Z7245 u75 75),(R Z647 u109 109)⟩,⟨(R Z1604 u127 127),(R Z5302 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2479 u64 64),(R (R Z5798 u107 107) u117 117),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3531,Z6708,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z851 65),(R Z4993 u107 107),(R Z7468 u80 80),(R u65 Z851 65)⟩,⟨(R Z1817 u107 107),(R Z5515 u93 93),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6002 u68 68),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3758,(R Z6797 u68 68),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4154 u84 84) u107 107),(R (R Z6936 u28 28) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,(R (R Z5123 u84 84) u117 117),(R Z7744 u28 28),Z1126⟩,⟨Z2147,(R Z5627 u109 109),Z2147,Z2147⟩,⟨(R u57 Z3033 57),(R Z6294 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4450,(R Z7128 u28 28),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R (R Z5236 u38 38) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2306,(R (R (R Z5726 u38 38) u102 102) u109 109),Z2306,Z2306⟩,⟨Z3380,Z6502,Z3380,Z3380⟩⟩,⟨⟨Z684,(R Z4714 u117 117),(R Z7274 u75 75),Z684⟩,⟨(R (R Z1658 u80 80) u128 128),Z5431,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 Z2535 121),(R Z5821 u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,(R (R Z6733 u68 68) u80 80),Z3579,Z3579⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5015,Z7515,(R (R Z912 u84 84) u90 90)⟩,⟨Z1846,(R (R (R (R Z5534 u38 38) u93 93) u102 102) u109 109),Z1846,Z1846⟩,⟨(R u62 Z2790 62),Z6056,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3801,(R (R Z6819 u28 28) u68 68),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R Z6853 u68 68),(R u65 Z25 65)⟩,⟨Z973,(R Z5046 u127 127),(R Z7588 u28 28),Z973⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5560 u93 93) u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u120 Z2914 120),(R Z6130 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4224 u109 109),(R (R Z7043 u28 28) u75 75),(R u7 Z311 7)⟩,⟨(R u71 Z1172 71),(R Z5151 u84 84),Z7798,(R u71 Z1172 71)⟩,⟨Z2196,(R (R (R Z5659 u38 38) u102 102) u117 117),Z2196,Z2196⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6358,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4534 u38 38) u102 102),(R Z7184 u75 75),(R u12 Z500 12)⟩,⟨Z1458,(R (R (R Z5260 u38 38) u102 102) u109 109),Z1458,Z1458⟩,⟨Z2403,(R (R Z5753 u107 107) u109 109),Z2403,Z2403⟩,⟨Z3454,Z6586,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z723 7),Z4925,Z7379,(R u7 Z723 7)⟩,⟨Z1712,(R (R (R Z5463 u38 38) u102 102) u127 127),Z1712,Z1712⟩,⟨Z2625,(R Z5856 u127 127),Z2625,Z2625⟩,⟨Z3649,(R (R Z6756 u68 68) u75 75),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3903 u84 84),(R Z6884 u75 75),(R u1 Z41 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5088 u84 84) u93 93),(R Z7643 u28 28),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2016 71),(R (R Z5582 u93 93) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6188 u75 75),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4371 u93 93),Z7064,(R u71 Z331 71)⟩,⟨(R u120 Z1223 120),(R Z5173 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u12 Z2249 12),(R (R Z5683 u109 109) u117 117),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3230,Z6404,Z3230,Z3230⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4602 u107 107),(R Z7211 u75 75),(R (R u12 Z572 12) u28 28)⟩,⟨Z1564,(R Z5285 u109 109),Z1564,Z1564⟩,⟨(R (R Z2452 u107 107) u127 127),Z5781,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3506,Z6656,Z3506,Z3506⟩⟩,⟨⟨Z811,(R (R Z4971 u93 93) u109 109),(R (R Z7444 u28 28) u80 80),Z811⟩,⟨Z1771,Z5489,Z1771,Z1771⟩,⟨Z2658,(R Z5976 u68 68),Z2658,Z2658⟩,⟨Z3715,(R (R Z6784 u68 68) u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4119 u127 127),Z6919,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1107,(R (R Z5109 u84 84) u93 93),Z7714,Z1107⟩,⟨(R u120 Z2076 120),(R (R Z5606 u38 38) u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6244,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4414 u93 93),Z7089,(R (R Z386 u68 68) u80 80)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5216,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2282,(R (R Z5712 u38 38) u102 102),Z2282,Z2282⟩,⟨Z3333,Z6452,Z3333,Z3333⟩⟩,⟨⟨Z652,(R (R Z4648 u109 109) u127 127),(R (R Z7250 u28 28) u75 75),Z652⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5309 u117 117) u127 127),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2485,(R (R Z5803 u107 107) u117 117),Z2485,Z2485⟩,⟨Z3547,(R (R Z6716 u68 68) u80 80),Z3547,Z3547⟩⟩,⟨⟨Z859,(R Z5001 u127 127),(R Z7473 u80 80),Z859⟩,⟨Z1822,(R (R Z5520 u93 93) u127 127),Z1822,Z1822⟩,⟨Z2723,(R Z6012 u68 68),Z2723,Z2723⟩,⟨Z3763,(R Z6802 u68 68),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4167 u84 84),(R Z6942 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5133 u84 84),(R Z7750 u28 28),(R u7 Z1132 7)⟩,⟨(R Z2161 u58 58),Z5632,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z3059 121),(R Z6308 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4470 u38 38) u102 102),(R Z7133 u28 28),(R u26 Z446 26)⟩,⟨Z1374,Z5240,Z1374,Z1374⟩,⟨Z2318,(R (R (R (R Z5731 u38 38) u102 102) u109 109) u127 127),Z2318,Z2318⟩,⟨Z3386,Z6514,Z3386,Z3386⟩⟩,⟨⟨Z695,(R Z4730 u127 127),(R Z7283 u75 75),Z695⟩,⟨(R u1 Z1668 1),(R Z5439 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2548 121),(R (R Z5828 u109 109) u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,(R (R Z6738 u28 28) u68 68),Z3595,Z3595⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5020 u127 127),(R Z7523 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 Z1852 116),(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2825,Z6076,Z2825,Z2825⟩,⟨Z3823,(R (R Z6829 u28 28) u68 68),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R (R Z6839 u28 28) u68 68),(R u1 Z7 1)⟩,⟨Z938,(R Z5027 u107 107),Z7535,Z938⟩,⟨(R Z1866 u68 68),(R Z5544 u93 93),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2842,(R Z6102 u75 75),Z2842,Z2842⟩⟩,⟨⟨Z287,(R (R Z4186 u84 84) u127 127),Z6979,Z287⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R Z7763 u28 28),(R u7 Z1143 7)⟩,⟨Z2171,(R Z5643 u117 117),Z2171,Z2171⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6322 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z473,Z4490,Z7148,Z473⟩,⟨Z1389,(R Z5246 u127 127),Z1389,Z1389⟩,⟨(R u62 Z2351 62),(R (R (R Z5737 u38 38) u102 102) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3430,Z6532,Z3430,Z3430⟩⟩,⟨⟨(R Z702 u80 80),(R Z4908 u84 84),(R Z7294 u80 80),(R Z702 u80 80)⟩,⟨(R u1 Z1678 1),Z5448,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z5837 u109 109) u127 127),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3613,(R Z6743 u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R Z6860 u68 68),(R u65 Z30 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5058 u84 84),Z7605,(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1987 7),(R Z5566 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6148,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4315 u93 93),(R Z7049 u75 75),(R u71 Z319 71)⟩,⟨Z1193,(R (R Z5159 u84 84) u107 107),Z7814,Z1193⟩,⟨Z2207,(R Z5668 u117 117),Z2207,Z2207⟩,⟨(R u126 Z3197 126),Z6368,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z550 12),(R (R (R Z4550 u38 38) u102 102) u127 127),(R (R Z7193 u75 75) u80 80),(R u12 Z550 12)⟩,⟨(R Z1470 u30 30),(R (R Z5266 u38 38) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2415,(R Z5761 u109 109),Z2415,Z2415⟩,⟨Z3471,Z6610,Z3471,Z3471⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z4931,(R Z7407 u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1752,(R (R Z5473 u107 107) u109 109),Z1752,Z1752⟩,⟨(R Z2634 u52 52),(R (R Z5871 u117 117) u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3668,(R (R Z6761 u68 68) u75 75),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4054,Z6892,(R u65 Z66 65)⟩,⟨Z1088,(R (R Z5093 u84 84) u107 107),Z7682,Z1088⟩,⟨(R u71 Z2023 71),(R Z5589 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2954 121),(R Z6202 u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4383 u93 93),(R (R Z7072 u28 28) u80 80),(R u7 Z336 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5179 u84 84) u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2254,Z5693,Z2254,Z2254⟩,⟨(R Z3235 u64 64),Z6418,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z615,(R (R Z4618 u107 107) u127 127),(R Z7223 u75 75),Z615⟩,⟨Z1578,Z5292,Z1578,Z1578⟩,⟨Z2458,(R (R Z5789 u107 107) u109 109),Z2458,Z2458⟩,⟨Z3521,Z6678,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4978 u93 93) u127 127),(R (R Z7450 u28 28) u80 80),(R u1 Z827 1)⟩,⟨Z1788,(R Z5502 u127 127),Z1788,Z1788⟩,⟨(R u116 Z2695 116),(R Z5988 u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3735,(R (R Z6789 u68 68) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4138 u84 84),Z6925,(R u12 Z159 12)⟩,⟨Z1116,(R Z5115 u84 84),(R Z7734 u28 28),Z1116⟩,⟨(R u57 Z2095 57),(R (R Z5617 u107 107) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),Z6264,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4427 u38 38) u102 102),Z7102,(R u1 Z401 1)⟩,⟨Z1353,(R Z5223 u93 93),Z1353,Z1353⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R (R Z5718 u38 38) u102 102) u107 107),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3353,Z6472,Z3353,Z3353⟩⟩,⟨⟨Z667,Z4686,(R Z7261 u75 75),Z667⟩,⟨Z1634,(R (R Z5422 u93 93) u107 107),Z1634,Z1634⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z5810 u107 107) u127 127),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3566,(R (R Z6721 u28 28) u68 68),Z3566,Z3566⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z5006 u38 38) u102 102),(R Z7485 u80 80),(R u26 Z879 26)⟩,⟨Z1831,(R Z5525 u93 93),Z1831,Z1831⟩,⟨Z2738,(R Z6028 u68 68),Z2738,Z2738⟩,⟨Z3780,(R Z6809 u68 68),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R (R Z6843 u28 28) u68 68),(R u1 Z17 1)⟩,⟨Z958,(R Z5031 u109 109),Z7553,Z958⟩,⟨(R Z1893 u38 38),(R (R (R Z5551 u93 93) u107 107) u109 109),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 Z2857 120),(R Z6110 u80 80),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z296 u102 102),Z4206,(R Z6997 u28 28),(R Z296 u102 102)⟩,⟨(R u7 Z1149 7),(R (R (R Z5143 u38 38) u84 84) u102 102),Z7778,(R u7 Z1149 7)⟩,⟨Z2180,(R (R Z5649 u117 117) u127 127),Z2180,Z2180⟩,⟨Z3107,(R Z6336 u80 80),Z3107,Z3107⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4508,Z7159,(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1393 u75 75),(R Z5250 u109 109),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u62 Z2364 62),(R (R (R Z5742 u38 38) u102 102) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3441,(R Z6552 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4912 u84 84) u107 107),(R Z7300 u80 80),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R (R Z5454 u38 38) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2590 116),(R Z5842 u127 127),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3618,(R (R Z6748 u68 68) u75 75),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R Z6866 u68 68),(R u65 Z34 65)⟩,⟨Z1044,(R (R Z5064 u84 84) u107 107),Z7614,Z1044⟩,⟨(R u7 Z1995 7),(R (R Z5571 u93 93) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),(R Z6172 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4330,Z7056,(R u71 Z324 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5164 u84 84) u107 107) u127 127),Z7827,(R Z1205 u56 56)⟩,⟨Z2242,(R Z5673 u107 107),Z2242,Z2242⟩,⟨(R u126 Z3205 126),Z6380,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z557 12),Z4582,(R (R Z7198 u75 75) u80 80),(R u12 Z557 12)⟩,⟨(R u126 Z1542 126),Z5275,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2425,(R Z5766 u109 109),Z2425,Z2425⟩,⟨Z3491,Z6632,Z3491,Z3491⟩⟩,⟨⟨(R u12 Z771 12),(R Z4936 u127 127),(R Z7419 u80 80),(R u12 Z771 12)⟩,⟨(R Z1761 u102 102),(R (R Z5477 u107 107) u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2642 116),(R Z5960 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3696,(R Z6771 u68 68),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4079 u38 38) u102 102),(R Z6903 u75 75),(R u65 Z70 65)⟩,⟨(R Z1097 u30 30),(R Z5097 u84 84),(R Z7690 u28 28),(R Z1097 u30 30)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5598 u38 38) u102 102),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2958 121),(R Z6216 u75 75),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4392 u93 93) u109 109),(R Z7077 u80 80),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),(R (R Z5186 u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2258 12),(R Z5703 u117 117),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3320,Z6428,Z3320,Z3320⟩⟩,⟨⟨Z625,(R Z4624 u109 109),(R (R Z7238 u28 28) u75 75),Z625⟩,⟨(R (R Z1601 u93 93) u127 127),Z5298,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2472,(R (R Z5794 u107 107) u109 109),Z2472,Z2472⟩,⟨Z3527,Z6692,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z845 65),Z4989,(R Z7463 u80 80),(R u65 Z845 65)⟩,⟨Z1814,(R Z5509 u93 93),Z1814,Z1814⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z5996 u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3750,(R Z6794 u68 68),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4147 u38 38) u84 84) u102 102),Z6931,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,(R Z5120 u84 84),(R Z7741 u28 28),Z1123⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5624 u107 107) u127 127),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u57 Z3030 57),Z6280,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4440 u109 109),Z7114,(R u65 Z418 65)⟩,⟨Z1361,(R (R Z5231 u93 93) u117 117),Z1361,Z1361⟩,⟨Z2300,(R (R (R Z5723 u38 38) u102 102) u107 107),Z2300,Z2300⟩,⟨Z3375,Z6492,Z3375,Z3375⟩⟩,⟨⟨(R Z677 u30 30),Z4704,(R Z7269 u75 75),(R Z677 u30 30)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5427 u93 93) u117 117),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 Z2512 57),(R Z5817 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,(R Z6726 u68 68),Z3572,Z3572⟩⟩,⟨⟨Z897,(R (R (R Z5011 u38 38) u102 102) u127 127),Z7498,Z897⟩,⟨(R Z1843 u52 52),(R (R Z5531 u93 93) u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2772,(R Z6044 u80 80),Z2772,Z2772⟩,⟨Z3786,(R Z6814 u68 68),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R Z6848 u68 68),(R u65 Z21 65)⟩,⟨(R Z968 u84 84),Z5037,(R Z7578 u28 28),(R Z968 u84 84)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5557 u93 93) u107 107),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u120 Z2907 120),Z6120,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4219 u107 107),(R Z7039 u75 75),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R (R Z5148 u84 84) u107 107),Z7787,(R u71 Z1167 71)⟩,⟨Z2187,(R (R Z5656 u38 38) u102 102),Z2187,Z2187⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6352,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u12 Z496 12),(R (R (R Z4523 u38 38) u102 102) u109 109),(R (R Z7173 u75 75) u80 80),(R u12 Z496 12)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5257 u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2393 126),(R (R (R Z5748 u38 38) u102 102) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,Z6576,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4917 u84 84) u117 117),(R Z7355 u28 28),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R (R Z5458 u38 38) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2605,(R Z5848 u117 117),Z2605,Z2605⟩,⟨Z3642,(R (R Z6753 u68 68) u75 75),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R Z6878 u68 68),(R u1 Z38 1)⟩,⟨(R Z1072 u117 117),(R (R Z5069 u84 84) u117 117),(R Z7633 u28 28),(R Z1072 u117 117)⟩,⟨(R u71 Z2010 71),(R (R Z5577 u93 93) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),(R Z6180 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4354 u117 117),Z7060,(R u71 Z328 71)⟩,⟨(R u120 Z1212 120),(R (R (R Z5168 u84 84) u109 109) u117 117),Z7843,(R u120 Z1212 120)⟩,⟨(R u12 Z2246 12),(R (R Z5679 u107 107) u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 Z3209 126),Z6390,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4594 u107 107),(R Z7203 u75 75),(R (R u12 Z569 12) u28 28)⟩,⟨Z1554,(R Z5280 u107 107),Z1554,Z1554⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z5773 u127 127),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3501,Z6642,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z777 12),(R Z4958 u109 109),(R Z7430 u80 80),(R u12 Z777 12)⟩,⟨Z1765,(R (R Z5484 u109 109) u117 117),Z1765,Z1765⟩,⟨(R u116 Z2647 116),(R (R Z5970 u68 68) u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3710,(R (R Z6780 u68 68) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4092 u109 109),(R Z6911 u75 75),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1104,(R (R Z5103 u84 84) u93 93),Z7705,Z1104⟩,⟨(R u120 Z2064 120),(R (R Z5602 u38 38) u102 102),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2962 121),(R Z6232 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4405 u93 93) u117 117),Z7084,(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),Z5210,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2262 12),(R (R (R Z5709 u38 38) u102 102) u109 109),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3325,Z6438,Z3325,Z3325⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4643 u109 109),(R Z7247 u75 75),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5305,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2480 u64 64),(R Z5800 u107 107),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3534,(R Z6713 u68 68),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z853 65),(R Z4994 u109 109),(R Z7469 u80 80),(R u65 Z853 65)⟩,⟨Z1818,(R Z5516 u93 93),Z1818,Z1818⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6004 u68 68),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3759,(R Z6798 u68 68),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4155 u84 84) u107 107),(R Z6937 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1127,(R (R Z5126 u84 84) u127 127),(R Z7745 u28 28),Z1127⟩,⟨(R Z2157 u58 58),(R (R Z5628 u109 109) u117 117),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u57 Z3034 57),(R Z6296 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4462,(R Z7129 u28 28),(R u65 Z431 65)⟩,⟨Z1368,Z5237,Z1368,Z1368⟩,⟨Z2310,(R (R (R Z5727 u38 38) u102 102) u109 109),Z2310,Z2310⟩,⟨Z3382,Z6506,Z3382,Z3382⟩⟩,⟨⟨Z685,(R Z4715 u117 117),(R Z7275 u75 75),Z685⟩,⟨Z1659,(R Z5435 u109 109),Z1659,Z1659⟩,⟨(R u121 Z2541 121),(R (R Z5822 u109 109) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,(R Z6734 u68 68),Z3589,Z3589⟩⟩,⟨⟨(R Z913 u84 84),Z5016,Z7517,(R Z913 u84 84)⟩,⟨(R u116 Z1847 116),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6060,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3803,(R Z6821 u68 68),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R Z6856 u68 68),(R u65 Z26 65)⟩,⟨Z976,(R Z5050 u127 127),(R Z7590 u28 28),Z976⟩,⟨Z1977,(R (R Z5561 u93 93) u109 109),Z1977,Z1977⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6132 u28 28),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4226,(R Z7044 u75 75),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R Z5155 u84 84),Z7799,(R u71 Z1174 71)⟩,⟨Z2198,(R (R Z5661 u38 38) u102 102),Z2198,Z2198⟩,⟨(R u62 Z3181 62),Z6360,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4535 u38 38) u102 102),(R (R Z7188 u75 75) u80 80),(R u12 Z503 12)⟩,⟨Z1459,(R (R Z5261 u38 38) u102 102),Z1459,Z1459⟩,⟨Z2404,(R Z5754 u107 107),Z2404,Z2404⟩,⟨Z3456,Z6588,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4926 u38 38) u102 102),(R Z7398 u80 80),(R u7 Z725 7)⟩,⟨Z1715,(R Z5464 u107 107),Z1715,Z1715⟩,⟨Z2629,(R Z5858 u117 117),Z2629,Z2629⟩,⟨Z3651,(R (R Z6757 u68 68) u75 75),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3939 u107 107),(R Z6886 u80 80),(R u1 Z42 1)⟩,⟨Z1076,(R Z5089 u84 84),(R Z7645 u28 28),Z1076⟩,⟨(R u71 Z2018 71),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),(R Z6192 u75 75),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4374 u93 93),Z7065,(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),(R (R Z5174 u84 84) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2250,(R Z5685 u109 109),Z2250,Z2250⟩,⟨Z3231,Z6406,Z3231,Z3231⟩⟩,⟨⟨Z599,(R Z4603 u107 107),(R Z7216 u75 75),Z599⟩,⟨Z1566,(R Z5286 u109 109),Z1566,Z1566⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z5782 u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3509,Z6658,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z814 1),(R Z4973 u93 93),(R (R Z7445 u28 28) u80 80),(R u1 Z814 1)⟩,⟨Z1773,(R Z5490 u117 117),Z1773,Z1773⟩,⟨Z2659,(R Z5978 u68 68),Z2659,Z2659⟩,⟨Z3716,(R (R Z6785 u68 68) u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4121 u84 84),Z6920,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R (R Z5110 u84 84) u93 93),Z7717,Z1108⟩,⟨(R Z2078 u102 102),(R (R (R Z5607 u38 38) u102 102) u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6248,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z387,(R Z4415 u93 93),Z7090,Z387⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5217,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2285,(R (R (R Z5713 u38 38) u102 102) u117 117),Z2285,Z2285⟩,⟨Z3337,(R Z6456 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z653,Z4666,(R (R Z7252 u28 28) u75 75),Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5312 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2491,(R Z5805 u107 107),Z2491,Z2491⟩,⟨Z3550,(R Z6717 u68 68),Z3550,Z3550⟩⟩,⟨⟨Z864,(R (R Z5002 u38 38) u102 102),(R Z7475 u80 80),Z864⟩,⟨Z1823,(R (R (R Z5521 u38 38) u93 93) u102 102),Z1823,Z1823⟩,⟨Z2729,(R Z6014 u68 68),Z2729,Z2729⟩,⟨Z3764,(R Z6803 u68 68),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z247,(R Z4170 u84 84),Z6955,Z247⟩,⟨(R u7 Z1135 7),(R (R Z5134 u84 84) u117 117),(R Z7751 u28 28),(R u7 Z1135 7)⟩,⟨(R Z2162 u58 58),Z5636,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z6310 u28 28) u80 80),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4474,(R Z7134 u28 28),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1376,Z5241,Z1376,Z1376⟩,⟨Z2319,(R (R Z5732 u38 38) u102 102),Z2319,Z2319⟩,⟨Z3388,Z6516,Z3388,Z3388⟩⟩,⟨⟨Z696,(R Z4731 u127 127),(R Z7287 u75 75),Z696⟩,⟨(R u1 Z1672 1),Z5441,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R Z5830 u109 109),Z2560,Z2560⟩,⟨Z3596,(R Z6739 u68 68),Z3596,Z3596⟩⟩,⟨⟨Z917,(R (R Z5021 u107 107) u109 109),(R Z7524 u28 28),Z917⟩,⟨Z1855,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1855,Z1855⟩,⟨Z2836,Z6080,Z2836,Z2836⟩,⟨Z3824,(R Z6831 u68 68),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3840,(R (R Z6840 u28 28) u68 68),(R u1 Z13 1)⟩,⟨Z940,(R (R Z5028 u107 107) u127 127),Z7547,Z940⟩,⟨Z1871,(R Z5545 u93 93),Z1871,Z1871⟩,⟨(R Z2848 u56 56),(R Z6103 u75 75),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z290,(R (R Z4187 u84 84) u127 127),Z6981,Z290⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5140 u38 38) u84 84) u102 102) u109 109),(R Z7765 u28 28),(R u7 Z1145 7)⟩,⟨Z2173,Z5645,Z2173,Z2173⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6324 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z484,Z4494,Z7153,Z484⟩,⟨(R Z1390 u75 75),(R (R Z5247 u38 38) u102 102),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u62 Z2354 62),(R (R Z5738 u38 38) u102 102),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3433,(R Z6536 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z704 u80 80),(R Z4909 u84 84),(R (R Z7297 u28 28) u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1689 65),Z5449,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2585 u58 58),Z5838,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3614,(R Z6744 u68 68),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R Z6862 u68 68),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5059 u84 84) u93 93),Z7607,Z1023⟩,⟨(R u7 Z1990 7),(R Z5567 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2938 57),Z6152,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4318,(R Z7050 u75 75),(R u71 Z320 71)⟩,⟨Z1194,(R (R Z5160 u84 84) u107 107),Z7819,Z1194⟩,⟨Z2209,Z5670,Z2209,Z2209⟩,⟨(R u126 Z3198 126),Z6370,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4554 u107 107),(R (R Z7194 u75 75) u80 80),(R u12 Z551 12)⟩,⟨(R Z1471 u30 30),(R (R (R Z5267 u38 38) u102 102) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2417,(R Z5762 u109 109),Z2417,Z2417⟩,⟨Z3472,Z6614,Z3472,Z3472⟩⟩,⟨⟨(R u12 Z764 12),Z4932,(R Z7412 u80 80),(R u12 Z764 12)⟩,⟨Z1758,(R Z5474 u107 107),Z1758,Z1758⟩,⟨(R Z2635 u52 52),(R Z5956 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3689,(R (R Z6763 u68 68) u75 75),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4056,Z6894,(R u65 Z67 65)⟩,⟨Z1089,(R (R Z5094 u84 84) u109 109),Z7684,Z1089⟩,⟨Z2024,Z5591,Z2024,Z2024⟩,⟨(R u121 Z2955 121),(R Z6204 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4386 u93 93) u107 107),(R Z7073 u80 80),(R u7 Z337 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5181 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u12 Z2255 12),Z5696,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3317,Z6420,Z3317,Z3317⟩⟩,⟨⟨Z620,(R (R Z4619 u107 107) u127 127),(R Z7224 u75 75),Z620⟩,⟨Z1579,Z5293,Z1579,Z1579⟩,⟨Z2459,(R (R Z5790 u107 107) u109 109),Z2459,Z2459⟩,⟨Z3522,Z6680,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4980 u38 38) u102 102),(R (R Z7452 u28 28) u80 80),(R u1 Z828 1)⟩,⟨Z1790,(R Z5504 u117 117),Z1790,Z1790⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z5990 u28 28) u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3737,(R (R Z6790 u68 68) u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z160,(R Z4139 u84 84),Z6926,Z160⟩,⟨Z1118,(R (R (R Z5116 u38 38) u84 84) u102 102),(R Z7735 u28 28),Z1118⟩,⟨Z2105,(R Z5618 u107 107),Z2105,Z2105⟩,⟨(R u57 Z3021 57),Z6268,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4434 u107 107),Z7103,(R u1 Z402 1)⟩,⟨Z1355,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1355,Z1355⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R (R Z5719 u38 38) u102 102) u107 107),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3359,Z6476,Z3359,Z3359⟩⟩,⟨⟨(R Z673 u30 30),Z4687,(R Z7265 u75 75),(R Z673 u30 30)⟩,⟨Z1637,(R (R Z5423 u93 93) u109 109),Z1637,Z1637⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z5812 u107 107) u117 117),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3568,(R Z6723 u68 68),Z3568,Z3568⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z5007 u38 38) u102 102),(R Z7491 u28 28),(R u26 Z882 26)⟩,⟨Z1833,(R Z5527 u93 93),Z1833,Z1833⟩,⟨Z2740,Z6032,Z2740,Z2740⟩,⟨Z3782,(R Z6810 u68 68),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R (R Z6844 u28 28) u68 68),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),(R Z5034 u109 109),Z7557,(R Z964 u84 84)⟩,⟨(R Z1894 u38 38),(R (R Z5552 u93 93) u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 Z2858 120),(R Z6112 u80 80),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4211 u38 38) u102 102),Z7018,(R Z297 u102 102)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),Z7779,(R u71 Z1158 71)⟩,⟨Z2183,(R Z5652 u127 127),Z2183,Z2183⟩,⟨(R u116 Z3117 116),(R Z6340 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4510 u127 127),Z7163,(R (R Z490 u76 76) u90 90)⟩,⟨Z1427,Z5251,Z1427,Z1427⟩,⟨(R u62 Z2367 62),(R (R (R Z5743 u38 38) u102 102) u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3443,(R Z6554 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4913 u84 84) u109 109),(R Z7303 u80 80),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R (R (R Z5455 u38 38) u102 102) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2598 116),(R Z5843 u117 117),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3619,(R (R (R Z6749 u68 68) u75 75) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,Z3882,(R Z6868 u68 68),Z35⟩,⟨Z1046,(R (R Z5065 u84 84) u109 109),Z7615,Z1046⟩,⟨(R u7 Z1996 7),(R Z5572 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2942 57),(R (R Z6174 u75 75) u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4334 u107 107),Z7057,(R u71 Z325 71)⟩,⟨(R Z1206 u56 56),(R (R Z5165 u84 84) u109 109),Z7829,(R Z1206 u56 56)⟩,⟨Z2243,(R Z5674 u107 107),Z2243,Z2243⟩,⟨(R u126 Z3206 126),Z6382,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4586 u127 127),(R (R Z7199 u75 75) u80 80),(R u12 Z559 12)⟩,⟨(R u126 Z1546 126),(R (R Z5277 u107 107) u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2426,(R (R Z5767 u109 109) u127 127),Z2426,Z2426⟩,⟨Z3495,Z6634,Z3495,Z3495⟩⟩,⟨⟨Z774,Z4954,(R Z7420 u80 80),Z774⟩,⟨Z1762,(R (R Z5480 u107 107) u127 127),Z1762,Z1762⟩,⟨(R u116 Z2643 116),(R (R Z5962 u68 68) u75 75),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3703,(R Z6774 u68 68),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4082,(R Z6905 u75 75),(R u65 Z71 65)⟩,⟨(R Z1098 u30 30),(R (R Z5098 u84 84) u117 117),(R Z7693 u28 28),(R Z1098 u30 30)⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R (R Z5599 u38 38) u102 102) u107 107),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z2959 121),(R Z6218 u75 75),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4399 u93 93),(R Z7078 u80 80),(R u7 Z342 7)⟩,⟨(R u57 Z1253 57),(R (R Z5188 u84 84) u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2259,(R (R Z5704 u117 117) u127 127),Z2259,Z2259⟩,⟨Z3321,Z6432,Z3321,Z3321⟩⟩,⟨⟨Z626,(R Z4630 u109 109),(R Z7241 u75 75),Z626⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5299 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2475 u64 64),(R (R (R Z5795 u107 107) u109 109) u127 127),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3528,Z6698,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4991 u38 38) u102 102),(R Z7464 u80 80),(R u65 Z847 65)⟩,⟨(R Z1815 u107 107),(R (R (R Z5510 u38 38) u93 93) u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z5998 u68 68),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3754,(R Z6795 u68 68),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4150 u84 84),(R Z6932 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,(R Z5121 u84 84),(R Z7742 u28 28),Z1124⟩,⟨Z2141,(R Z5625 u109 109),Z2141,Z2141⟩,⟨(R u57 Z3031 57),Z6284,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4443,(R Z7118 u28 28),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R Z5233 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2302,(R (R (R (R Z5724 u38 38) u102 102) u107 107) u127 127),Z2302,Z2302⟩,⟨Z3376,(R Z6496 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z678 u30 30),(R Z4706 u127 127),(R Z7271 u75 75),(R Z678 u30 30)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5429 u93 93),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u57 Z2515 57),(R Z5818 u109 109),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3574,(R (R Z6731 u68 68) u75 75),Z3574,Z3574⟩⟩,⟨⟨Z909,(R Z5012 u107 107),Z7508,Z909⟩,⟨(R Z1844 u52 52),(R (R (R Z5532 u38 38) u93 93) u102 102),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u62 Z2777 62),Z6048,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3787,(R Z6815 u68 68),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R Z6849 u68 68),(R u65 Z22 65)⟩,⟨Z969,Z5040,Z7581,Z969⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z5558 u93 93) u107 107) u127 127),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6124,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4221 u109 109),(R Z7040 u75 75),(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),(R (R Z5149 u84 84) u109 109),Z7791,(R u71 Z1169 71)⟩,⟨Z2188,(R (R Z5657 u38 38) u102 102),Z2188,Z2188⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6354,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4526 u38 38) u102 102),(R Z7175 u75 75),(R u12 Z497 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5258 u38 38) u102 102),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2401,(R (R (R (R Z5749 u38 38) u102 102) u117 117) u127 127),Z2401,Z2401⟩,⟨Z3451,Z6580,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z720 7),(R Z4919 u84 84),(R Z7358 u28 28),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5460 u38 38) u102 102) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2611,(R (R Z5849 u117 117) u127 127),Z2611,Z2611⟩,⟨Z3644,(R (R (R Z6754 u28 28) u68 68) u75 75),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R Z6880 u68 68),(R u1 Z39 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5071 u84 84),Z7636,(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2012 71),(R Z5579 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),(R Z6182 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4362,Z7061,(R u71 Z329 71)⟩,⟨(R u120 Z1217 120),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2247,(R Z5680 u109 109),Z2247,Z2247⟩,⟨(R (R u126 Z3210 126) u128 128),Z6392,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4595 u107 107),(R Z7204 u75 75),(R (R u12 Z570 12) u28 28)⟩,⟨Z1557,(R Z5283 u107 107),Z1557,Z1557⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z5775 u117 117),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3503,Z6644,Z3503,Z3503⟩⟩,⟨⟨Z778,(R (R (R Z4968 u38 38) u93 93) u102 102),(R Z7437 u80 80),Z778⟩,⟨Z1767,(R (R Z5487 u109 109) u127 127),Z1767,Z1767⟩,⟨(R u116 Z2649 116),(R (R Z5972 u68 68) u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3712,(R (R Z6782 u68 68) u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4094,(R Z6913 u75 75),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),Z7708,Z1105⟩,⟨(R u120 Z2073 120),(R (R Z5603 u38 38) u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2963 121),(R Z6236 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4406 u93 93) u117 117),(R Z7085 u28 28),(R u71 Z364 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5211 u38 38) u102 102),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2279,(R (R Z5710 u38 38) u102 102),Z2279,Z2279⟩,⟨Z3326,Z6440,Z3326,Z3326⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4646 u109 109) u127 127),(R (R Z7248 u28 28) u75 75),(R (R Z650 u93 93) u109 109)⟩,⟨Z1606,(R Z5306 u127 127),Z1606,Z1606⟩,⟨Z2481,(R (R Z5801 u107 107) u127 127),Z2481,Z2481⟩,⟨Z3545,(R (R Z6714 u68 68) u75 75),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z854 65),Z4997,(R Z7470 u80 80),(R u65 Z854 65)⟩,⟨Z1819,(R (R Z5517 u93 93) u117 117),Z1819,Z1819⟩,⟨Z2720,(R Z6008 u68 68),Z2720,Z2720⟩,⟨Z3760,(R Z6799 u68 68),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4162 u84 84),(R Z6938 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1128,(R (R (R Z5127 u38 38) u84 84) u102 102),(R Z7748 u28 28),Z1128⟩,⟨(R Z2159 u58 58),(R Z5630 u109 109),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z3046 121),(R Z6300 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4466 u127 127),(R Z7130 u28 28),(R Z436 u75 75)⟩,⟨Z1369,(R Z5238 u107 107),Z1369,Z1369⟩,⟨Z2313,(R (R (R (R Z5728 u38 38) u102 102) u109 109) u117 117),Z2313,Z2313⟩,⟨Z3384,Z6508,Z3384,Z3384⟩⟩,⟨⟨Z686,(R (R Z4718 u117 117) u127 127),(R Z7277 u75 75),Z686⟩,⟨(R u1 Z1663 1),Z5437,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),(R (R Z5824 u109 109) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R Z6735 u68 68),Z3591,Z3591⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5017 u117 117),Z7518,(R (R Z914 u84 84) u90 90)⟩,⟨Z1849,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1849,Z1849⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6068,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3805,(R Z6822 u68 68),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R Z6857 u68 68),(R u65 Z27 65)⟩,⟨Z982,(R Z5052 u117 117),(R Z7593 u28 28),Z982⟩,⟨(R u7 Z1981 7),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6136,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4227,(R Z7045 u75 75),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R (R Z5156 u84 84) u127 127),Z7800,(R u71 Z1175 71)⟩,⟨Z2200,(R (R (R Z5662 u38 38) u102 102) u127 127),Z2200,Z2200⟩,⟨(R u62 Z3182 62),(R Z6362 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z519,(R (R (R Z4539 u38 38) u102 102) u117 117),(R (R Z7189 u75 75) u80 80),Z519⟩,⟨Z1461,(R (R Z5262 u38 38) u102 102),Z1461,Z1461⟩,⟨Z2407,(R (R Z5757 u107 107) u117 117),Z2407,Z2407⟩,⟨Z3458,Z6592,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z745 71),Z4927,(R Z7400 u80 80),(R u71 Z745 71)⟩,⟨Z1726,(R Z5465 u109 109),Z1726,Z1726⟩,⟨Z2630,(R (R Z5859 u117 117) u127 127),Z2630,Z2630⟩,⟨Z3656,(R (R Z6758 u68 68) u75 75),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3967,Z6887,(R u1 Z43 1)⟩,⟨Z1077,(R Z5090 u84 84),(R Z7648 u28 28),Z1077⟩,⟨(R u71 Z2019 71),(R (R Z5586 u93 93) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2950 121),(R (R Z6194 u28 28) u75 75),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4375 u93 93),(R Z7068 u80 80),(R u71 Z333 71)⟩,⟨(R u120 Z1228 120),(R Z5176 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u12 Z2251 12),(R (R Z5686 u109 109) u127 127),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3232 u64 64),Z6408,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z605,(R (R Z4608 u107 107) u117 117),(R (R Z7217 u28 28) u75 75),Z605⟩,⟨Z1568,(R Z5287 u109 109),Z1568,Z1568⟩,⟨Z2454,(R Z5784 u117 117),Z2454,Z2454⟩,⟨Z3512,Z6664,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z817 1),(R Z4974 u93 93),(R (R Z7446 u28 28) u80 80),(R u1 Z817 1)⟩,⟨Z1779,(R Z5493 u127 127),Z1779,Z1779⟩,⟨Z2665,(R Z5980 u68 68),Z2665,Z2665⟩,⟨Z3719,(R (R Z6786 u68 68) u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4122 u84 84),(R Z6922 u28 28),(R u12 Z155 12)⟩,⟨Z1112,(R (R (R Z5111 u84 84) u93 93) u117 117),Z7727,Z1112⟩,⟨Z2083,(R Z5608 u107 107),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6252,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4418 u93 93) u127 127),Z7091,(R u1 Z392 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5218 u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2289 u107 107),(R (R Z5715 u38 38) u102 102),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3339,Z6460,Z3339,Z3339⟩⟩,⟨⟨Z654,(R Z4670 u127 127),(R (R Z7253 u28 28) u75 75),Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5418 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u128 128),(R (R Z5806 u107 107) u127 127),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3551,(R Z6718 u68 68),Z3551,Z3551⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5003 u38 38) u102 102) u107 107),(R Z7479 u80 80),(R u26 Z873 26)⟩,⟨Z1825,(R Z5522 u93 93),Z1825,Z1825⟩,⟨Z2731,(R Z6016 u68 68),Z2731,Z2731⟩,⟨Z3775,(R Z6805 u68 68),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z268,(R Z4171 u84 84),Z6973,Z268⟩,⟨(R u7 Z1137 7),(R Z5136 u84 84),(R Z7753 u28 28),(R u7 Z1137 7)⟩,⟨Z2164,Z5638,Z2164,Z2164⟩,⟨Z3071,(R (R Z6312 u28 28) u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z453 12),(R Z4478 u107 107),Z7141,(R u12 Z453 12)⟩,⟨Z1378,Z5242,Z1378,Z1378⟩,⟨Z2320,(R (R Z5733 u38 38) u102 102),Z2320,Z2320⟩,⟨Z3390,Z6518,Z3390,Z3390⟩⟩,⟨⟨(R Z699 u80 80),(R Z4904 u84 84),(R Z7289 u75 75),(R Z699 u80 80)⟩,⟨(R u1 Z1674 1),(R Z5442 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2579,(R (R Z5831 u109 109) u127 127),Z2579,Z2579⟩,⟨Z3609,(R Z6740 u68 68),Z3609,Z3609⟩⟩,⟨⟨Z921,(R Z5022 u107 107),(R Z7527 u28 28),Z921⟩,⟨(R u116 Z1856 116),(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2837,Z6084,Z2837,Z2837⟩,⟨Z3825,(R Z6832 u68 68),Z3825,Z3825⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35971 ok35971)
