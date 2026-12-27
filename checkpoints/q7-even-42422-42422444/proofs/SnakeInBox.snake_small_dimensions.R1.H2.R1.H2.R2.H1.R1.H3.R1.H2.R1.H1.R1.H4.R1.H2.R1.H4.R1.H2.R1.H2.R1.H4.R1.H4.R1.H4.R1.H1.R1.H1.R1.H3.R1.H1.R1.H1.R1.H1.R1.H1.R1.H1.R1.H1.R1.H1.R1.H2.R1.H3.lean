import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s27847 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9150359765465805717532) (lf 90117) (lf 90117)) (node (lf 11879637129) (lf 1080987063388209206) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921925) (lf 134702523875376) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121139304) (lf 7969786166841337839658) (lf 8121139304) (lf 8121139304))) (node (node (lf 1400971) (lf 864785690750533676) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 9150620994035402981440) (lf 16040452263) (lf 16040452263)) (node (lf 1098997070630109380) (lf 828753600028393480) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3178801)) (node (node (lf 14161207443) (lf 900818886352879668) (lf 14161207443) (lf 14161207443)) (node (lf 104466155389082) (lf 9150611993433217990732) (lf 104466155389082) (lf 104466155389082)) (node (lf 7181475939) (lf 7305604284502109274124) (lf 7181475939) (lf 7181475939)) (lf 1026915279751708683)) (node (node (lf 14966579351) (lf 8486511179185817124916) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 9150621011627589025888) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676909) (lf 108857020432404) (lf 15906676909) (lf 15906676909)) (lf 1117002666804314123))) (node (node (node (lf 1597575) (lf 85769020948508) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 8265042167208377647162) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062962225558880396) (lf 16443179112) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16510730430) (lf 972881985465417790) (lf 16510730430) (lf 16510730430))) (node (node (lf 7527046280383705464964) (lf 7822284272944942678060) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686381) (lf 954873079279550536) (lf 16174686381) (lf 16174686381)) (node (lf 136904298930389) (lf 7305793433487435923464) (lf 136904298930389) (lf 136904298930389)) (lf 3260743)) (node (node (lf 10604437638) (lf 7527136372163099492404) (lf 10604437638) (lf 10604437638)) (node (lf 532542) (lf 9150566961834990714964) (lf 532542) (lf 532542)) (node (lf 130307497681093) (lf 765688909446594572) (lf 130307497681093) (lf 130307497681093)) (lf 1008905281637974068)) (node (node (lf 2885984291) (lf 900825483422728246) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 1103475376321282056) (lf 127007486173379) (lf 127007486173379)) (node (lf 1080995317645164718) (lf 972878684648833046) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1008922871206674443))) (node (node (node (lf 2483200005) (lf 8486457122796149047324) (lf 2483200005) (lf 2483200005)) (node (lf 26391299260428) (lf 9150611983537613340730) (lf 26391299260428) (lf 26391299260428)) (node (lf 16040714439) (lf 134706147213416) (lf 16040714439) (lf 16040714439)) (node (lf 3178765) (lf 118759604682840) (lf 3178765) (lf 3178765))) (node (node (lf 1302673) (lf 7822338316140471222316) (lf 1302673) (lf 1302673)) (node (lf 12550824099) (lf 1008916274808094792) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 972852293282758664) (lf 122610245001371) (lf 122610245001371)) (lf 3162479)) (node (node (lf 120407194837147) (lf 900818888634728500) (lf 120407194837147) (lf 120407194837147)) (node (lf 13624729795) (lf 14630600794) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 765694402843820052) (lf 135805726941383) (lf 135805726941383)) (lf 9329000502)) (node (node (lf 29140078338053) (lf 1117002666804314166) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259986953) (lf 134699570298892) (lf 57729259986953) (lf 57729259986953)) (node (lf 974947) (lf 828753601236353050) (lf 974947) (lf 974947)) (lf 16644104312))) (node (node (node (lf 1237127) (lf 9150611967044938924060) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 116561118134336) (lf 4228259887) (lf 4228259887)) (node (lf 6107586579) (lf 74772159561736) (lf 6107586579) (lf 6107586579)) (node (lf 3244315) (lf 972886377069412422) (lf 3244315) (lf 3244315))) (node (node (lf 5435957261) (lf 136350985551916) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184565) (lf 8412670172889455689804) (lf 136902151184565) (lf 136902151184565)) (node (lf 123710025195679) (lf 76972793430028) (lf 123710025195679) (lf 123710025195679)) (lf 1080949681804935196)) (node (node (lf 10537353356) (lf 954862084163272756) (lf 10537353356) (lf 10537353356)) (node (lf 97926681115943860034904068) (lf 136355548954736) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642341) (lf 101166881308692) (lf 66528037642341) (lf 66528037642341)) (lf 1116998270033264704)) (node (node (lf 15369281669) (lf 1080980466318344246) (lf 15369281669) (lf 15369281669)) (node (lf 972888033719779464) (lf 1103478676735262756) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1728691) (lf 765702103586127908) (lf 1728691) (lf 1728691)) (lf 125351439925259)))) (node (node (node (node (lf 286731) (lf 7822230220953321111580) (lf 286731) (lf 286731)) (node (lf 12416491657) (lf 1080989262411497526) (lf 12416491657) (lf 12416491657)) (node (lf 43985633099844) (lf 1103492971191943216) (lf 43985633099844) (lf 43985633099844)) (node (lf 136905708437720) (lf 972878685991010346) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 42334217805837) (lf 11543167020) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446929) (lf 112163608428616) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777753) (lf 6494019600652427411464) (lf 1777753) (lf 1777753)) (lf 3309873)) (node (node (lf 3556941843) (lf 981883680853508148) (lf 3556941843) (lf 3556941843)) (node (lf 35738356244511) (lf 9150666036628746534988) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504023779) (lf 7453223273088327909388) (lf 15504023779) (lf 15504023779)) (lf 1116987274648551468)) (node (node (lf 15101075615) (lf 8486529193584326639668) (lf 15101075615) (lf 15101075615)) (node (lf 8412670170696942895236) (lf 8855473108646722584676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856929895) (lf 118753162035220) (lf 62129856929895) (lf 62129856929895)) (lf 1026932874287022156))) (node (node (node (lf 1335443) (lf 7527172387765978988572) (lf 1335443) (lf 1335443)) (node (lf 783720904639398026) (lf 9150485882748046737466) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465223) (lf 1103500669115629636) (lf 5436465223) (lf 5436465223)) (node (lf 3187075) (lf 107764488405060) (lf 3187075) (lf 3187075))) (node (node (lf 253969) (lf 8855301941074556616748) (lf 253969) (lf 253969)) (node (lf 16174817457) (lf 123158724870216) (lf 16174817457) (lf 16174817457)) (node (lf 123159866671304) (lf 8191237149027105013768) (lf 123159866671304) (lf 123159866671304)) (lf 3211601)) (node (node (lf 5972860937) (lf 8265006135112823734324) (lf 5972860937) (lf 5972860937)) (node (lf 12953575609) (lf 9150593983432754987092) (lf 12953575609) (lf 12953575609)) (node (lf 1099004218327990436) (lf 7969786150348663422988) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 98965107064884)) (node (node (lf 11476967587) (lf 1008911876090232886) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177416278150) (lf 1103490769484300296) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129856716849) (lf 7453367393773962166294) (lf 62129856716849) (lf 62129856716849)) (lf 1117009265149542484))) (node (node (node (lf 11074084997) (lf 119857237147676) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 9150666026733141884986) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434569) (lf 6493884492663606050824) (lf 62127843434569) (lf 62127843434569)) (node (lf 3293453) (lf 104460584615998) (lf 3293453) (lf 3293453))) (node (node (lf 1433739) (lf 116559775957036) (lf 1433739) (lf 1433739)) (node (lf 3557179428) (lf 1026930673317609544) (lf 3557179428) (lf 3557179428)) (node (lf 122060489179290) (lf 738667307118788620) (lf 122060489179290) (lf 122060489179290)) (lf 3252619)) (node (node (lf 120409073901723) (lf 112162266251316) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235375299) (lf 15033253984) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846534) (lf 972859988789870612) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 918836583665713163)) (node (node (lf 10773348923200854310916) (lf 1008918473160097846) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745221) (lf 134701314785300) (lf 57730333745221) (lf 57730333745221)) (node (lf 811059) (lf 7231889373497756303386) (lf 811059) (lf 811059)) (lf 1026940571136852058))) (node (node (node (lf 4899020805) (lf 9150666010240467468316) (lf 4899020805) (lf 4899020805)) (node (lf 7449468971) (lf 119859653066816) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 7010438362724686807048) (lf 14698569923) (lf 14698569923)) (node (lf 3195173) (lf 999907975907491910) (lf 3195173) (lf 3195173))) (node (node (lf 9731940489) (lf 9150566939844758159404) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 125358016593996) (lf 1531963) (lf 1531963)) (node (lf 14967070879) (lf 6272568601973985820684) (lf 14967070879) (lf 14967070879)) (lf 837764098019508268)) (node (node (lf 6375596059) (lf 123157382692916) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 9150593986731289870426) (lf 117111747289283) (lf 117111747289283)) (node (lf 13282160193960349040712) (lf 107764488110100) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 13422878792)) (node (node (lf 10846928735012479320070) (lf 15301640246) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 1103500666968145956) (lf 1663051) (lf 1663051)) (node (lf 2007253) (lf 828755801064947750) (lf 2007253) (lf 2007253)) (lf 1117019160754192486)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855247889082935050268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166211170440) (lf 131948912394294) (lf 101166211170440) (lf 101166211170440)) (node (lf 130305886871749) (lf 134701986414640) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905573990584) (lf 7453367404769078444074) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 95118293082253) (lf 1035922479140749356) (lf 95118293082253) (lf 95118293082253)) (node (lf 11216124835161333661712) (lf 918844282260521032) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 66526426865737) (lf 792708308187611144) (lf 66526426865737) (lf 66526426865737)) (lf 3350935)) (node (node (lf 3556941829) (lf 98963160481844) (lf 3556941829) (lf 3556941829)) (node (lf 12953575611) (lf 126458065109076) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 7453232280287582666764) (lf 15504007331) (lf 15504007331)) (lf 900818890580885556)) (node (node (lf 15101075601) (lf 1035926877456089140) (lf 15101075601) (lf 15101075601)) (node (lf 56630151028807) (lf 9150666049822886068324) (lf 56630151028807) (lf 56630151028807)) (node (lf 13503521126143398363182) (lf 828747003898052630) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 112159515033676))) (node (node (node (lf 1089541) (lf 8412616103305648078876) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 12483117114) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 134703462809670) (lf 6375989323) (lf 6375989323)) (node (lf 3260675) (lf 108864000032838) (lf 3260675) (lf 3260675))) (node (node (lf 647179) (lf 109962706092076) (lf 647179) (lf 647179)) (node (lf 1466419) (lf 131954818023496) (lf 1466419) (lf 1466419)) (node (lf 1117015867454554312) (lf 7969885227341442498568) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211615)) (node (node (lf 50031738724379) (lf 9150449850652492824628) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 9150611997831264501844) (lf 4765294659) (lf 4765294659)) (node (lf 65428391796839) (lf 1071957875780075532) (lf 65428391796839) (lf 65428391796839)) (lf 102263909990454)) (node (node (lf 12013854883) (lf 954873077803057206) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964805) (lf 134699302060040) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129789599792) (lf 891795196571336726) (lf 62129789599792) (lf 62129789599792)) (lf 15301959780))) (node (node (node (lf 13221798021) (lf 136349911810076) (lf 13221798021) (lf 13221798021)) (node (lf 792728653582860428) (lf 8043681241621995257920) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192777) (lf 630578719991365640) (lf 62128917192777) (lf 62128917192777)) (node (lf 3244303) (lf 909834882237677636) (lf 3244303) (lf 3244303))) (node (node (lf 1695879) (lf 8486457131592242069548) (lf 1695879) (lf 1695879)) (node (lf 101716973740197) (lf 8855473093253559795784) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332690034719) (lf 101164465160204) (lf 53332690034719) (lf 53332690034719)) (lf 810733704162213916)) (node (node (lf 8043618172539944263818) (lf 8486421107193269551156) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 46734412161093) (lf 15301689444) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720617126) (lf 765702099425329172) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1026922976333217803)) (node (node (lf 15369281699) (lf 1080976068271767606) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852041) (lf 134702925594644) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007267) (lf 828759098794573850) (lf 2007267) (lf 2007267)) (lf 1035951068658057312))) (node (node (node (lf 900799099506311300) (lf 98967589650476) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 12885770304) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369429) (lf 6272586614173472079880) (lf 48933972369429) (lf 48933972369429)) (lf 3227943)) (node (node (lf 11879456905) (lf 9150593961442522431532) (lf 11879456905) (lf 11879456905)) (node (lf 34088820293658) (lf 8412697194487219961932) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332622901328) (lf 7453160222693544607756) (lf 53332622901328) (lf 53332622901328)) (lf 918828887084204043)) (node (node (lf 1302683) (lf 131953475846196) (lf 1302683) (lf 1302683)) (node (lf 125907840344261) (lf 9150612001129799385178) (lf 125907840344261) (lf 125907840344261)) (node (lf 60480320979018) (lf 118759604551700) (lf 60480320979018) (lf 60480320979018)) (lf 1008916274136809483)) (node (node (lf 88859811120685952352403462) (lf 16643981366) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 134702523793446) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147447) (lf 882806693175001126) (lf 8121147447) (lf 8121147447)) (lf 1117024658312331376)))) (node (node (node (node (lf 1335429) (lf 954848888547098652) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 7527172404258653405242) (lf 58827831877675) (lf 58827831877675)) (node (lf 129756131049668) (lf 134703463465030) (lf 129756131049668) (lf 129756131049668)) (node (lf 16577847487) (lf 101166881570864) (lf 16577847487) (lf 16577847487))) (node (node (lf 112710479093893) (lf 8412553061706957799468) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686383) (lf 8043735289215570313288) (lf 16174686383) (lf 16174686383)) (node (lf 6510288969) (lf 101164197412872) (lf 6510288969) (lf 6510288969)) (lf 3342661)) (node (node (lf 3691241495) (lf 8412553066105004310580) (lf 3691241495) (lf 3691241495)) (node (lf 12819325087) (lf 8265123246295321624660) (lf 12819325087) (lf 12819325087)) (node (lf 57181383442500) (lf 7305676342096147333132) (lf 57181383442500) (lf 57181383442500)) (lf 954862086377865268)) (node (node (lf 123158188507280) (lf 1116991671688314932) (lf 123158188507280) (lf 123158188507280)) (node (lf 12027736546106338197510) (lf 1103458883646619656) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194319) (lf 6494019608349008805910) (lf 16175194319) (lf 16175194319)) (lf 1117004867103031372))) (node (node (node (lf 4630585349) (lf 918820093004709916) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 8412724206189379584058) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 134704670638160) (lf 13893198023) (lf 13893198023)) (node (lf 3211529) (lf 118759604551760) (lf 3211529) (lf 3211529))) (node (node (lf 647215) (lf 8486403088396713525292) (lf 647215) (lf 647215)) (node (lf 3959840803) (lf 981894677043822664) (lf 3959840803) (lf 3959840803)) (node (lf 51683154083866) (lf 909801898499457032) (lf 51683154083866) (lf 51683154083866)) (lf 3178857)) (node (node (lf 85232590831888008332066826) (lf 8043681235024925491252) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 9150666041026793046100) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 909804095912099852) (lf 61029808136231) (lf 61029808136231)) (lf 112159514787894)) (node (node (lf 8338730055520019054755) (lf 1026930672914726966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874311) (lf 1103475376589717516) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507124990128) (lf 6272631660065350516762) (lf 132507124990128) (lf 132507124990128)) (lf 1138794))) (node (node (node (lf 188423) (lf 9150593952646429409308) (lf 188423) (lf 188423)) (node (lf 1062946280693858444) (lf 8855337980866691924032) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901350691461164236816) (lf 855758700151996424) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3227927) (lf 107759119499332) (lf 3227927) (lf 3227927))) (node (node (lf 7600842271574581133446) (lf 123156845821996) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 134152768102564) (lf 9150666034429723279432) (lf 134152768102564) (lf 134152768102564)) (node (lf 1576312652513787934) (lf 909804095509004300) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 10470121500)) (node (node (lf 15944730714125) (lf 8043735278220454035508) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412128261) (lf 131956831289446) (lf 46734412128261) (lf 46734412128261)) (node (lf 57731273498697) (lf 101166210138132) (lf 57731273498697) (lf 57731273498697)) (lf 1116994971498381370)) (node (node (lf 11611185285) (lf 1008922871206674486) (lf 11611185285) (lf 11611185285)) (node (lf 110514274869385) (lf 16442523668) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023635) (lf 84669375315994) (lf 2023635) (lf 2023635)) (lf 1117015860944044039))) (node (node (node (lf 352267) (lf 8486313016404165951532) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 1026926275271098432) (lf 11745452199) (lf 11745452199)) (node (lf 48384216547348) (lf 693629116385280008) (lf 48384216547348) (lf 48384216547348)) (lf 3162411)) (node (node (lf 1812111379) (lf 9150611975841031946284) (lf 1812111379) (lf 1812111379)) (node (lf 105015911211163) (lf 9150593979034708475980) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321433) (lf 6272586616372495335436) (lf 15101321433) (lf 15101321433)) (lf 11543863340)) (node (node (lf 10671579287) (lf 8486484157588052852788) (lf 10671579287) (lf 10671579287)) (node (lf 125907571875973) (lf 9150666044325327929434) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175177957) (lf 909834881834975252) (lf 16175177957) (lf 16175177957)) (lf 1026930675532202056)) (node (node (lf 11879637157) (lf 1080983764853276726) (lf 11879637157) (lf 11879637157)) (node (lf 981897982156300426) (lf 1103512761730449446) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023655) (lf 972878685722574886) (lf 2023655) (lf 2023655)) (lf 7822194192156302082076))))) (node (node (node (node (node (lf 155653) (lf 810733698457960476) (lf 155653) (lf 155653)) (node (lf 12416508041) (lf 1117015860944044086) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921869) (lf 1103486374122078256) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121139288) (lf 792726999885283370) (lf 8121139288) (lf 8121139288))) (node (node (lf 1663115) (lf 900814488306368556) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 1116998268758081600) (lf 16040583343) (lf 16040583343)) (node (lf 134154915848402) (lf 7305658325498614562824) (lf 134154915848402) (lf 134154915848402)) (lf 3211569)) (node (node (lf 12013756563) (lf 918833285130797108) (lf 12013756563) (lf 12013756563)) (node (lf 102816283967642) (lf 8855473095452583051340) (lf 102816283967642) (lf 102816283967642)) (node (lf 6778806307) (lf 7453178237092054122508) (lf 6778806307) (lf 6778806307)) (lf 94565113888779)) (node (node (lf 14966841503) (lf 1008905279691817012) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 1117015860944126048) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906480301) (lf 108858631045140) (lf 15906480301) (lf 15906480301)) (lf 1117002668079775816))) (node (node (node (lf 1204363) (lf 1080949679992520732) (lf 1204363) (lf 1204363)) (node (lf 102815948431523) (lf 8412616119798322495546) (lf 102815948431523) (lf 102815948431523)) (node (lf 129756131000460) (lf 134706147819630) (lf 129756131000460) (lf 129756131000460)) (node (lf 16510599358) (lf 999903583229689918) (lf 16510599358) (lf 16510599358))) (node (node (lf 7527046286980976582794) (lf 105564659515436) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132504104607917) (lf 8855392028460266979400) (lf 132504104607917) (lf 132504104607917)) (node (lf 136903762026697) (lf 7453367386077380771848) (lf 136903762026697) (lf 136903762026697)) (lf 3293511)) (node (node (lf 1543675913) (lf 7822284277342989189172) (lf 1543675913) (lf 1543675913)) (node (lf 4362584112) (lf 8486511196778003169364) (lf 4362584112) (lf 4362584112)) (node (lf 130307497435301) (lf 8781415867995595816972) (lf 130307497435301) (lf 130307497435301)) (lf 1008905281906409524)) (node (node (lf 2886000675) (lf 918839882200645686) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 1103478674856214536) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1974385) (lf 999900282413105174) (lf 1974385) (lf 1974385)) (lf 1026937269984591883))) (node (node (node (lf 4630683653) (lf 954848890023739420) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 8855473085556978401338) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 630578715964833800) (lf 16040845519) (lf 16040845519)) (node (lf 3195149) (lf 1071975470918910040) (lf 3195149) (lf 3195149))) (node (node (lf 1433745) (lf 112161729380396) (lf 1433745) (lf 1433745)) (node (lf 12550824083) (lf 8855446071655795523656) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 999873891047030792) (lf 120410684874907) (lf 120410684874907)) (lf 3285391)) (node (node (lf 102814874558611) (lf 8855337974269622157364) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161600707) (lf 136354072559706) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 101165136265236) (lf 135805726941351) (lf 135805726941351)) (lf 131948911968267)) (node (node (lf 55528894341157) (lf 954875276826345526) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 134699570495500) (lf 48933703852101) (lf 48933703852101)) (node (lf 974931) (lf 6494019610548032061466) (lf 974931) (lf 974931)) (lf 16643981323))) (node (node (node (lf 1368199) (lf 1035913683316555804) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 8265096213702441074752) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 972852292208459784) (lf 14698586323) (lf 14698586323)) (node (lf 3277083) (lf 999907975236288582) (lf 3277083) (lf 3277083))) (node (node (lf 3288473609) (lf 8486484153190006341676) (lf 3288473609) (lf 3288473609)) (node (lf 16711622837) (lf 8855392030659290234956) (lf 16711622837) (lf 16711622837)) (node (lf 15101321423) (lf 1071933684510261260) (lf 15101321423) (lf 15101321423)) (lf 1116978478823964700)) (node (node (lf 1302559) (lf 8855392017465150701620) (lf 1302559) (lf 1302559)) (node (lf 112713432342723) (lf 8412724223781565628506) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454227529) (lf 855780690384781332) (lf 62129454227529) (lf 62129454227529)) (lf 918844284206678088)) (node (node (lf 99517413499013) (lf 1117009263874179126) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514207752328) (lf 134702523777060) (lf 110514207752328) (lf 110514207752328)) (node (lf 1108019663920054450) (lf 7969786163542802956324) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1080989262411497483)))) (node (node (node (node (lf 548875) (lf 8412526031313100505116) (lf 548875) (lf 548875)) (node (lf 12416589961) (lf 1117018059967332406) (lf 12416589961) (lf 12416589961)) (node (lf 43985633099788) (lf 134701986218032) (lf 43985633099788) (lf 43985633099788)) (node (lf 136905708437688) (lf 101166479114282) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 80999653353768227677749252) (lf 981879282806997036) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 8043699260418551283784) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332425) (lf 7453250292487068925960) (lf 53332287332425) (lf 53332287332425)) (lf 3326257)) (node (node (lf 46732801122323) (lf 1008905279020384308) (lf 46732801122323) (lf 46732801122323)) (node (lf 35738356211743) (lf 119860995244116) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789635) (lf 7969732107153134878732) (lf 15369789635) (lf 15369789635)) (lf 1116987274916986924)) (node (node (lf 12953297041) (lf 1026919678201331764) (lf 12953297041) (lf 12953297041)) (node (lf 8412670172895966150788) (lf 9150621013826612281444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856929871) (lf 6979977236) (lf 62129856929871) (lf 62129856929871)) (lf 1026932871938015243))) (node (node (node (lf 1597587) (lf 7822320292945868685340) (lf 1597587) (lf 1597587)) (node (lf 837765199746654346) (lf 9150503897146556252218) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6376005711) (lf 134703328591940) (lf 6376005711) (lf 6376005711)) (node (lf 3195139) (lf 909835988728627270) (lf 3195139) (lf 3195139))) (node (node (lf 647185) (lf 9150449846254446313516) (lf 647185) (lf 647185)) (node (lf 16174686353) (lf 125357748158536) (lf 16174686353) (lf 16174686353)) (node (lf 136354476007636) (lf 882780300735184904) (lf 136354476007636) (lf 136354476007636)) (lf 3244369)) (node (node (lf 5905760276) (lf 8412580087702768582708) (lf 5905760276) (lf 5905760276)) (node (lf 12953575601) (lf 8486529211176512684116) (lf 12953575601) (lf 12953575601)) (node (lf 9003074083391570215076) (lf 792710507210866700) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 98965375500340)) (node (node (lf 12013838499) (lf 1026926274868150326) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 1103492968507588616) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454063665) (lf 882787995705966614) (lf 62129454063665) (lf 62129454063665)) (lf 14630871130))) (node (node (node (lf 13221568645) (lf 125354795368476) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 7527172407557188288576) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395977) (lf 7231754255613330292744) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326221) (lf 891820483728162884) (lf 3326221) (lf 3326221))) (node (node (lf 1695883) (lf 8043735273822407524396) (lf 1695883) (lf 1695883)) (node (lf 3557179412) (lf 8855464086054305038408) (lf 3557179412) (lf 3557179412)) (node (lf 120410617757850) (lf 747674506507747340) (lf 120410617757850) (lf 120410617757850)) (lf 3187075)) (node (node (lf 120409073868947) (lf 8043699249423435006004) (lf 120409073868947) (lf 120409073868947)) (node (lf 8338874188302428700867) (lf 131956428636256) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846502) (lf 738675003700232212) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 918836587893719098)) (node (node (lf 10773348927598900822020) (lf 1026932871938015286) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166948361) (lf 134701583253524) (lf 48933166948361) (lf 48933166948361)) (node (lf 679987) (lf 7305676349792728727578) (lf 679987) (lf 679987)) (lf 1117012563684425818))) (node (node (node (lf 9740205138888510980100) (lf 7379508371979579588652) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 123158187999296) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 7305586267904576503816) (lf 14698569875) (lf 14698569875)) (node (lf 3227941) (lf 111057654382666) (lf 3227941) (lf 3227941))) (node (node (lf 1187981) (lf 8412724198492798189612) (lf 1187981) (lf 1187981)) (node (lf 34638576050203) (lf 126457528238156) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708908190) (lf 6493929530858903093260) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 900814488306286599)) (node (node (lf 4228112407) (lf 125356405981236) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 8486529214475047567450) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282196226605860044872) (lf 108863999754260) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 13422911560)) (node (node (lf 10847144907794593103878) (lf 15435874358) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 134701181108260) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007221) (lf 7453250308979743342630) (lf 2007221) (lf 2007221)) (lf 131948912394251)))) (node (node (node (node (lf 1106053) (lf 9150395794262824747036) (lf 1106053) (lf 1106053)) (node (lf 101166882275464) (lf 136347495776310) (lf 101166882275464) (lf 101166882275464)) (node (lf 112713566560397) (lf 1103512762401538096) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007277) (lf 882798992432857130) (lf 2007277) (lf 2007277))) (node (node (lf 112710479126669) (lf 94565113970732) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702701) (lf 8855355999663247949896) (lf 11879702701) (lf 11879702701)) (node (lf 5973385289) (lf 891813890416492552) (lf 5973385289) (lf 5973385289)) (lf 3178821)) (node (node (lf 5704687637) (lf 1080962874132054068) (lf 5704687637) (lf 5704687637)) (node (lf 12953575599) (lf 14227947604) (lf 12953575599) (lf 12953575599)) (node (lf 1035953273856082082) (lf 6494019602851450667020) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 900818890849321012)) (node (node (lf 105563720745104) (lf 8855473082258443518004) (lf 105563720745104) (lf 105563720745104)) (node (lf 12027628456416746422278) (lf 1117019159479009382) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16175194343) (lf 6272631657866327261206) (lf 16175194343) (lf 16175194343)) (lf 1080976068271767563))) (node (node (node (lf 872488965) (lf 9150485866255372320796) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 131953878499386) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 1103512763877933126) (lf 7449731147) (lf 7449731147)) (node (lf 3318163) (lf 1071965575314260038) (lf 3318163) (lf 3318163))) (node (node (lf 385031) (lf 8043681230626878980140) (lf 385031) (lf 385031)) (node (lf 3691421747) (lf 136352864600136) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 8191246156226359771144) (lf 1794139) (lf 1794139)) (lf 3277151)) (node (node (lf 50031738740763) (lf 7527172400960118521908) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 1035944469642133588) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 7453340366678639755276) (lf 61029942616135) (lf 61029942616135)) (lf 109955995058183)) (node (node (lf 15235080355) (lf 13422362678) (lf 15235080355) (lf 15235080355)) (node (lf 57729259987013) (lf 1103512759717183496) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129386946608) (lf 909809593470238742) (lf 62129386946608) (lf 62129386946608)) (lf 15436144742))) (node (node (node (lf 882795696314450053) (lf 981870487788011548) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1062946280693907620) (lf 8265042170506912530496) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553310987325458780586000) (lf 630578721601978376) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260687) (lf 909834883848290372) (lf 3260687) (lf 3260687))) (node (node (lf 1433759) (lf 954857686116761644) (lf 1433759) (lf 1433759)) (node (lf 1098979476296319140) (lf 9150620998433449492552) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12913153249393756454942) (lf 855760899175251980) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 900805696709787676)) (node (node (lf 8043618171440365453450) (lf 918833287144243252) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55530505183301) (lf 131956697071716) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 792723697592205332) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1026922978950807610)) (node (node (lf 99517413499043) (lf 1117004865827602486) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729796874249) (lf 134703328296980) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007251) (lf 101165405372442) (lf 2007251) (lf 2007251)) (lf 123154362876000))) (node (node (node (lf 1138699) (lf 8043591158634331406380) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 131954281152576) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 7231817306008113594376) (lf 46734814781461) (lf 46734814781461)) (lf 3260711)) (node (node (lf 1450129) (lf 8486529189186280128556) (lf 1450129) (lf 1450129)) (node (lf 32438948806682) (lf 8486484170782192386124) (lf 32438948806682) (lf 32438948806682)) (node (lf 6510329944) (lf 675616915288408076) (lf 6510329944) (lf 6510329944)) (lf 954857684640038923)) (node (node (lf 1302679) (lf 136351522422836) (lf 1302679) (lf 1302679)) (node (lf 112713432342661) (lf 1035947768177016922) (lf 112713432342661) (lf 112713432342661)) (node (lf 60480320978986) (lf 122058139484180) (lf 60480320978986) (lf 60480320978986)) (lf 1026930672914726919)) (node (node (lf 15503515811) (lf 1008926169741606966) (lf 15503515811) (lf 15503515811)) (node (lf 120410282221763) (lf 1103486373450989606) (lf 120410282221763) (lf 120410282221763)) (node (lf 7986798647) (lf 891813892429758502) (lf 7986798647) (lf 7986798647)) (lf 6641602571436743295004)))) (node (node (node (node (lf 1597573) (lf 10469425180) (lf 1597573) (lf 1597573)) (node (lf 58827831894059) (lf 7822320309438543102010) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713499443340) (lf 134703731900490) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577716415) (lf 101166881767472) (lf 16577716415) (lf 16577716415))) (node (node (lf 112711552966797) (lf 9150422824656682041388) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607919) (lf 8265096218100487585864) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120967257) (lf 7305766411889671651336) (lf 8120967257) (lf 8120967257)) (lf 3162439)) (node (node (lf 10256632915856606773254) (lf 837768493851426868) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864796144299262110) (lf 8412697198885266473044) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57181383442468) (lf 7453250294686092181516) (lf 57181383442468) (lf 57181383442468)) (lf 12080701492)) (node (node (lf 123158188490896) (lf 9150666023434607001652) (lf 123158188490896) (lf 123158188490896)) (node (lf 113812943986883) (lf 134699301371912) (lf 113812943986883) (lf 113812943986883)) (node (lf 16175194287) (lf 7453250300183650320406) (lf 16175194287) (lf 16175194287)) (lf 14228185172))) (node (node (node (lf 1409392645) (lf 9150503880653881835548) (lf 1409392645) (lf 1409392645)) (node (lf 26391299309604) (lf 8486511182484352008250) (lf 26391299309604) (lf 26391299309604)) (node (lf 14966972619) (lf 16442523728) (lf 14966972619) (lf 14966972619)) (node (lf 3227913) (lf 12348883024) (lf 3227913) (lf 3227913))) (node (node (lf 81605370723245044590002182) (lf 900814490588217388) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550840499) (lf 8855419050058031251528) (lf 12550840499) (lf 12550840499)) (node (lf 51683154018330) (lf 972852292208951304) (lf 51683154018330) (lf 51683154018330)) (lf 3228009)) (node (node (lf 85232590957989897410068490) (lf 8265042163909842763828) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 123159932829786) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 909804097522712588) (lf 131407143526599) (lf 131407143526599)) (lf 116557292929078)) (node (node (lf 1351717) (lf 1035937872303685686) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 1103478675124649996) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507124990128) (lf 6493992588950267789338) (lf 132507124990128) (lf 132507124990128)) (lf 16107233392))) (node (node (node (lf 319495) (lf 8486529180390187106332) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 9150485886046581620800) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 882780298318872584) (lf 1728595) (lf 1728595)) (node (lf 3277079) (lf 972885278631592004) (lf 3277079) (lf 3277079))) (node (node (lf 1187857) (lf 126455380754476) (lf 1187857) (lf 1187857)) (node (lf 34638307680279) (lf 116561923440716) (lf 34638307680279) (lf 34638307680279)) (node (lf 1576312102422429726) (lf 76971182817292) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 981870490002604060)) (node (node (lf 1946370068) (lf 8265096207105371308084) (lf 1946370068) (lf 1946370068)) (node (lf 97926090784102505085681668) (lf 136354877866086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642343) (lf 792726996127137812) (lf 66528037642343) (lf 66528037642343)) (lf 918839882200645643)) (node (node (lf 15369347237) (lf 1026937269984591926) (lf 15369347237) (lf 15369347237)) (node (lf 119310502125705) (lf 134706147213332) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023603) (lf 828753601907441700) (lf 2023603) (lf 2023603)) (lf 1117015861950873696))) (node (node (node (lf 614411) (lf 810742498040643628) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 8855464081656258527296) (lf 12819226795) (lf 12819226795)) (node (lf 46734747664404) (lf 6272631650169745866760) (lf 46734747664404) (lf 46734747664404)) (lf 3195179)) (node (node (lf 1812127763) (lf 9150620983040286703660) (lf 1812127763) (lf 1812127763)) (node (lf 102816351084699) (lf 8486529206778466173004) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101313240) (lf 6493947545257412608012) (lf 15101313240) (lf 15101313240)) (lf 981879282806915083)) (node (node (lf 12819095707) (lf 981883681927544884) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 1026943867457142880) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177933) (lf 107757508788244) (lf 16175177933) (lf 16175177933)) (lf 1035937874786959432)) (node (node (lf 12416508069) (lf 1026943867054456886) (lf 12416508069) (lf 12416508069)) (node (lf 981896882577490058) (lf 1103478677137915946) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2039929) (lf 999900283486847014) (lf 2039929) (lf 2039929)) (lf 8412490002516081475612))))) (node (node (node (node (node (lf 286725) (lf 7379508363183486566428) (lf 286725) (lf 286725)) (node (lf 12416589989) (lf 1035953265466703926) (lf 12416589989) (lf 12416589989)) (node (lf 42336231399437) (lf 1103489672657010736) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121024600) (lf 909828291207708714) (lf 8121024600) (lf 8121024600))) (node (node (lf 1155085) (lf 918828887084285996) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 9150666030031676768320) (lf 1450033) (lf 1450033)) (node (lf 134154714497220) (lf 747672310303211528) (lf 134154714497220) (lf 134154714497220)) (lf 3244337)) (node (node (lf 14161240211) (lf 954862082686631988) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 9150621000632472748108) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 8781343810401557757964) (lf 7181492323) (lf 7181492323)) (lf 94567328989228)) (node (node (lf 12953313437) (lf 8855446060660679245876) (lf 12953313437) (lf 12953313437)) (node (lf 7822338331541218279556) (lf 9150666047623862812768) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1080994217999302828) (lf 111056043720724) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 954875280248963148))) (node (node (node (lf 1335435) (lf 9150422815860589019164) (lf 1335435) (lf 1335435)) (node (lf 102816082649251) (lf 900822187169611834) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695823) (lf 1103490773510832196) (lf 1695823) (lf 1695823)) (node (lf 15973728446) (lf 104465953521726) (lf 15973728446) (lf 15973728446))) (node (node (lf 7527046286980775231620) (lf 8043645201829859950636) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132503030833297) (lf 9150539933640156676168) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930377) (lf 882780299124572168) (lf 136904298930377) (lf 136904298930377)) (lf 3342663)) (node (node (lf 5972877333) (lf 105565196386356) (lf 5972877333) (lf 5972877333)) (node (lf 532528) (lf 1008922871877861460) (lf 532528) (lf 532528)) (node (lf 1099008066820260036) (lf 828759097855049740) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1026919680415924276)) (node (node (lf 3615787041520735256611) (lf 954868679756480566) (lf 3615787041520735256611) (lf 3615787041520735256611)) (node (lf 8486430125394151096454) (lf 134702523547656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856913489) (lf 101165136936982) (lf 62129856913489) (lf 62129856913489)) (lf 116557293109332))) (node (node (node (lf 4630814725) (lf 8855392004271011168284) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 9150620990736868098106) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978770998051014) (lf 6051162634893771505672) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3244301) (lf 130854232637544) (lf 3244301) (lf 3244301))) (node (node (lf 1695889) (lf 918828889097732140) (lf 1695889) (lf 1695889)) (node (lf 837768498751226002) (lf 9150593976835685220424) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122060489244874) (lf 675616911396077580) (lf 122060489244874) (lf 122060489244874)) (lf 3309935)) (node (node (lf 120407060603027) (lf 9150485879449511854132) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235342531) (lf 125359358771296) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 855766396733407252) (lf 131407143297191) (lf 131407143297191)) (lf 131950724382774)) (node (node (lf 55528357404677) (lf 13690830902) (lf 55528357404677) (lf 55528357404677)) (node (lf 57729796874309) (lf 134700240912404) (lf 57729796874309) (lf 57729796874309)) (node (lf 974899) (lf 828755800259641370) (lf 974899) (lf 974899)) (lf 16644137080))) (node (node (node (lf 1630343) (lf 9150620974244193681436) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 8412670166292385923136) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 74773770174472) (lf 14295916739) (lf 14295916739)) (node (lf 3293467) (lf 108858631127110) (lf 3293467) (lf 3293467))) (node (node (lf 5435957257) (lf 981879283881033772) (lf 5435957257) (lf 5435957257)) (node (lf 16711688377) (lf 9150539935839179931724) (lf 16711688377) (lf 16711688377)) (node (lf 15101321375) (lf 5682272791614206427148) (lf 15101321375) (lf 15101321375)) (lf 810742499986800684)) (node (node (lf 2080595991) (lf 9150539922645040398388) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853827) (lf 8486511200076538052698) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500738633) (lf 972874282441244692) (lf 66527500738633) (lf 66527500738633)) (lf 954873081225707592)) (node (node (lf 125906229436549) (lf 14630469686) (lf 125906229436549) (lf 125906229436549)) (node (lf 118760746303624) (lf 1103490771363348516) (lf 118760746303624) (lf 118760746303624)) (node (lf 2040053) (lf 792723701350400036) (lf 2040053) (lf 2040053)) (lf 1117018061242564708)))) (node (node (node (node (lf 286739) (lf 8486313007608072929308) (lf 286739) (lf 286739)) (node (lf 101166882275492) (lf 126450951569462) (lf 101166882275492) (lf 101166882275492)) (node (lf 42336164282380) (lf 1103500667773452336) (lf 42336164282380) (lf 42336164282380)) (node (lf 1121531563521802424) (lf 1071957877793341482) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 81000833945388945089052676) (lf 1008900880973873196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124826914795126800) (lf 8265060189303468556360) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769429) (lf 765686710423339016) (lf 66526963769429) (lf 66526963769429)) (lf 3244351)) (node (node (lf 3557007381) (lf 1026919677798301748) (lf 3557007381) (lf 3557007381)) (node (lf 11732417495893935505438) (lf 123159530176596) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15369789603) (lf 738667311682322444) (lf 15369789603) (lf 15369789603)) (lf 98965375074356)) (node (node (lf 15100780689) (lf 8855464075059188760628) (lf 15100780689) (lf 15100780689)) (node (lf 8412670172896167501956) (lf 1080989262411546724) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 110620845065368920025317422) (lf 118754235842580) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1026932874555457612))) (node (node (node (lf 1597603) (lf 109961632350236) (lf 1597603) (lf 1597603)) (node (lf 837764100167843978) (lf 9150539925943575281722) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449747535) (lf 134703462613062) (lf 7449747535) (lf 7449747535)) (node (lf 3227907) (lf 108863999836230) (lf 3227907) (lf 3227907))) (node (node (lf 253963) (lf 7527172396562072010796) (lf 253963) (lf 253963)) (node (lf 132504104607889) (lf 126457259802696) (lf 132504104607889) (lf 132504104607889)) (node (lf 136354006204616) (lf 7453376393276635529224) (lf 136354006204616) (lf 136354006204616)) (lf 3342673)) (node (node (lf 5905743880) (lf 8486367063997741006900) (lf 5905743880) (lf 5905743880)) (node (lf 12953526449) (lf 1026937270387376212) (lf 12953526449) (lf 12953526449)) (node (lf 1099008066820014244) (lf 101164465651724) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1080962875944468532)) (node (node (lf 15235063971) (lf 1080969471201902646) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 134699301863432) (lf 1646665) (lf 1646665)) (node (lf 62129789796432) (lf 7969876227838769135638) (lf 62129789796432) (lf 62129789796432)) (lf 15033491552))) (node (node (node (lf 11074117765) (lf 10469851164) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577741) (lf 7822320312737077985344) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418185) (lf 7305541231908302716936) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162383) (lf 7969885260326791331908) (lf 3162383) (lf 3162383))) (node (node (lf 1302663) (lf 8265096202707324796972) (lf 1302663) (lf 1302663)) (node (lf 29140413874196) (lf 9150611991234194735176) (lf 29140413874196) (lf 29140413874196)) (node (lf 1826911) (lf 765688905285664780) (lf 1826911) (lf 1826911)) (lf 3219847)) (node (node (lf 6862900449933387776138) (lf 8265060178308352278580) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1613893) (lf 136354475212896) (lf 1613893) (lf 1613893)) (node (lf 1071983720075411622) (lf 792718200033984532) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 12483387450)) (node (node (lf 11611185315) (lf 1035940071326974006) (lf 11611185315) (lf 11611185315)) (node (lf 57729259970569) (lf 134701985955860) (lf 57729259970569) (lf 57729259970569)) (node (lf 64877763379250) (lf 7453250302382673575962) (lf 64877763379250) (lf 64877763379250)) (lf 1026943867054456843))) (node (node (node (lf 13490004101) (lf 7527082324569524437036) (lf 13490004101) (lf 13490004101)) (node (lf 7449468967) (lf 125357211287616) (lf 7449468967) (lf 7449468967)) (node (lf 981901281160872082) (lf 675614716265152520) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162407) (lf 118754235842640) (lf 3162407) (lf 3162407))) (node (node (lf 11879456909) (lf 8486511174787770613804) (lf 11879456909) (lf 11879456909)) (node (lf 32439015923739) (lf 136353133035596) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 828744804203675660) (lf 1843297) (lf 1843297)) (lf 900814492534374444)) (node (node (lf 6375596055) (lf 126455917625396) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 1026940568922259546) (lf 125908377182403) (lf 125908377182403)) (node (lf 13282196226605860028488) (lf 111063023042580) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 981894679258415176)) (node (node (lf 10847144912192639614982) (lf 868406) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979639883) (lf 1103512761596231716) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023543) (lf 828759099599880230) (lf 2023543) (lf 2023543)) (lf 136348770959466)))) (node (node (node (node (lf 1138821) (lf 900805692213346332) (lf 1138821) (lf 1138821)) (node (lf 101166882259080) (lf 1117024657037197366) (lf 101166882259080) (lf 101166882259080)) (node (lf 130305886871693) (lf 134702926594110) (lf 130305886871693) (lf 130305886871693)) (node (lf 1999084) (lf 909820588586516522) (lf 1999084) (lf 1999084))) (node (node (lf 112711552868493) (lf 1116987273641377836) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849709) (lf 9150503904843137646664) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120901717) (lf 101164197216264) (lf 8120901717) (lf 8120901717)) (lf 3195205)) (node (node (lf 46732801187861) (lf 1116991671687888948) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575583) (lf 131955623329876) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 828755799320117260) (lf 1876069) (lf 1876069)) (lf 918833289358835764)) (node (node (lf 123155906789520) (lf 9150620987438333214772) (lf 123155906789520) (lf 123155906789520)) (node (lf 98531217785703672605851654) (lf 9150666050922397696102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192058063) (lf 6493992586751244533782) (lf 132507192058063) (lf 132507192058063)) (lf 1080976070084001868))) (node (node (node (lf 1409359877) (lf 7822338307344378200092) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 136351925076026) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 134703731048522) (lf 6375989319) (lf 6375989319)) (node (lf 3326211) (lf 972888582535184458) (lf 3326211) (lf 3326211))) (node (node (lf 385055) (lf 8265042159511796252716) (lf 385055) (lf 385055)) (node (lf 3959857203) (lf 8265123239698251857992) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 891787499989942280) (lf 52232909840411) (lf 52232909840411)) (lf 3318163)) (node (node (lf 50031738707987) (lf 7822320306140008218676) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033746499) (lf 9150621005030519259220) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 7453367388276404027404) (lf 61029942616103) (lf 61029942616103)) (lf 109960223064118)) (node (node (lf 12013887651) (lf 981894675969933366) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 134699569807372) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192107185) (lf 82470352060438) (lf 132507192107185) (lf 132507192107185)) (lf 15435874315))) (node (node (node (lf 1105927) (lf 9150566931048665137180) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907596) (lf 8412616123096857378880) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901283135817486237712) (lf 675614712372822024) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293455) (lf 972885277557784644) (lf 3293455) (lf 3293455))) (node (node (lf 1695903) (lf 9150539918246993887276) (lf 1695903) (lf 1695903)) (node (lf 134152768102578) (lf 1080973869248757832) (lf 134152768102578) (lf 134152768102578)) (node (lf 1576312652513886238) (lf 882782497342128140) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 918820095219302428)) (node (node (lf 8043618172539877081226) (lf 9150503893848021368884) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042054213) (lf 136354743648356) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243941) (lf 101166075904020) (lf 62129454243941) (lf 62129454243941)) (lf 102263910383674)) (node (node (lf 125906229436579) (lf 14227767350) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745161) (lf 134703462531092) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007219) (lf 882790194729222170) (lf 2007219) (lf 2007219)) (lf 1080987064931844192))) (node (node (node (lf 106507) (lf 8264952087519248678956) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 136352327729216) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 7305604282303086018568) (lf 48933972254741) (lf 48933972254741)) (lf 3309863)) (node (node (lf 1204243) (lf 1026915280154820652) (lf 1204243) (lf 1204243)) (node (lf 105015911276715) (lf 9150566957436944203852) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510329936) (lf 6051225687487578062860) (lf 6510329936) (lf 6510329936)) (lf 11543830572)) (node (node (lf 1564831) (lf 8265123228703135580212) (lf 1564831) (lf 1564831)) (node (lf 125908377215173) (lf 9150621008329054142554) (lf 125908377215173) (lf 125908377215173)) (node (lf 60480320782378) (lf 12348882964) (lf 60480320782378) (lf 60480320782378)) (lf 1026930675263766600)) (node (node (lf 15503581351) (lf 1035947767908483126) (lf 15503581351) (lf 15503581351)) (node (lf 120410416439491) (lf 1103490771497566246) (lf 120410416439491) (lf 120410416439491)) (node (lf 2040055) (lf 909828290939273254) (lf 2040055) (lf 2040055)) (lf 774704901438930972)))) (node (node (node (node (lf 1204359) (lf 1026906483658768412) (lf 1204359) (lf 1204359)) (node (lf 58827831861283) (lf 109963645616186) (lf 58827831861283) (lf 58827831861283)) (node (lf 1062962225558880396) (lf 16443179088) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040845503) (lf 1071957878195994672) (lf 16040845503) (lf 16040845503))) (node (node (lf 6346382602072256233604) (lf 7379562415175108132908) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460909) (lf 8412670170690432434248) (lf 12953460909) (lf 12953460909)) (node (lf 8120901705) (lf 855758701360300040) (lf 8120901705) (lf 8120901705)) (lf 3211591)) (node (node (lf 86871553228934) (lf 9150422829054728552500) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 981901274113589332) (lf 1581121) (lf 1581121)) (node (lf 55531914428452) (lf 765688907835981836) (lf 55531914428452) (lf 55531914428452)) (lf 12080021515)) (node (node (lf 1335331) (lf 900822184887795766) (lf 1335331) (lf 1335331)) (node (lf 127007083520195) (lf 1103472077786349576) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040911055) (lf 855785094336987158) (lf 16040911055) (lf 16040911055)) (lf 14228217940))) (node (node (node (lf 2483134469) (lf 116558702215196) (lf 2483134469) (lf 2483134469)) (node (lf 26391299309580) (lf 8486529196882861523002) (lf 26391299309580) (lf 26391299309580)) (node (lf 16040714443) (lf 134706147213392) (lf 16040714443) (lf 16040714443)) (node (lf 3293449) (lf 130854232637520) (lf 3293449) (lf 3293449))) (node (node (lf 1187979) (lf 8855337969871575646252) (lf 1187979) (lf 1187979)) (node (lf 12148170915) (lf 9150566955237920948296) (lf 12148170915) (lf 12148170915)) (node (lf 50033282596890) (lf 999873890375827464) (lf 50033282596890) (lf 50033282596890)) (lf 3309929)) (node (node (lf 87421711769747) (lf 8412616116499787612212) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161584323) (lf 125358956118106) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 8781559983183671934988) (lf 131407143526567) (lf 131407143526567)) (lf 1105974)) (node (node (lf 29140078338083) (lf 109958276907062) (lf 29140078338083) (lf 29140078338083)) (node (lf 57730333745223) (lf 1103489670241091596) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175186096) (lf 828752501724708890) (lf 16175186096) (lf 16175186096)) (lf 16107044875))) (node (node (node (lf 581639) (lf 1026906484061798428) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 112163071557696) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 891787497707831304) (lf 6107603027) (lf 6107603027)) (node (lf 3293463) (lf 999906876395864132) (lf 3293463) (lf 3293463))) (node (node (lf 1140957193) (lf 11543593004) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 8043735291414593568844) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195727) (lf 972854491231715340) (lf 123710025195727) (lf 123710025195727)) (lf 1026906486276390940)) (node (node (lf 1946320908) (lf 8412670159695316156468) (lf 1946320908) (lf 1946320908)) (node (lf 97926681079912863791333380) (lf 16107044970) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243913) (lf 101166478606356) (lf 62129454243913) (lf 62129454243913)) (lf 1026926274868150283)) (node (node (lf 12148056197) (lf 1035944469373550646) (lf 12148056197) (lf 12148056197)) (node (lf 119310502109321) (lf 1103478675795738646) (lf 119310502109321) (lf 119310502109321)) (node (lf 1859795) (lf 7453250307880231714852) (lf 1859795) (lf 1859795)) (lf 1117015860944044043))) (node (node (node (lf 1155211) (lf 8855247897879028072492) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 9150611986836148224064) (lf 16040452267) (lf 16040452267)) (node (lf 48384216432660) (lf 6493992579054663139336) (lf 48384216432660) (lf 48384216432660)) (lf 3244331)) (node (node (lf 10403111059) (lf 1116987273641803820) (lf 10403111059) (lf 10403111059)) (node (lf 104466155454634) (lf 1026932872340865100) (lf 104466155454634) (lf 104466155454634)) (node (lf 1859683) (lf 828747003226963980) (lf 1859683) (lf 1859683)) (lf 981879286095626284)) (node (node (lf 14966579355) (lf 8855419039062914973748) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 9150612004428334268512) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177901) (lf 972885277557686292) (lf 16175177901) (lf 16175177901)) (lf 1117002666804314119)) (node (node (lf 11208532105) (lf 1035951066443415606) (lf 11208532105) (lf 11208532105)) (node (lf 981897982089117834) (lf 134701583564842) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528440295513) (lf 101166210678822) (lf 66528440295513) (lf 66528440295513)) (lf 8486276978811053899804))))) (node (node (node (node (node (lf 548869) (lf 7527082315773431414812) (lf 548869) (lf 548869)) (node (lf 11879620745) (lf 125351439925302) (lf 11879620745) (lf 11879620745)) (node (lf 44535388872717) (lf 1103490772168654896) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905775325369) (lf 101166478917674) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 42333143932933) (lf 954857684640120876) (lf 42333143932933) (lf 42333143932933)) (node (lf 62126769446957) (lf 7822338331533634011208) (lf 62126769446957) (lf 62126769446957)) (node (lf 134154915848388) (lf 747672311913824264) (lf 134154915848388) (lf 134154915848388)) (lf 3260721)) (node (node (lf 945853788618670227) (lf 12080037940) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35738356244535) (lf 1117004865827848268) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181459523) (lf 6272631652368769122316) (lf 7181459523) (lf 7181459523)) (lf 1080958476085461003)) (node (node (lf 15100797085) (lf 9150593965840568942644) (lf 15100797085) (lf 15100797085)) (node (lf 8412634141899923931268) (lf 1035953265735155812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 111057654333460) (lf 1957999) (lf 1957999)) (lf 13691314252))) (node (node (node (lf 1597579) (lf 9150449837458353291292) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 8855337977568157040698) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 134703328395332) (lf 5436465227) (lf 5436465227)) (node (lf 3162371) (lf 909834889216999492) (lf 3162371) (lf 3162371))) (node (node (lf 139275) (lf 8412580083304722071596) (lf 139275) (lf 139275)) (node (lf 12953460881) (lf 119860189937736) (lf 12953460881) (lf 12953460881)) (node (lf 1117015867454554312) (lf 7969876220142187741192) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3178833)) (node (node (lf 5972877321) (lf 8043645206227906461748) (lf 5972877321) (lf 5972877321)) (node (lf 106115691389105) (lf 8855446078252865290324) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099008066820260004) (lf 7453277316283856453644) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1035926879670681652)) (node (node (lf 11208532131) (lf 12885426230) (lf 11208532131) (lf 11208532131)) (node (lf 1035937878814244998) (lf 1103489669972656136) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129856913457) (lf 7969849206241004863510) (lf 62129856913457) (lf 62129856913457)) (lf 116557561544788))) (node (node (node (lf 9463472261) (lf 9150539909450900865052) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 1116994970223198266) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 6272523563778688778248) (lf 53331750412361) (lf 53331750412361)) (node (lf 3260685) (lf 882809985938522174) (lf 3260685) (lf 3260685))) (node (node (lf 1302667) (lf 9150503889449974857772) (lf 1302667) (lf 1302667)) (node (lf 1482805) (lf 8486529204579442917448) (lf 1482805) (lf 1482805)) (node (lf 122060489244826) (lf 693631310173995020) (lf 122060489244826) (lf 122060489244826)) (lf 3342703)) (node (node (lf 120409073885339) (lf 7822338320538517733428) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161633475) (lf 126458870415456) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 82468740972564) (lf 135805189808295) (lf 135805189808295)) (lf 900822189384204346)) (node (node (lf 10773132750418740527108) (lf 981896874993221686) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120437257) (lf 134701180551188) (lf 44535120437257) (lf 44535120437257)) (node (lf 811091) (lf 7010528444612839030810) (lf 811091) (lf 811091)) (lf 1026940568519524363))) (node (node (node (lf 1122313) (lf 1116978477548781596) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 9150539929242110165056) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 828744803935240200) (lf 14295916691) (lf 14295916691)) (node (lf 3178789) (lf 972886378143219782) (lf 3178789) (lf 3178789))) (node (node (lf 5436219409) (lf 8855419034664868462636) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261812) (lf 123158993305676) (lf 136352328261812) (lf 136352328261812)) (node (lf 14967070927) (lf 6051207673089068548108) (lf 14967070927) (lf 14967070927)) (lf 810742500255236140)) (node (node (lf 4228112411) (lf 119858847760436) (lf 4228112411) (lf 4228112411)) (node (lf 125907571876035) (lf 1008926170412744794) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642313) (lf 104465953177620) (lf 66528037642313) (lf 66528037642313)) (lf 954873081494143048)) (node (node (lf 8412526040113556504708) (lf 15033172022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118760746287240) (lf 134701180911652) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007269) (lf 909817290051633188) (lf 2007269) (lf 2007269)) (lf 1117019159478976519)))) (node (node (node (node (lf 548899) (lf 810733701947621404) (lf 548899) (lf 548899)) (node (lf 96768164659336) (lf 1117019159478976566) (lf 96768164659336) (lf 96768164659336)) (node (lf 43985633050636) (lf 1103503966308384816) (lf 43985633050636) (lf 43985633050636)) (node (lf 1121531563521802424) (lf 7453340383171314171946) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 81000834017446539126980612) (lf 1026915279751790636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124835161333678096) (lf 8486421118188385828936) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6510288981) (lf 7305703361494888349704) (lf 6510288981) (lf 6510288981)) (lf 3277119)) (node (node (lf 5704491029) (lf 1035926877187260468) (lf 5704491029) (lf 5704491029)) (node (lf 11732412989545260630046) (lf 125358553464916) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007363) (lf 828753600296828940) (lf 15504007363) (lf 15504007363)) (lf 864790093830291508)) (node (node (lf 15101075613) (lf 9150611980239078457396) (lf 15101075613) (lf 15101075613)) (node (lf 1630279) (lf 1117018059967381604) (lf 1630279) (lf 1630279)) (node (lf 13503521126143666798638) (lf 6272586621870053474326) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 112157300195339))) (node (node (node (lf 7158066364012550996100) (lf 8265042150715703230492) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 123157785346106) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5302214727) (lf 1103500669249847366) (lf 5302214727) (lf 5302214727)) (node (lf 3252619) (lf 972886383511928902) (lf 3252619) (lf 3252619))) (node (node (lf 385035) (lf 7822320301741961707564) (lf 385035) (lf 385035)) (node (lf 8855301943827497320592) (lf 13422641224) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136354476007624) (lf 891787498379329544) (lf 136354476007624) (lf 136354476007624)) (lf 3162463)) (node (node (lf 1269787) (lf 864790091615698996) (lf 1269787) (lf 1269787)) (node (lf 106115624272048) (lf 8855464092651374805076) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892455) (lf 101164465848332) (lf 1892455) (lf 1892455)) (lf 1116991672963498036)) (node (node (lf 11476983971) (lf 918844280247222326) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 1103500665089097736) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129789796400) (lf 891795194960723990) (lf 62129789796400) (lf 62129789796400)) (lf 15301927012))) (node (node (node (lf 13221601413) (lf 131951865233436) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 109964048269376) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192781) (lf 7453115184498247565320) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211535) (lf 891820485338775620) (lf 3211535) (lf 3211535))) (node (node (lf 1433735) (lf 8412670155297269645356) (lf 1433735) (lf 1433735)) (node (lf 3557064724) (lf 1035937872572366920) (lf 3557064724) (lf 3557064724)) (node (lf 53332690034767) (lf 792710503452540940) (lf 53332690034767) (lf 53332690034767)) (lf 1105931)) (node (node (lf 8043492070650799079562) (lf 8412634130898297126964) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 46734412128323) (lf 126459138850916) (lf 46734412128323) (lf 46734412128323)) (node (lf 1108012517094375590) (lf 101165404733460) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 981886982677020730)) (node (node (lf 12148056227) (lf 112157300195382) (lf 12148056227) (lf 12148056227)) (node (lf 57730333810761) (lf 16443179028) (lf 57730333810761) (lf 57730333810761)) (node (lf 2023669) (lf 765696604417376282) (lf 2023669) (lf 2023669)) (lf 1026943869671735392))) (node (node (node (lf 13490069641) (lf 7822230229749414133804) (lf 13490069641) (lf 13490069641)) (node (lf 7449600047) (lf 126456722931776) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 675614717875765256) (lf 1744981) (lf 1744981)) (node (lf 3211559) (lf 122052770775120) (lf 3211559) (lf 3211559))) (node (node (lf 1187977) (lf 1008900881645305900) (lf 1187977) (lf 1187977)) (node (lf 34088820293674) (lf 8265123241897275113548) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332690018385) (lf 7231799293808627335180) (lf 53332690018385) (lf 53332690018385)) (lf 900814488306286603)) (node (node (lf 6375858207) (lf 12080463924) (lf 6375858207) (lf 6375858207)) (node (lf 117111747322053) (lf 8855464095949909688410) (lf 117111747322053) (lf 117111747322053)) (node (lf 61030076604459) (lf 12348686356) (lf 61030076604459) (lf 61030076604459)) (lf 1008916274136809479)) (node (node (lf 10847144912193109417990) (lf 16107044918) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979607107) (lf 1103478676869480486) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121147495) (lf 855785095410728998) (lf 8121147495) (lf 8121147495)) (lf 1117024658043895920)))) (node (node (node (node (lf 1204357) (lf 918820090991263772) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 7379562422871689527354) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 134703329247300) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577847519) (lf 909820590197129258) (lf 16577847519) (lf 16577847519))) (node (node (lf 95118293049477) (lf 7379535393577343860780) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953460911) (lf 116561655005256) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769417) (lf 972878683709308936) (lf 66526963769417) (lf 66526963769417)) (lf 3227973)) (node (node (lf 46732801122309) (lf 7379535397975390371892) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819325103) (lf 136353669906516) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 7231889365801174908940) (lf 57731139018789) (lf 57731139018789)) (lf 954862086109429812)) (node (node (lf 123158188507292) (lf 1080962874132480052) (lf 123158188507292) (lf 123158188507292)) (node (lf 12027736546106405347334) (lf 1117024657037197418) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 132507192058031) (lf 828753600967917590) (lf 132507192058031) (lf 132507192058031)) (lf 1117004866834595916))) (node (node (node (lf 2483101701) (lf 8486421093999130017820) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 981886980462428218) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 134703731245130) (lf 7449731143) (lf 7449731143)) (node (lf 3178761) (lf 1071967774337515594) (lf 3178761) (lf 3178761))) (node (node (lf 647199) (lf 8412616112101741101100) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 8412697192288196706376) (lf 3959873587) (lf 3959873587)) (node (lf 51683154083914) (lf 909801896888844296) (lf 51683154083914) (lf 51683154083914)) (lf 3342687)) (node (node (lf 85231410240267290920763402) (lf 109963242962996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570617411) (lf 1117009263874359380) (lf 5570617411) (lf 5570617411)) (node (lf 57731273252903) (lf 7453376395475658784780) (lf 57731273252903) (lf 57731273252903)) (lf 109955995058187)) (node (node (lf 15235113123) (lf 1008916274136809526) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 1103472078054785036) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175186156) (lf 972859989864153110) (lf 16175186156) (lf 16175186156)) (lf 868363))) (node (node (node (lf 73735) (lf 8412724189696705167388) (lf 73735) (lf 73735)) (node (lf 1062944631225090188) (lf 900825485704495168) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461298454544) (lf 101164196724744) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3326223) (lf 999906875724660804) (lf 3326223) (lf 3326223))) (node (node (lf 1695919) (lf 119858310889516) (lf 1695919) (lf 1695919)) (node (lf 134152566751396) (lf 1117002666804592712) (lf 134152566751396) (lf 134152566751396)) (node (lf 12913153249393756454942) (lf 891789696731086860) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 954848892238331932)) (node (node (lf 1286173) (lf 116560312827956) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 15435907174) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 765703198936973332) (lf 66527500755045) (lf 66527500755045)) (lf 1080966174479351866)) (node (node (lf 12148121765) (lf 981901273039798326) (lf 12148121765) (lf 12148121765)) (node (lf 119310502125765) (lf 16442327060) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023651) (lf 882790196339834906) (lf 2023651) (lf 2023651)) (lf 1080987065200279648))) (node (node (node (lf 221195) (lf 8412526040109193527340) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 9150593972437638709312) (lf 16040468655) (lf 16040468655)) (node (lf 48384216547396) (lf 693629114774667272) (lf 48384216547396) (lf 48384216547396)) (lf 3326247)) (node (node (lf 1543675923) (lf 8855464070661142249516) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276699) (lf 8486511192379956658252) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510280784) (lf 6125012663782550487052) (lf 6510280784) (lf 6510280784)) (lf 11543085067)) (node (node (lf 1826975) (lf 8412697181293080428596) (lf 1826975) (lf 1826975)) (node (lf 117111478853765) (lf 1117012562409242714) (lf 117111478853765) (lf 117111478853765)) (node (lf 58830449360938) (lf 972881979022753812) (lf 58830449360938) (lf 58830449360938)) (lf 1026930672914726923)) (node (node (lf 1035923583015338118) (lf 119853881704502) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 927853687049044106) (lf 134701315325990) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712130791) (lf 101166210482214) (lf 16712130791) (lf 16712130791)) (lf 7527046286976412385308)))) (node (node (node (node (lf 1335431) (lf 1035913683047727132) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 8043681238323460374586) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129756131049612) (lf 134704671424600) (lf 129756131049612) (lf 129756131049612)) (node (lf 16510730462) (lf 891817192172601406) (lf 16510730462) (lf 16510730462))) (node (node (lf 7526974222789667537028) (lf 7527136367765052981292) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879686289) (lf 8486457146985404858440) (lf 11879686289) (lf 11879686289)) (node (lf 123709622493385) (lf 7969849198544423469064) (lf 123709622493385) (lf 123709622493385)) (lf 3227975)) (node (node (lf 86871553228934) (lf 7379562419573154644020) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362584112) (lf 8855419056655101018196) (lf 4362584112) (lf 4362584112)) (node (lf 57181383196708) (lf 7969759128750899150860) (lf 57181383196708) (lf 57181383196708)) (lf 981883684142137396)) (node (node (lf 2617548835) (lf 1116994970222805046) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 1103473177297993736) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911023) (lf 101165136740374) (lf 16040911023) (lf 16040911023)) (lf 1008922871206674439))) (node (node (node (lf 4630618117) (lf 8412670146501176623132) (lf 4630618117) (lf 4630618117)) (node (lf 24741830492172) (lf 8855464078357723643962) (lf 24741830492172) (lf 24741830492172)) (node (lf 14966972615) (lf 134704670769240) (lf 14966972615) (lf 14966972615)) (node (lf 3326217) (lf 999917876880851032) (lf 3326217) (lf 3326217))) (node (node (lf 1187975) (lf 9150485875051465343020) (lf 1187975) (lf 1187975)) (node (lf 12148170899) (lf 8412724213885960978504) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066907) (lf 74773770665992) (lf 122610245066907) (lf 122610245066907)) (lf 3342697)) (node (node (lf 102815008792731) (lf 8486403092794760036404) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235326147) (lf 126458467762266) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 693636807732150292) (lf 127008828350631) (lf 127008828350631)) (lf 1138742)) (node (node (lf 55528894275619) (lf 1080973869248479286) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166964745) (lf 1103490769752735756) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175169712) (lf 6272640667264605274138) (lf 16175169712) (lf 16175169712)) (lf 16107266160))) (node (node (node (lf 1122439) (lf 8855464061865049227292) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 9150503900445091135552) (lf 3288719399) (lf 3288719399)) (node (lf 6107586627) (lf 909801896485748744) (lf 6107586627) (lf 6107586627)) (node (lf 3195163) (lf 1071964470836527172) (lf 3195163) (lf 3195163))) (node (node (lf 3288473613) (lf 131952938975276) (lf 3288473613) (lf 3288473613)) (node (lf 12953526453) (lf 8265096220299510841420) (lf 12953526453) (lf 12953526453)) (node (lf 15101321435) (lf 999876089398591500) (lf 15101321435) (lf 15101321435)) (lf 85771235967004)) (node (node (lf 10537361549) (lf 8486457135990288580660) (lf 10537361549) (lf 10537361549)) (node (lf 97926681115941660810297348) (lf 16643981418) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755017) (lf 855777391849848852) (lf 66527500755017) (lf 66527500755017)) (lf 1116998269764829248)) (node (node (lf 15369412773) (lf 116555346772022) (lf 15369412773) (lf 15369412773)) (node (lf 118760746303684) (lf 1103475378200330276) (lf 118760746303684) (lf 118760746303684)) (node (lf 1859763) (lf 7969759141945038684196) (lf 1859763) (lf 1859763)) (lf 1117015862219309152))) (node (node (node (lf 1269899) (lf 9150395803058917769260) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 1035933474525855808) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 738665112659066888) (lf 119311307530437) (lf 119311307530437)) (lf 3309867)) (node (node (lf 12013723795) (lf 9150666019036560490540) (lf 12013723795) (lf 12013723795)) (node (lf 104466155454618) (lf 8855464088253328293964) (lf 104466155454618) (lf 104466155454618)) (node (lf 6913040483) (lf 7010456379322219577356) (lf 6913040483) (lf 6913040483)) (lf 1008900880973791243)) (node (node (lf 12819095703) (lf 9150566944242804670516) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 1035951066711900256) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676941) (lf 107759119400980) (lf 15906676941) (lf 15906676941)) (lf 1117002667811340360)) (node (node (lf 12416589991) (lf 123152416636982) (lf 12416589991) (lf 12416589991)) (node (lf 1679437) (lf 134701583761450) (lf 1679437) (lf 1679437)) (node (lf 66528373178456) (lf 1071957877524906022) (lf 66528373178456) (lf 66528373178456)) (lf 774704904928591900))))))
set_option maxRecDepth 524288 in
private def p27847 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39d62f28ea68d9b39d453a46cb88523ce2364c0751e7d1b1e1e88eb28c231794308406b80ae01aa09bc077026d07a602d81e8811f01d4047422180f2088209cc077027104ee03b813a872b01741ca408b80ea022a1c9c05d07250e6602e8398872f01741cb41ed80b607b20f8c05b03e107be02d81ee8237016408d408d80ea0232362c44f081118b6364862c8d771b2435d466b8d9219aa360c6cb1e51189e36586268d7f1b2c36046918d221b1a35ec6910d7d1ade34886b68d5b1a4435646998d221a6235ac6b50d891a5635a86bc8c571b3431546698d9a1a5231ac6cd0cd1004631a80108c6318c4008462d8c5a0042315c62b0021189e31380109e93016c7a44f1d82ea3c72767c0811d9d3b2e0408eca9d9b02047664ec189f23b0247bc57f11ed183e2f2860e814b01f405240a180fa0282293c5e70a4d0b5e2f582d69d0f018c74343f781060fda1fdc08307f507de03181f6845f020411742278102089a114c081045108ae040822a845b020411644838bd2120a1d2c065074901c602f8070813f01f404f409d80fa0272051c07d0145047e030811e8a4b179c292452d8bce14b2294c5e70a5114ae2f3852a890f17a424344818bd21202242c5e909090b562f582d485b317ac16c42d38bd60b4a306c5e50c193a1603f8e84829f01fc0a7414d80fe05320a9c07f02a50e9e03283a6875301941d44f578bee3b5a756c5eb1d593aa61a08ea88d5f012c3574e7780c639da7aac57f0c293c1630a857f05be079a08ec061023904860308173024119ee782867a9ddf05dc27c8194875701941d5467184d6059c1758eef061e19c4364868c9e4b17643114e9180560e2a08ec17302391ace0b980d889af020474841eb80b607aa05dc4d701763c9435946538ca602ea33ac675011d3d4e14b80d89ea30a6406c4f4f8b5211527a6c69b0c6d3d2e32f869c8d871b0c05d4f4984ca3bba7a2c08104e203621fcc08307f1193602b80bb0c9a1b2c31b806b000a3bca152c2a501b11a7e07981948ca302ec32686510d961b2431b869f1e8a0e4a1fec08307f93d1e031827301b13d0e0b380771e853d16003806a9e8703ec16e86589e8303b42114f339e660ff279fc033011d3cf631d867c9e77038c217862e9e6f109c02b83351e6d3ce602b8f3787760e5279ac6a708a93cce01080d89e6303b42df46578cae02ea797c0bb0c9a1b2c31b806a9e5b18ec355462f8782015c3174f2b85da1732794c64d01753bce77981ea9e0718ec34246c39e0607ba347c6c30d1d3bee00880bb1df618aa33fc6b50cfd1a5e36486968d4b1a4435246758cea02ea327c64f01753a6e05d84571d36193210fc2eb043d2bee5b583eb15f53c9e03c821e8c971ab4348864a8c9319fc35a86489087210c4b0810f101d210e086811310853c9636186529e47117424a84788cab195405d4f21856a0b2a78fc5570c0118ce074863282ff01840bf811c9e3b0ca407781928cf31b2c33c4f1b8d9219c231dc6c90c75196602c80bb0cb2046a78cc2b505913c4633d8f050519190e36686428d031a041464f039e0619c2780c05b1e2119d632686cb0c8119b606f8239051918ce03e8047013918a633686750c5218cc31b86a31e013c5e32880ba8c5f02ec32686510c5218bc31b869f1e033c040354f158d921a7a789c6750d6a1a8a788c1a303d53c3e0bf8f0d80c20482785c33507313c26045828b1e0f190c782c6cd0d05196632c8f038d921942344c6330d113c0600383948cc71b0c3314ef99df219b277fc6cb0cd9197e366865e8d371b2c34d4efd81761944317869f07253bee366864e82a301fc0a84ef98d9618da778c0811de13bde31986749deb14042b84ef38cea02ec31986549de309ec1154eef834607a2776c28b0d0302ec34086cb0c99055603f81549dd7164c3104ee98bd20dbc2404ee7836206cc2f14ee58bea182e2f282e50c1518262f284a30c113b8e03783e29dc3024c2114edf8bde157c2ff4edd8262056a76dc5e50c153b662fa86209daf17943044ed585fe0c0416082289da73b442f1429b855a0a6c06c4ed1805200ac2894ecf836e09f41144ecd84f6089a144c28906493b2e13c82289d9315fc1bd84189d8f0d6c00886930d96189a762c01700560e120d5c1ab03520c0a761c2ff060602040d4827b04513b0621f8ea09d7f0c4417f4ebd810610e41a083fc9d7717ac16f82d296073aec58185550ac22c12581cb090aae2c0a75dcb0115fe156c57d4eb99d7232ec1dc8cb09d733acc65f83bd195d3ade146866d0d961a0275ac0c501aa0652759c3cf076e32d21d1c06507453ac602f80ef00e13abe350865b8d86196a756c2bb05a53aae06580d1005d06b60d581ad0bc53aa6032843907453a9e03286090bee0eaa47bc57b0b0623da752c5b70b7e09dc751c44301b13a860bb84ea8c1f17dc30746af81de017c1ee807083371b2c3574197833603040cb4611894a184274fc5e50bea183274ec0f3055d3a6e36586a69d3307940ea802e9d2f17c474ac49b0c053a4e1f584b69d2309f41154e8f87d615d2746c5d31d17160c30a4e8987d612f2743c5451ced3a16082814e9d072d2c2468b149d0317c43014e7f88ca119c0174e7d8c0617141644e7b850e16ca73cc2b7060e0bba73bc1af04f207da73aca4f092e29aa739c287047539c6226845115f1) (q (ReplayFast.packedGroup 6 0x1b6c7d285f10dd2020c0408d8f0daa352c36f4d8f99f615fc37086dd0ac218023d3c6f90dd2350436c87a704320adc03e808105e634540ac8d5c8f4f1e9c6b1c5f11abf12543014d578b0e18926a6c3570a31352e10c83eb1c09344e2bc86148e330aa42df470d89d61892374c2e50f8a1c64374870d0df133fe08982ca99f715ec847470d853a2f2c03e808104aa09442c081bb0e1a0b7c78c872c99eb127c240470d83761c323abc5610e6317c4300470d85be1cc42f88f190e191cc630085610f611ba638c82e50f8a01f404087310dd217c45e587570c02158414e875319cb076c1284bcb80fa020415190808f230acc3a0c10d05951ce615982ca8e331d346a082df046241e403e8015004a01fc19683290db21c6410c87390e8233fc67d86d719ea17a40fd8f0519ca02243c8474180fa04c41758d4d19a608d46b1473984321d0238cc329065a0054118807d0102009438c870d021a2f2c6668d5b011208e439c8f051aa11c6603e808100fe352c0988d131a9a333411c87189a9b1b5c69f810d0e3d1c6638c8d5f1aa20b740fd8d569a9733e46c78dc31b8e0b7411c8dbf03f636e23dcc2190f7133fe03e807f198e08d411b8d4d040a352a672cce519ee0b7467f4d1380fa020468981591ab533ee03e807f046e08cc67d508f810601f420f508d8a02146a845c08300fe137c2645089891a3fd2707c3eb0ae137ae24790749a8301f403f81609a7f020c03f90828e3334fc1948d448daf1b5c087810d0e311b5e36881130dad34fe6a082eb1a7d366e10c83eb1c1e366c16e8deaa10f140410c83eb0aed421622e848f1b77044c23c4cf580fa020403f8cf51b7208d46dd508388c6132a840c57d04a941fe10c82f29f8310bc7e0507d8bd6185283dc307064141e601180c7023d41de2468e80a0eb117423c5073809e0282838c21905dd06d60da81b70bc541be03c825d0ca941b6135816f1e2d41ae0768245014141a60bd82f90299419e079906582ea0362831c4110c294186079905f82ee036282ec4410751416e13882430352089a82cc17504ea0cac18d5057809201c2568c5650ac22b4282ac55b0abe155c565505388ba12e2828c5610a3d413e280851c8f1301447c74775a072036403f83028ec71dd43b183550f111dd61ab83510ee94136201840119a9412e143831ea09333740938cc4a08f03ac66d504588520eec7decfbd072d410e1198f26a08316a4788c56f1e21192611a808b0c923c9a81fc54503ed03ee0b280fb026d40f613a831aa07715bc2c75039810209ec06c503781ee03ec663503582060552819c051005d40c60d082371e4d40be04a82548cf70974145867b1e4d088612e81a104660882816c4370a660e5280bc439202d40ae0bd82f904f60c6a814c2f91d99409e12680ed0141409627f851aa0470b8c16a502185ca3a7a80fc1d705a540762ee8524a037118c774501988c6120280bc34107490e362bc85be87070e0c00d838ca02b0acc164501388c6120a808c2bb0605403e2318484a01b026c805c14702c1402615485b8a00f0dd4243500583be0b62752c0f309f605dc752500386f614aa800c48909f53ffe2ea86149ffb051c2634ffb85620b2a7fcc50d005d3fde1b884229feb11e47f9c5c30c053fc6286850b005d0a9623184c4852b0a541524fef8c4a3fb62cd85991fd13fae2cd80d89fd306340c380d89fcf12243014fe5850e08f27f1c37509013f8615185ba9fbf0ad41794fdd835208a27edc07b00ea3f4a7ecc07b00f23f427ebc2df05b13f562f686029fa7113c205461b8c360bfa7e8c5010aed3f3e22e84bc9f9b016c3518f151dee3c5c00481ea9f9701f407580d89f930ce41eb83a29f8f013c04f4fc587f20ff419d84229f87190c34e4fc1866a0f047dfc3951f7b3d340354fbb887e05c47d884bf031a13aa757c05908623abc08d4fb98072038c1e6806a9f6f34f429c8d369f6b011c04f4fb381fa0472210c58308413ec625f8e849f5f178c0d6802f0a16079a7d6c0e1007e101c0474151829a054408284c49e2308cc0d08f109f57173c30a4fa9806e01aa7d3c4b309d5150629d85410bc53e962f48614868b09d41574343868a0d0c2f14fa39df207aa7d0c5990c3d3e7e0ba831a9f3b0a7431946b380c21aca7cdc0d303253e660c1831a9f2f15ec30a4f9585d6059c09b4f9383063a8a7c8c33107253e3e19f83889f1b07ac00783949f1710fc1d5458d84be14d42d3858c9d470a0c7514f89887e0ea2046c40701193e1e06180c106353e1629b8d3a9f070e242bf841e9f030ce41d14f7f86720e127bec02d070d3dee15b82f09ef3001c1c94f778bca185275bc25f0a6a169c75b81ea9e6b1b0479a4f619ec20c6a7bac33907553dce27c8ed69ee314bc1d54f6f85d204da7b6c1ad03cd3dae77c8f489ed318ec0354f6788820ce41d24f658bd617941734f638a6e3c2c7804f618506187a7afc0d706353d761418f5b888203627acc36f08313c4612e8f1104413d0e18283209e7f0ce41c44f3d9e7a01aa19fc33f067a178a79dc24f0c2919f60e3866b0cf93c2606f803d04723c2279cc44d08113ca622e835108ed3c4e78d81e89e173c4c1ca4f0980ea3c2233ac0750ce93bce02d8ef28d87016c3614eb380f63cea314c05d0c5119c602d8670843f01e410f4ea784d63d0a218c4311e15) (ReplayFast.packedGroup 6 0x39c2d58e9a8c0f17bc30044d985661732208c539214900ee030805f007610446378c6c888f191433581c88823111c01d806107760f046da403ba1a6048c01d90f48723057c04f405588ba11da01dc03b21ce431c22390d302460eb402a90d90722432c8744391875a326a02ac607075a439402a87af21b2158c3dd90cb0c290156031805f215e1ecc65f8537190900ee01d844707720eec1d690e500be01546418c5280ab0eb422383b90776439402f802100260e1c62980bf002642ec050403b888e439c86980f7218e00ec208839100aa0ee41dd805f1972100c3c3405589f203840428075077210a41dd80cf00c6017c02a801f083e160c1148c871972323485e833504ca13640b6864e87230eb487280210026007c868832d0c2a32b41c383ff0b063c1407083b90776018c02f8055190e32441c88c7e995b03841dc83bb00c6017c02a8523190e32e46488c7f08060e42208c3ad0822326e872861488230344010841107ed0e460cf825f21e20e4432281191e25323e03a807b1a211b3e23685e2888f434c36784469907105c30a46cf8246019403086ce98eb0a1c1924c6b9c9e0f1c1e68e64989b0f3461246cf9b5e0f4c6d8444780be019486984471925136603c81a30c55111e032805f21f632c40308c6b01ee136465790d100be01940308c6b0652326c0b5806319060cb4647825f05ba43f407384470cb23a9c03a8c7502be3132223c05f00ca2ea42238427089232b43ea90c90c29136602f806521f632c41d684ed09f232bc65990df0d9e1f0487a84d9191e32d42b2855f0ace1ebc3d987bb040a1424865852689b3017c032806118d605b421580631906015412f80e709b2195a87ec06300ca017c641806118d6033405f8eef032632cc196832902da323c64d8caf04be039c16e842b0d9e196287dc05f00ca01840928c6aa1bf017c0328ba9075a128487a90df0c2943e62c1809ca1ef176424150b18bba12123e8d0b10fa143d6032805f21ea328465783c5196943d602f90f521b632aa87ac3b3075e4362879c3c5195d436e1dc90daa1e308e40474e4f9c9e392a877c5791b7d434e87890ef21a6017c63050f1a1de017c1dd83b918c943be032805f18b9438e0cf81e8a1c3086473c50c780be438486390e31929431e87083bb218d136635b84d8a1c3017c0328c9321c238b2874c7bb0ace1f02873c06500be43a436390ef21ce32ba877c3bd077e32fa874d0ef21d2439a877c06500be3ae466050ed83463bca875c3bf21d30f041dd8e6c9e03099478047ef8fde0a1c3af50e780ca399a341c6350d0519d62be86148723097c0cf82390cea023c1c886451e3607aa872c021002617a42f3838898a332dc2028c50a1c70f0471d50e187a638c2727c3d31c9d437e0108013071215fc1c250dd8b8a0b2a733d0dd07a20f4c73350dd9cc20f547324c5d98ba36041e98d82a1b70ecc65250d980be32fa86bc5090a4d43561da8e58a1a70f046c545518aa2175c2a650d1819a430a867c00b073143362c1809b0845432e01080130af615e41c350b18bf242c2864c0d1004215ec1fb50c780ca017c64983b919313efe00780051f7d43160668ee5218702fc0cc4c6f80ca018402f8c6f077231aa860c2b31b8542fe2bc8524a17b0eec1dc8cc2a177160430a50b9822611f285bc06500be0f9285acf03051942ce3d684990ed142c603280630b261542857c06500c642b6284854ea1573b642fa83271db542a612f8ef28c5318a40f550a7833e429613681ea9ed3114c33fcf690d55199602380e900e1192622083a48c8f0354187c0c50331087e25f815480070bac11a821f026e000c0068648843f1994331867f0c8e087c002808a827712d409d426f84de0c3a324c25d0c91428e02c816d0ca9428619482fca13f03ac0af809ca13b0d242f141f184ca07c2122c273048a06bc114509b8202047a84cc43d06920fda84bc5f113dd42567e2841ea0ff04c483f5093825e0bc2848d091021a044c41f50919016043c4ae50818bea3b5a83cc5931f0717e430f4eeb8bde17fa748c4a31dd1386e1aa8e078a021462702c5c308f137462e086009b8f05d481c4dc58b8e11cc28e4dbf8a1214926c8c5591b1f13fc28c4d4b857e0b5a3f8c5890fd314142b847df8b06026c12a47b986ce0de401747ab802e3a423d4c04f01491e9e20e807d01020a740eb82508f07075c16c474d86e2106a36ccfa300d51b567058d2f046a386a20ec74d083a1be40c786d90dd21b5409887b9010201fc6e2473f810601f401380151f06106a36ad08b0f55107639f82b70daa1e9c20e87ed0e16086469f87cb00fa01fc179813102c21b8a20ec6d50f4e1c2c39f82b70dd21ea46c78d911b7e1fb410c9071060a370c3f485f90c42161c2b985010fca15fc3f887df010601f4040841d1a960dc422887829b8717cc28285cc9b7f33ec6c74dbd8bf23baa6d5c5ed060a18826c8c08300fe116c22e84cb0f95363e37486d50e7e1e9c38587df056e363c3f882a90dd20cbc67987ec9b1f1e64040844f0fda352e10c8e0699e70c148384cef9a9633cc2008cee9a97100c2028daa99fb17dc76d47a78dd21b7e2fa8eda8db7113c27846d58e7e1be483c86e91a821e9c36a82b700fa01fc36d813105e633f46c88235046e0bc46e88dbd05ba07e46e046db8f4e34fc3d546d59a7e))) (q (q (ReplayFast.packedGroup 6 0x9be15d82fc843f05f410f417982fa3ec2056c57d0af6029c05680c5014602843d1801b07f502b62be857b014e0fe41fb87a300360292053c54d0fd60282039c04d03cd004e37d871d0de20ffc3db80130e0e16043c740138de601dc03a807b0dde340c03c8d1b002615f46298c8f00e6035c11582f90c4a01ec03a8595088234ec3da85371a6d01ce37986ef00e601d4379807900f61bbc68d857d18a616d2039c07500f634e40538d370afa01e468d80731a1206a4114827d04e216f2039c06500ea01e403d8d1b0afa314c64780771a0602b40398d3d1a7616f429a82711e8a429c115817902f619cc1748cf11a661a3c16e826e814f01d403c807b1a3615f4629838f191e01ec03a80a7189e017c0398fb70aa21ed2039c07700ea01ec68180791a3601cc13e80b182e20362053c0a7016202bc03d807507763e1431446ef8e3a1bec3db86f107fe1e2c37787068fc70fe41fb84630f9b0cec24246ef8e3a1bec3c586f30de20ffc03a80790af21f34062854d07ee00b400d833b0682079c68b8d191a0e34741d78ee30ddd1f3638e86fb00261e2c37986f107fe01d403c87e30f9a31c421e84391a3201d403c8d231a3a3454053800b000201d403c83bb00d618dc34d902d1a4131c6379807900ea01dc38e86f107fe004c37d878b0fc61f3467c90c90f6e01cc1fc814101b20a6463847cd80ee01d46298c8b01ae10f421c8229045600b40db83fb028e131c67b8d051a0217643e64c8b87f20fdc01683471ffa08b23f1c7e30e3a1bcc37d807500f21bc41ff8d1d1a4e006c64583f69a4f1bcc03a80791a3a1c7437d878b0de20ffc6938c8b887a10e468c8c8b1a2b311c68a8d35841616f2645c0a700020eec645806a9a4f01d403c807719f215e41fc83f7098600b419d81e71a2e341c6908517199a121484846ef8eee070c3774c8b814e02c431f86ad08ae13b475a47eb8032006c11480d707ed1f8e38e86fb0f16314c3db86f107fe1fac06b827d07ee0d043f147eb98a61bc41ff8229005a0fdc21e84390fc701ec03c85511fb21ed23f0c61f0c4a176417c84c68f2714e431446f38e3a1bec37980eb0f251f1e2e384bc8f271edc3c986f107fe028c03b807b00f21f1c0af8dcc8f8f0ffc050801918a608a413883ff0142011c026820e8def051c26446f38e3a1bec3db86f107fe1bdc06280e907ee00b400d833b068e0d043c9854d090a1c1c38e86f107fe02942bc81e70de51bde3db86f107fe1e2c83980a30142006400d8047009a1bdc1fb80d7087208a437987068f47051c381c4c70bc20c0a379c6f100ee01e42bc87030de6057c6dc46f387c61bcc3bb83510f451bce0e186f28e0701ec03a840c8def006c80783fa8a9b030c0628229005a0fda009c6fb0e3a01d403c80130fd61c0c2bc90d90fc1004e38e86fb00ea01e43e387e30a9a004c0dd823f0ded004e03b807b00f237340be80751a3615e4378879307fe01cc6ee8c7101da409c70b8e1520e6004c0238e1119160f1c28b877707c60a6421f80d898e301e403d85bd0b0e15d22a6c71d0df61f1c3c98c530a9a16d6061822903520aac077820e8a9b1c7437d879318a61f8c3e38579001202bc03d807518e2323c2a68d271b9606a40f382291a760124028827d189e34d469e8fb90a6a3e8a2a6c07700ea01ec681817d18a6323c2da82711a7634f41148535003e06dc3da8f45087e15326e5c07500f601dc681817d00e6083c02f85bd1b93110c13e80d898e3314c37883ff01420064023804d045209c410747e38e3a1bec378879307fe029c0058001016201dc03d807500f210ec1fb83f9005a006c19d8349068213043f18cf91b92372c05080e91b9e31c41d7806b0c6e1a6c1ca8fd98a0a15da3f1c07700ea314c1168229018609ec13e80a105fe34146808cf70bb61f3629c85530f691f1e378879307fe1c1e383858500f601d403c823f081a15dc0dd834d09fa14a23dec43f1f911e4e2c0857d0f1f3f643f146f78dee1e2e2be87bc8e071fac2be87028df71bec38e46f386ae1bca37dc6fb0f6d1d7601681f68eb7176c17e475186ae1032380c49f09f51bfe0a38c828df71bc4380807b00f23f642ba87f10aee161c3da85c71f061bec2668e930f8e3f6c26f87cc8df73e0c26685811d261bec7ed84df0dfd1d2676d8ed70a96152421f8fc903f614a2380c07b00f215d403d807500f208f42d4840a8de301ec03a80790e0216042bc857f0f1e1e4c37885750fe215dc2c387b50b9217e4310823d060a0a1c3ad90710e911c06865807500f21e2c2c1857b0e021f8c3f0823d050e1d7403b807b00f215d43f885770b0e1ed42e485f90c420bcc1888750a197437c86985832195437e03c807521b3070c11f50d39fb21c0a865cfd90f1d1d261888748a18f17dc30550a58946120482ac5d91dad3ed62ef854e9e27038c3144f0585760bfa765c43d04fa1682314cfbf0c5107c60d181f09d7315842ad8a3c9d4715842ad8b869d370d5c8274e678ac615742b38b8a9c9f0eec6354d1199363ae2656c30304863b0a363cc9b197e1b1c6604c9ba1d6399a648c5550ac615845694c8d959a4154563421f820a087a643c05f01d23a8a642c0e91f69320e23184c698ff178c19f8c6f8a2200ba636c48d0bfd314e0d78eca82ff01141e2851706b903f607e817e8f0f069c0fb464f84c2) (ReplayFast.packedGroup 6 0x14b40a391358bbe3b0a899c0f30b7d3ebe2488aa89b9f0dc421185250c66177c6e780651f5d44c626185e29f5f179c1b884230a4a14b42ee85d7009a3eba897c2a90de1449615580d8a2430aac2de5119812605826dcc1c31b71436e86d82cca06302140ae4f51859e0b2c2e585c508f6145c3004f1f822a44bc771cee31689243618282fc90130aac7a847518aca386a33ecd19206219f43a8890d0ff2206441f9111101129962fa861e921b346433e8751121a29944698ae193be44445964a659a020fa4570910114c92b8681783e915c23c7c883cef50b0e187c2fa89e32222235278fd07907d22cac8908b3095c341e44678ef50b0e18941829107063d233e57088cf1656276c04485f322321032486c67d0ea241e41f4896112ba257c4828839121a259241cc5f31e3d1d4668c903120f21d44892913110721ffc431885d06ae070c27f851ca2630fa48189079226241e4880885b22422182898d10108e3216c40e85050be60acc26c860308e20b2a892d03107d2203c880880aa0631e8c8068c8a8ea3346489290310ea1439608a90e5225f40047fa50319a3244941f49030a25b17d4895c4a51dad44a639c888ea24f1ce44e55031822a1ce481890ff13d144964b79079205e0ba41f4808720f24404891c989131e4486282911f8bea187c88ec5870ae1446e4aa894f121b17d4484861e810f21dc4a88087011224342068e81069a0d4424483df127925464a88607129d21de43b860710f1445e02680a4a22b445c044840d222a44661a686030c0212241e483df1539445e57081c305920acc4e1511583863bd4120858722270a142de51118386405257ec475209d217e1ab8fd1081a08dc74d4751822a0fa446e885f01121d445a8485f90be2bf284ec3472139443e09784c6a1ff070c1675031a202223a33ec91921fd021e7e883571dea09a42068e9b0112021c0d0867d206144068808ef4814f029c8054e17828e385a42fc8c5139e070c42f510d887a0362885c5d9098d44261ab80890819441e14285b8a1cb43947fa5105921a243c775c5571dd5440e16585cb08f544062c385b6a1ff0fdc87ec43d0b6d43ee0dd82c8a1eb321412c50f188d6052c2634d018622340286cc5db1d7d29fe3038a7ea0db41b47e88607132141b64c58fd9131140be1a0843907ed1d6e3ad8622852b3f6c14a4f23825e12ea757c17102ea0c0268ace8113c924262c38ef485473a04484429585e60a547ff8302852b0a540a7802b1a220ff214ac08305e60fc43818149054618542ea82fd052a02fc0c94295852a345414185bc85470a8c2df4d15852a40bc06c4d099cfe120a5b7c5610aca250a518cb5f1462126c5604b1d895e120a51ec5610ac62b5a51bc37d090928c624b8b4892f700ec3bf42f39a2a0bcc04d906d12f628c40aa8160946300a4015822f01ae0ff24bdc0d301aa43c24bbc02902a9246e2468b4490bf0acc1664575804215d2429c285064921360898f228aeb03441fe45538c2a173c30f42f39a2a41b44bd82f3109a25dc69c8ebd042e0fa448d8fd110a61f1c2ba85770b1213f42a98a3d0262216a429cb2f10be43d451f484d92ee34e475e821707d2246c7e88b6f0aea15dc2c484fd0aa62daa179d06d05e6214c4268217146204c47ef48539a2a41b41798a3710a62c7408a8f2092f716dc4bbc43d04fa43c23e3c7c70aed0bce68a906d12360bca2a9c5f90aa5246e0db822f01ae0ff448cc34921b106de0db8eae85e7085c1f48d0912363f44179891912ee04c4405491b923625ec40790f582623f3a878c22f005a0ff2875c491155d43a61589066a1cf12342488ac0a1cb12345a450df86e236fa86dc5cb08f1436619d85249a6f0c4469b506d9a32345430a8d370b9e0c64836861ea1a7158430250cba1ba1802839c5c70aed41b621e83fd20da0cec04a8422a0db0ff40109038a0d30dc46c85067825e0bfa822c4ff0aaa146269dc29d1a7540fe22e84d8a04b17d47d04d11887a0a842de46c79a221b1a806cfab1f413f6e18c8d009f6f039c79a4f85887a16ea68acf851a293ec613d8fe8947b3f442ba8a3f0b1228f27c2c09b02c240341f883f3028a050404d8f851f6209627c2c0831f093ec67d8829f1e893ec600f80cf045d3e160d481d91f093e8e06981988a5706a42954d159a2a385a7c2c22f019e00ba7b4c4a509f53b8e08a90889d5f06a42934e17898e174c30a4e1589162aba708c1150e71377608a84789b9f0dc41f14dcd895a13ea6e5c115059536e608a82ce8e2300ec3884d9183b614b269ec48b091a2b3269dc1db04b11d9601d87649a2f158c70d4d159a2e34cc68a4d39835e09e41174d378c4a188c2fc8eca9a67030c060822f00520532693c5e70c29348e2fa86229a3b122c2468ab29a2b0fc468a4d19854216fa68bc2f91a0134560418d0104f641a40bd801d01b134264ae8fd112c1341e23c8d058b960b2a681c27d0c490bce2bb85c90a020bcc48c4d018c2a173c3114cf7891612344a24c8f86aa1c42643c0e51ed1000e13080028c0f155c3034c7186a63642568c05b20d91ede07290448f1f05b4757478b80fa321a38ec03d21e11c1e1e090da827705a409d411b82da046a37dc55715a10236070808c8de709d483346f18af616fa218c05d08611bbe2aa90248d930a0481f467385be40122dac0dd0d91)) (q (ReplayFast.packedGroup 6 0xf3c20450df81a6060c76a4fb18afe437a6e2cfb10bba371287ec57f06f636fa191c3050645439688c80d8a1bb161c2d850c98ace16ca84fc4971d013d562f38f54a0db161c2d7500da02a402e0dd85288817113c044840a9fc30a1c2d847a38a1214a2053c7a3226e029a63fc5f918fd3f6e11c82ce9a6f0cec1fd4d018afe40725c6cb8d0ac2159c5644b8d971a159456a4b6d9a6e3402472c8e516da44444fb4fb186f63d062bf85249e6344444ff4ee3895e1202770c4a109f5373e0e1904e9b8b0dec2424d1184021542596c30305fe2b8613d82288a9b153457083fb06760d1c242808695c3021c53fc5e91f2d262e211863307c520de06a88368f9b070c3d2c7a50a3915363e6808708c6131c0a485e90c2a0c442a648d3a1ba180a3e6c0870f9a1bfc23184c70292234a3e6c0870dfe118c26381490f99234e2bd913303251f3641b87cd07ed20de06281928f4b0d3424244718912120a179c463052b01442424087810e11c4179857b1eee0a522a9c83711a50a5614a855320f21e92179c08707f60bcc48cc57912310bce14a855305e6234c5708960906f070c80a89de8a5714ac11445538aa644bc2a9808707f210f4394470393b61ffc44345758afa3f822a9c553052a29822a9c08708e20a54043855307d215d42c38ef5161d15d62bd90fd1b9d154e1fc843d0c4a0c1421e9113063d0a560438471010e20dc0438553052a15d42bd900d07fa0cec6e7859b005a08a4770801b08463cc404e45538aa61c0c83c808707f210f431283050642262a53cce810386224a4c5ca8314fe29e22a9c087131611c42a9498b810e20de812891b07f11c0e0438311106e189414a898a8aa7021c2a987030af60a545964703810e154c1fc83fb01ae00b417982290e05264622e8b428e073e842f685db07d213ec1818489025e37143018d1085e7021c17945538e06154a4c5c43d07f11c0e04384718af211c22a9c7030af63ddc2a9491b8af63dda2a9c553010e1c0c14a891b20f215d41f483fd005a0cec6e785870b3608a47708ef513162642770c57b0c2a1d6c2ea8fdb1dc21dd24c5c1151dc6262a6e7c3fd067615ec2ba80830c4a0c5c18c80d91e8216ea41bc3110c4a1d6c21e859b106e0ff22a9c96b07d22424381857b0aa5246e2bd90fc852b15ec14a4703810e0fa41fc83fb01ae3e84812802d0bb617b4381857d04520c0c097891b1a22180c24688d910be2b9a688cfcf1a21246e6e2891b16a937167e7860316e1349e1ab80549a232bd442f88e899170d5c1aa8a908a5714342954b3386ae11da596d0fd0aea020c1fe8fc5003603ac30a909f013a17541818fb105fd281e0288388931f04bc10b830292bb17bc301495186a2122c02a48d19b8a1732467c48d10bb070c73e42f39a220fe214ac29505e62172431c1131fe9217615087de906f00b4114480b82b210323ffc1c321191ff6075809c8e07021c38147fb8b9e17442a44703a1fa0fe233ec2b1060511c648c90fd07f9021e1f4867d0c2615f42bc857b205e021c83c87030fc21e94238883f1082206441c88468f4b2cb459989df10722cda238d07908e21e948838b308f4b41e44678ef50b0e187c2f6911511a111c64ae895f120a20e44b240ad8ffe276a043c67d0af615e42be861307d241e438187e1010e25bc056885d10ce181c43140ada1ca2c1c5c7910911f9021e33e857d0af61f843098703010e1e943fd857b0af20fa4056886110be20ea056d0790af602b41f4847110be1ff23f0c7a3191610f43f047fd906e20e440b4471a0f215e480584708ff741e42be83e90ff6200447d87a3042e3f623fdc0ad0ff641e42be83e91fa2181c10b87a30ff91fee2bc857d20161fea3d2c6130af61c0c83c85790afa0fa440587a490ef1e8c7f687e09017202c4aa885f131d202e405885f12a1202e40587a3042e41b23d2c87710fd15362bd90c90afa020c312875b087a166c2a680d88e0717d469190250c3e0fdc84c8347098e0bdc2f140878cfa15ec81785790afa0fa404381150e061e9487f91268e0704548948fd1042e1c0c097815a810f41e42bd85790afa281c043885f12a2446a680c3110eb5021e17480872245281e83c85790afa281c880887e940f15f42bc907910ed1ffe159909105951e96044811502b91ca615485bc8cfb020c68c867d07e60fc487885530b361ca43ff8b2b0f4a373c50380830eca3fe40dd9014940f020c39d913a8f4b19f459587290aa6166c1f88083140e1e9489d4a078aa6161c83c83e9140d2cae0a483191e4a131a503cef50fd22caa468c60711a1203e4f189db0c0e27723ffc7290aa6161c83c83e912c21fa44af47299a4e385c68c8729140e203c3ff885d22222082503c5530b0e385c1f490791dea26463f4885a8e5319f468c872907d22644503811521fe340278fc4892101340608a87391125281e08a8739140d26462a985871eee3bd408a8f1f13171ce45054729a0f20fc40418d0113161ca44c891051a460c5c18c913ba2660362882c6071331340683c83e91a0217ec880c5f50c3e161c77a91229a03340483c913b09f6122483c83e9220a44044c751059d02441289dd13b126224a4495892d091a3baa89dc8530de13fe6296852706fe3fe289cc2a9065d44de1f881470f46131c2f082ff04f608a488c801f1b8d373e1b88dcf0a4a) (ReplayFast.packedGroup 6 0x102423a9158822f07cc2a7410b8cfa117402a84790216045c2f9877d11c211741a6879f02ae0ba44f88dc30e663a241a78e93025e01dc26684d122d204dc2ed86610f4242bc30f862302c216742cf83191f951e863f38b688e671ccc582479f85620acc8b4911913a51df622e830f02ae0ba457c87dd0fb223c4899834f1d2604bc0b49169026e0ac41648b290cc117ce33e845d00aa0d3450982b3202a402c27e85090b9a17cc5c9467d861e2c5a0dec1bd167619f42468d148e67142488a467d861e2cec74b89d6892f125443141bd9eaa125c42681bc8cc714147ec85cd042e19f2230c4cd0c45117e2bc90d6837b0c3c0de849b1d0227520e0c4cd1e4506f618783ad02ae145417487a10f3e23345928adf07d6276415985f105960b240e081bd0cc6171c22f84610aee189c11b869306be1032331ce930b9a3a240b4850701f2198a24bcf55092e0c3c67b873312aa25144b28f2912fd1cce24b8f55061e33dc39982a30ede3ca474089008edf3a044814733892e0c3c67b8e811209125e7aa82e902ae0c3c24b876f0e661df455e8af50f03122c22584f68efb0c3c0ab89d11a3a1174174847900aa042c08b8351069e27043c0877d117e2b5c7498e8909a204dc3308b698c5a06f480a49d188ba2c1c54a89d309160acc02a8dc3069a2c14284900c8e6712344e887331d0212344da83510e6f3fcc23b473393a2117424682e900aa3a041ac8351069e1cdc39989bd110611e47448e930216134409b86611cfa2ca60de862c93a312344e88e81138d27462468e8100aa22144d7834d1dbe27342fc90ef13a211442b38e7b09e22ca44d1476f8ede2be456290c316d22e0c5c083511d2644bc3b8c4cd20f11dbe8ba849121ce42cc5468ab5116a1dbc3b883eb056617c422e8fcf05960b2474985cd01f2045c0de81690a0e198a594c4cd2279125e1878b29092e2a945728b23889644a224bd101092e275c84f8a98892f432424b89b1115e2a8415983eb059206ec839834d0a5a14a42bc850915461fc4591507387d6102420684ef046e41cc25b50c99d02277c4d8888707d6112c76f840909e227741a684cd0bf243bc89e89e1134a0a1c86451019386427c5434b2995be2ca44ec8a9b16322c942f883eb0c0644043004663826e18c63318630a2eb3a044e489b71e5227ca880c3c9220145a6596801921bd44ce57c90c316d23a245c150df82c203ac050452b8a5608a4860c019005a0e123e3c04b041d149656f8b19164a0fac3e341ab8a1a15fc292852706d606ac8b04b23953e125c5914b8194062e0486190c1170514362ef850d1659430e5b4845d165133de67b8945130e122c4b24cf7a18633dc24b8934a18724ec248895aa167276424889b69f5f031c86f4d1d9f5e3474852c49b162d3ebe5868faf1699033e06791608e4301fc0128b2c810f021c20c430fa14a0db41c09169061e0aec16a8d4105ae0b840ea8ec322c204fc861430fa2d2448c852836d06f60e041ba830f0bea446c89991750e411c8e01d87688e431c8c3909160836f2cb40db8302a14b45a48599169214a3d54689830f22ea25a28a6c5f5062244f476c844309d6031c8a6517592e225242279129126d45ce1fc9171887610f45325169a2d245be15d916d83be0b5a8b4c30f22d225cc187916ba2a6180a8b4c6cd12e5459e28291658b1215ca8adcd01130d454e2f88906a1a3034c18c8ed4a1670aec16a84851a820b5c170846508ce434474c5067893224da71cc45109e128c62278948819f033c11446cd893625a2290d15702ea0bfa187c30f0a42118c37f814709ce44dc2654521861e0e041b68d130bce1b342fa86150a42446c2f191330586350475591611d4242cc53246cda2ca28c4187837b1a260dd42579067095e0b1c366915b05ce2a1452f844f1c71454603f8081060142ce06790af0b41419e18884830bb244f4710c62108863a82518c30f07020db418e8a310bea446c8998d4121a24582518c30f07020dd41b6837b1a26459418e9163095e38848598a31228a126c5a1848308b645448339152a2a30c7418291509c430b1c18e82e7095e458c1fd8e3522ce25ec8a2916100520474710515985960acc4f84e219b420c74241845b13e245a47109151a2a20c648ac5169860a0b7417e8c531bf1459e30185f113da27141f589e4a2cb0c3c1bd8375069a344c5a4912f22ba34028b1c0bd018e06628b0d145005e457e0a18b2ca2bb1274554512fa25e2da28a2c2c1058600ba680d1470c050c3e80784851a0245140c18311061e13aa8a5c30105fe02042ed914a9a03340424250d9a1b244f2680c45b0bb244f46808f25060a0c648ab812f064229a425e8a5d07d629c28adc49b22a94566097915782c203ac0cc51559d02269a8a8c31f22a2454c5bc828711d1454e7448aeca2a32e5c14388fca29f1ce44f3514d82fa437a4d4ca01111a412c4d4514b86223b54180914984fa18828a3c5f113cd45162f085d905fe05f48a1c4eb2283110c310513f81ae13aa767c2fd1d9e178a89ec3110c4544ee4f98e891391344e2f38d12a26f0dec89ac33b07ed44ce2f382c10a1a178a897cb8515f22b141f58f38a253126427b512788b61212891c5791eed446e2ec847f1dad44660978e88a22b43ec29451138a4a44d429651098912121a883c54f0a96441622083a2a203)))) (q (q (q (ReplayFast.packedGroup 6 0x29c4e78a7b115244444d649cf90e2034405389cf05b629524e7c8a303860b242e482b30a36158c4d0487181a213442f286150af6254c49288711636250a438c92518ea21c24a9c2bb20452536143904b060a41b476c477d85820bd44a642db88a244a2095c5010ae5034606884d10bca185484084a3091215ec4a9877d139e06dc089832102560b2c16d89e4939f06dc534477d8efa29824a9c14716450346592813f028e01fc26889cf12a60bdc0688b68939f035c5c0495392ea2c942f2871b09a2185484084a30af6254c5b38305139d2d9e76c84431a45273e4928871209625c24a9c13f028e254c0a1807f0bca18542bd84eb16ce348c4e7836306e611b463f49cf827e273c3ba4b81862e2da62758d2281a30b0c160917101a20d8c1b98eaa81a303442ef85e1083602648a2839b06952d9e27585a114c92ca65938721165a0c0c17f801f04f60c648724b2789ce0fc42644b25a2c643448ab4b238a4217844d18ffc92a717d42f28952939f024c20d49539196299421d84ea919710f484e83fc918b01947ad48ad805a11b2268c8cd09a12296645847691430fac77a489f83860b22268c4d11196029c44f8b1b14d9227e52a8863a102122458c44d192ea232c268894110c62c8c4629111139d218e591895289a3218c4ba88cb115a134458d8925113e112c1a98409209e0fa40e188a1114a051c84144d1919625d443188ad164a2c9c26886ff099a404c24484f2964f26d488888b289a3134454c4b25927224d437f90671347133427948ad934622b458dc499163313cc2668aef9e86348a456c8ad07d63bd42c38a65099a3c7c27949a395de2c6c58c889f913e44444d14b1b92422c66225835315e30fac2044aef8a02293448f8a4b113a070c4c285e10f49218e4ba88cb10c525064de88bb22222502456c8ad135e4444499499786aa0152431c0a709a2218c4cb8ab716462bc24cbc99712a2421449e4997a10a253a431c99710c62c8c518c939081a26d2431c8631295265e22e899706ae28c470a8476946325441f5885f1161265e22e848f1bd611dc08983551265263e0a38520930b0fac7e8898f0fcd256624382d700a2252619f83869197232c466c5f3028e4532465c8cd129225d40539081094613444ac88cb163644444eb48cd929225d4053908109121344237c46f12ce233459e8357217113460a384d11ffa13a48ab497f83863a6a4a4c975014e252484084a312ae2324587911113a9252684089490912421402a835712d52526244845d08f2044c4a4497585c61b7a4adcb2d060600a4016846d0369253676c892784fa08a2187c113229d042e24c8a96814f042c49380a712d106ae2498aa882170c3c0a38927021606ac493810b014e3c7c89184f7146225c2493c30f028e249a494c1470fc21322493c2bb15bd0c3e7aa8d13061d21d6188826f14c608a2187c30f014e45bc0858927130625d44a6895b130a11748a6887512520a1c4bf4927a29a249c4a9887b132e24bc2278fe10b0e420453284890379249e4ab85f515de252c439897d124e113c7f085870b1229944bc87498a121d22577c97115de248463a886c95df1174227892510e23f847498587099a299256fcec305ad298e06b827d0e1925fe4bf8e9293ff17e431049d185c21b7a4e4c3e9083126a621d83f88fbb077c294452b891e13ca1bfc1e505ad029e163810b1dca029c1bf84d1828e14aa053c10b061e420424480a709a229a43ee89a58226341a4bfc31f099a0c1469147dd864a2c7c14388ca89a31f7426889a70a1b0acc165811314c113467aa9081091225fc3f3812f0a1a1df402a834d09a11df63be8b1492ff06dc56d4919a1be1fae02781608fbb42042448b13036f11746dd40a78fba15e4085830f014e06dc09f87eb026e13ac6918305064229a2489c4a92101233656e8863881a271a3f5c1b7025e3d543f3908515b51f9e1f58e890976171c266911e8fbb2d0418780a7210a2c4a3ecc3f70036437a3d0c5db1db51e7e1f587f08e671624292c2870b5d029e08585f50c16042c7aa830f2102029c2928733028e143425489e705660b240dd90df06f30de429447339eaa0c3c39982b30596044c4668a6318ea2c9a399c9d9139227cc4d4845d060a3a4c2668d228a4b0c3c59289ff081b0acc67f40a7821642042448f55061e15e405381b7025e1e7c39987a105660b2c16481bb0a5a0d3408988cd163214941f5823708191e864ec913b08ba27ca399cadf13921ccc577479f964a27fc5b38733a02a01540dd834d0a5914ae2f0852086ff051c7fe8faf22ad06de2868579036e149c15890fa835743142bf911306fe423c0d5410b8216051c29585f38622452a295c5f314ea3d54085830f014e17cc1b3cb6118ea2382053c1470af20d9c053852b0bc2132c48c867d88760fda295c30305fe09ec29545f382163d541878d130e6619f42f9848d22a919f633e8e8314c21df663a88c88e67344c18791470c063a0c5358c7511b119f62f98e81134917ce0a390df00322cb419085e1060a132c3f5830086cf14342bc90bf036e0de41b385e105820b0c75583f70995029e0a380a70991042e0858973021625a4187895709e312348b544d18a52078486f434f9d02244a0dec4cd09e104de2cc85b682173d540de8b430cfa11740858b5f169a2bb41f58e9309de) (ReplayFast.packedGroup 6 0x29e428980190e111c5e22e88c88e1304bc25c84bd099a0fa47b4838908e11b9609781c30a3a0d3416485cb08e20fa425e446d864604445a181110042246c47288d70ffe420425281bd0ac6217a191c02108da1c24372818f06451b962e785f50bf23e5c4cc887f132a1f4c4cd432388da1c24372896510fe260c4988055069a021c4cd8287064604bc4b08fce86470c8c17f46e58222233439085e51236256c09783470fc20c5c38b887b10de1b9443e8a79139e21e238bc0210bca2334088895b068e1f8418b830512361c5c49689708e2f017c0328717101e323c02a492d8e4229e4825892f0fa624b253cc0210fde27e62718fe88fdf187c2ce8fe88e1300840c787090bea260c56f812f0bf217d42f58f970fde235447e88ff11f6273e2aa8e071f9e0d344b0c3e908e11fbe56f812f0bf217d42f58f970fde0bf410b8961172e12e42668d570255258663a89609307117458b47ef8bf217d42f58f970ebf0c14190896115091c262f58f97022223344ad834720461f8418289830ebe1c243f7831e930717ac39088cd0222256c1a387030bc63e5c4c3916116c2260c4704987867e0d2423849838bc606d428882fd060a412c4b0ca830fa62a02407c4a507c911b6088846d12cd1f8676786208fb717d42fc8b77101e23a45ba87d38aaa16242d7446d8222408c5a143478bb211b419f834708e11d4618b914905f911c60af841a82230084390814709be0bfc5968b2b0dee0c5c00f87e1031a2c9c06c40a78bc20442010c021014e273a068c4711d01029e06880a700423a5c4f4430b82221212068c0a70ea20086068802105760c2c4c18f3111dd0c2e01085e113f211c418589f90a02034401085e10f9a2362185c02105760344592830a81a300842f089f908e200843e987db01a20ac4473ca79059103463ed87d301a223f44fc80210bc21e923edc7d300420aec06887d51331154e2a989608fab3a0448847d38fa627e41858501004217843e6849b16d11f4e18580210576126c8b5430b81a2238418589f90a0200842f087cc8617008415d8afc8043008446c830b0042239a3e8c50f18dd146e2bd8f58822f144408b430b86161f6c4fc86cd0912121c1a6860705ae06ec01088cd0e42034459490510fa10c2e01088cd0e42034428d89830fa6261c185451b93f21f6c010851b01a2456a28dc50100420b5c0dd851b0aae15843ea4c7f9cfe2c6e1b484848fab0b5c466872101a22ca43e8c7d10fa9261e59482d68fb700840688987004203444fc82d70fb623343908b2880432c6c24d802091273a04449402180422e0458d40219636126c58d802122d51e960e182c90b921e925c1c34d090d2c6e068802116362bf2010c9f905ae0084466872101a2126c740873d16512de62f889e480430b5416f82d703ba073c06888cd0e422ca439080210ebe033c7a182fc965307740e78b231cfe12142418365095d2c8e0e781dd005d021e2bd8087083213341f484b691a323441664afd81a225ca508c2bb05ad27e618580a7168a27e4053830b161e12340538e8113d127e618580a70ea303445aa45b3838643fc57e8e7c838b3f44280857308661d442b082871ce63f9470385b3038a038404683570c96114a4fbc48d1cfa015428b860493cf3a0444549298af62a4a151c85d054522264aa911113a521d674089f6907327e47cb89c687df0fbc74d45afa11a16bc119812a901f2de47cb8af48e07077416b44f189e224144ef880f0e0636f42b089e089e317c441c91110c02257c2b08dbd12c50c2e594830b0be6051c2788a111252451c5a4896913ce2cec280903e89e30c2c2f9813f028e0c445948b23091a21d427888891d0227b2444ce8111121ffc2ab856113d636f44f74b2381a228445914b2986ce284618585f3027e051c43ac311057609bc43a81a91d750c2e508830b11ce2362185c30b142225a2592ce81121528465088b25091a2ca45c0ce7d03862da6740888896530c2c50884f1164b03441858b2392e62c6e4f8911111c12a4e2c985b694230c2c1b3c95706ce070c4644367a02a2752185c30b06ce284424a8d0094230c2c494c0d116990d9e586830b925217ac06883671f2e2844549907713ca0c2c4e24a9396860c2c5764367942203441b39077091a434c4f7436786ce29d2508c0d113aa3a5c58b4929828e0aec7618ead165a007c1818c531e0a0c642f58a110c2a15ec49484e70c3a40e469a82ab041d28462f580a7142229ee2c286149423051c15d8ec3165a007c1818c531e0a0c64593903901de03cc10749ad86ae0d5454940d1935a03444e7c0a7168926b606888d901a2254c4b488e7838640544f348cd8052457a45dc4a3210122a62448ed690e3020c799485f91ce44444fc477d83861bba375c48b1c7113461f5885e87df06ec16b43ed889e13da185c48f1a4d0a2624789a4837f0b8c30640d1919a03420dec9b5081a2a62088ca3706d24512068c0d109a2179430a857b014e21c4454877d022206fc0de8b1b159506fe58d88bc837b070c80a8a11137e1ffc82783c5225104460888c7505b622da088c2c7002604442b184510b5a161c53284990379044663a88b31176220c37582b30596042408882c906420c9414481bf060a09841858ed90b0e3bd41f683ef1df51df60a38b290efa3d0c18048a990e213442f286150af6)) (q (ReplayFast.packedGroup 6 0x1bb446480930bc2120437c80a6837f06fc043844509121c24010848909f6133437a84e309be06345a18983097204bc18582b1113e25ca185c2ff165a0c2c181470981261784774848112f60d3405387ed1b9e1cba222cf1f010d024e22280928ddb124c458466389262aba0dfc0870912198c2fa81be8cc723844a98b6118ea29d2043c0870383063c010408783822e0404341c1810e07048b545b38aae15844c945538e42008404983170645144e1b7848689e300ec3764225842e0892185c01f207108961f485768223030c13a827f07dd021e0e0808706160894067811121ee0bf43908021058e188c11484e3003e3fa2088c5e900423e5c84081110bc20bd43b184fb09c618741fc84f08223120c01081110bd242047cb846509f60fec30e916905f213c2112c30b010e17a430a85850a26024c067c5e10905024e010872105fa024c112827d0c4217642408a3706d2033a049c0930645144e01080870bd218542c2830b038211142f082f50902418c27d861d0e1213c61738e0916be390c2b78e34888b0c5c01087210646120c24385d906de3b5c4bd432393f213ea185c4450bb60c2c0108087093e12844bd8d410645111604380210616128424f897b0e42111427c8fee888b1c8404380210616127c0e084a112f60c5c24f832309f23fa42ec85f90c321534222848507c30ce41d3430b810e0084250849f12f617a430a858506160f82268c99b0ac62512185c5e11a820c2a237c43d10e10f86010808709420704173849f12f60f8417e8c53031a13e428982af07dd0f863908021093e0c5c0c684f9055e0fbc237821507c21e1a237c4f9093e1abc7588485003217643f781f687df084c82b820c87c317e43f7423f8ab22e520e0c087038208fc2f48f9705760b5c16a872103ba08240e783e10576008424f83ef0cc508fe04381c10bd23e5c15d82d705aa1c844ba81dd0412073c11f83e18906176473f895900ca0f9211fc2bb0042127c4bd8662838308fc04382bb05ae0b544668721004217a430a85850e0608240e0806507de0dbc24f83e087df00ec7408734847f08fc04342a387d62bb211fc2bb05ae0b544668721004217a430a8585047e120c24384fb08ca0dbc27183a304120b8c59186c70efd08fe15d82d7119a1c84010849f09421c0c4bd81c1839e31fc5914093803e08a2043c23f010e0aec04982b111ce1f52049c093010e0aec2ea823f0fb63e5c0e082a31cfa070c4f380551d020d5c44242a38ede0d5c151805510e50a8e26882a2838317547cb85528127021c15d823f0fb23a0442e8904810f1f6c11f83ef0126021c4498e8110ba2442043c3ef022207046938b6908ba3a0402a834d0b66021c48141c18546235a049c23f0ebe08fc3ec823f0fb604441f7872108de1ffc01085fb038213c47408f970af60c5c39d85cf01250fbe08885eb1f2e203c1f7883910e90fbe2f58f9707de20e66938e8113890fbe2d185eb1d020fbc41c480f82221d7c2f58f970ffe070674089c307d63bac7e889dd042e41e40e083028fff3a044eb47e1a0f2164c6de84e30b7a0c5c89247db847e1e14869823e8fb33a04443479796460b4a3c2d0970c0507160e28287042e243418f475f9d02277a236c35708d90d9e1ab8aec847f08fc1b382bb056225cc67f8b168e13176c76b45538bc200840a38ffd099613743ec432389f20c8a1b3c36700420aec2ed912b0aa61e143af870911c91e1615d896e8e131174384436786ce008415d82b10bc21d8c89687850f2e01541aa88b08f2f227c4cb89368f0b235c4b381c3202a26d41aa8dce8ec7137c7fe436785760d9a3afc0210bb617847b98ffc8e2f23fc0e1899a8e1311dc1aa89408deb04fc7d744e18af600840a384e1003e2cb2270c1471c2e0bfc181818d09ba138481c45ed8bee44aa238c40d126d11be18c813f05fd11b61aa8a94868f0d5c1a340938646138c06c809321290b1e18b859b0c4108fe11f8111058e173c2fa86150b0a11b44c184710bea17e42f686f508de349c3cb88890cc7008439082d505ae08147f685bc88df2b9459a83eb1d1204bc331446d8bea2d0a163c23f08da11bc163847191aa349c46342c788da08fc23789830dea11c41638b171a4e222237acb3716662c1a238c46d047e11bc4c1811100421c8437a8d2712aa1e5c2f5861512b6161409784708deb260c4b28ae50bd644644ad446f88de1bd422e8b128deb008489588a5162511be237845d130a2b6a237c0211eee161489581110bca256c097872108de11dc3b1847189721334191446f897213341918e890f0911b611f81111686044423688d71682070c16380210a02420428e84a5037a11bc1a98adc88db04444ba8966868f0d5454543239fda187a11fc11100420ffc191823f0b9e17d43ed8983031e17d42f6834711fa225428084d8868f04442fa83ff0b9e1f6c0e18347025e12f41f4847108d9144e18b8d0305f911b623b904f166d0d1e2fa85cf1f2e17e43af82fe847f0c8c236851311c2260c08888cd038608fc09784bd07d20d1c30986e582be107a1a3c3470bc613f428e8471869a11c211fc11100420bfc5968303031a256c18c801f042e40e4309823f09c6021430f843d083d144e08888cd0bca256c1a385e309fa1b9437a80210bca1c84466811112b60d1c2f184fd0fc20c5c3728717130e) (ReplayFast.packedGroup 6 0x2f2c0c781e705523f3c174887b22a21784194821500e219ec36b8d55893e120a33dcd6f1aaa35846ae80e70cf541b624a805498fb1e9c63e50679a82064a830c0c7017a35048458194a07f21ec20e46e986521ba2811cc7b08391d36041807d0e9940461e983cd1af5354e11b82351aa51e9e63d87a6a01b0b8c67e500ba0161f1263ecd4118f9402e6a0900a98d70f04635500b9dca31f606380bd032531262bf908e988f17e48564c45988e31f46228233189131f611a823718f94026101854e99cb01f40408ce4a0070324063841d06353ed62ed8fb49e9708cc6674c899992145c66a46e9810201fc18086e898f7020403f9010886310c47a5813a988f311c63d823919113fe62bf8ff89ffb00b401582c49fe715f47bb4fef86f642c44e24feb87e213742624fe583ae094a4c4cbb1131230ea7d7cfaf12c93f862f285e90bd6266c0898b389fbf03bc82b498d87760f1c4c64fdb86223f3e5e5841c9ed3184c2df498d9ed230c24c4c3bb186116ce2d989890ab626327d7c35712a93e8e07280e318153cce2e482c88aeb15d4010479d8f3a044c7994f7d9ba214627b9c0e705153cce2f285eb092a25ca3cec79d0bca17a4852479d8bd22c34799879d0bca17ac610818f05cd3cce2f485eb1e66125441e810d12ad3da661580511e5d3d6e2158c868827104c1c54f338bca17ac7994f5983522da27a7c11510653cce4b985e50bd22c5c08a88509e63012c79f4f2f8bce17a479f4f29908e044c4094f238bd217ac6a086d69d4b166c2dc479d8bca17a42f5879d12e6044c58b479d892a12242f385e9161e1e743cd8561162a3a94789c49b16193a963098ea50b7d36966fe8da505ba3892785c55b0c013c0e16f91389ddb05dc0b890d892230c445b38d2312223b62739c2191ce53b7e188832e9dab00647be4ead83b6160429347498e92299274fc37b09012436221890c90e705f44394e978716127c1c34d3581c616ac69a40e9808e03a2741c5011a9939ee898830292ef16044bb452d8afe14b2734c26b03dd390e1f9834a8f2710dc3c940dd81ba01aa71cc5a10886188a70fc27d045d1f962508ed68e5f158470344478fca1c2c0e1872e807b00f411c84470e39385e01383869c2b362c1dd8d829c133c0c1454e0182f2120a6f5c2e11d3d10be19a842f0729378e3018ddf8be226ca6e7c14d1b23005c6c8418183023c3233dc1a1046619ea6d3c8e101122bb26c8c02b070d35de016802b058a0cfa6abc07904ba08cc7764d3584ba0a3a694cdf305ba387a693c17322ad347e07781989a1710e41a083aa9a0714d485386770d7a15a2680c00b001e3bca64fc33b0cf9325e2bc90089927137c2634c8f89ba13ea645c0e3216a01aa63fc5930a9131be21384548f4301440f346b185c6077c3d082d289a7165c18d43498bba131c26583490cf904e626981390cbe1ac25cac0ef03292e06073842b1dd92da602887fe965314e429a8e30964f097c7894b2585fe175418080810c2a160c76a4b1382e2053257ec0e71e9d2b7e02b8f2e93cf020413c80d88f5b1c6c3e0873d1d2e1eb238dc71b00761da484084a30f36044c4f34461860a118256ec0e300d52b6e2c08dbe94f31a5c1ae49f98376084230dc5db0bb2051c30d8ffc93cf1ce439e4999886e067c4cc49df80c6017c154821293af0dd485f4421813610824e7c5811b2127162bf90028f17060c3c5471d81be1c723a4c5f70e91266629c8f0b0821264e7ed8324930f143c1d149858bea187c1418d2292ef076c86b49618bf2167c310495b8bf2167c4acc1f50a95254e2bc8a929283188413e87510602040c0a7451f8376147a497c191120524b62cc8fea923b117448dc10f08f12446197890d84ee4182481c31506260362473cd71192e048c6d048e580fe020c26545978532165c2de47198af21c62074c0e90141000e06f8002919b150c2f1470387021c0a464c46308ce0552452c0c31f45227e0b881548fab07943ea489384323f7a444c37b084521f61b68465090921ee03f8081060521e62bc852690eb25dc11347ff81061ffa439c18305fd21c64388e011a5208dc6f1487190e208cc11c8d1e90e3342c11a8dde89c30514270408d807e023242fc1a9045920e615d82d4901f05ec0aa42a396860a8c5af47ff867600ba3f7c27b045d1d8e3b1887e8fb7260c5a147d98282131a3dbc0370f6d154e2a98d768fab1c2416a477f856a41c23b7c49b22b91d8e48e821913311d7e73490bd1cdd1d5e1dc83d319251cee29387218bbe0b5a384c2bd057e00ba381c36d0dc9122e45f88f10916235237ac28103ed1bb60bb91568dcb352c16b82bd005d0c2e1858a748cc7026c20f45539b4e048c64f410b891e042a270c46b098d0c2e24a8a60838311a41fb40938382024a0e2c6631625029e58b84931565024e04384890042024c27d80211f2e17542708187031a173c2bd82c709c621c4372830a8127021c0498489014e07142898553093a22c22a9c49d1366444449b44f1892a23220e2c495162a1d5c4ea40a789120aec05381c50e46154a0e2c0210912029c0e288c9092222c20e2c1c5088b43ac58941c5857613b40ab844509222ac40e28a4e888b127454b41bf9616124455340a785761c8438182d505ae08240e783e707ca0d8c0329160812706fc47081bf0042021c244912d09e2))) (q (q (ReplayFast.packedGroup 6 0xecc1988435072a1a8c78a8ef70d563c04666827d001a3314359843d19b6336463f8ccf01ce046e2d58726801b332c67085370c9e33743578cd507660cc46a78cdf086a0e543518ef71e023334350865b195a003416e8cd119a6082c0ba8d1b199d00360f6800d0235193e66d8ce7195a332c67080c701de017c3278cd70882099c666868301b21acc0ba8171198a334c66382dd0ce11a0e6568ccb19c209dc66780e70b5620340d1826519aa3324644804504662f2c34181c88cdf19242978f010cde18d466881c904163d2a656ccad19cf1abc66e804b19c203bc03883d919b6193c66b4cad99c2332c6718cd5195a339c66e83c9101a340a673cce3195a33546708ccb19ce340c1e28cda99cf3384077905707b6336c6738cd6995b33842d38cac9a0733246448d028cbb0eb41e683a506723352133c44101de017c0408dc704fa334c06c86b304d605dc0b88cc519be0b7481b811b0cba3bdc87182669a3709f404080ef00be336c68d80d89e5f031c29b853519ae3d746714ef984f2333403c8273199e0a04671805904b6039c21685a90cae3ade34885909d5b16a47db4e699cd203bc6214e698a8a335c67080db006e0f04035863d01e61a24667825d04660a342d58cda9cc71a6c7438e7719ae14bc1cb83c119c1365666881fb1991099e4068cc881ff01e41338f16815702ac05b8429084e10ac2168cd719b2337c67180831a16243407f8cce9af702ac05b904701e610a4213842b085a333c66b8cd919be338c07f8d0a9acf0cfc8194d4f80be03bc357817709f2335468f8d4f19ae336c1988429075e33840638ce70886036412d827d050233347b18cca9a9f0f6c7c490c7095d346e12f80e7088610f466f8cd900f610a402e8bf91a363c543c68f169a370cd41ca8cf98a6e33823c6c16d02d21e346624ceb81de411c6218bf919cb00dc637c0e500d5193e06380ef17f2017c214805d19ca002c19a8cd919ce31bc21e8ceb0a6e332c14080d902c605dc0ba8cdf19a613bc3278cac99d72fe4214839699cb3394673cce30f9232b2672cbf908520e4c637c0c701de2fe402f84290d463c5477b86ab19ca31fc6678c6f18f9339678a86ab17f210a42218cdf09de31f4656cccf18ff082c6684c7d81ce16ac22b4c6f89de337c0bb80d904b609f41408ccd1996068c29b81ea98671f246704bf987760edc1d78c4319ba1abc66a4bf584fa10f476583f7005a19d41144bcb84660a32570c2f51959234e03c90ec8b1b33348158cc68983130475e40fd8a6a3c0433b86910b1a15bc07e8cd88b1b163443cc42d19b521be2d38535108201e403b8009199a331c75b82f904f608c4115484184be016c7798681033a068c1188ae119991c9629a86d90e4920361048cd081fb336c3e48cd71d7a203407e8cd2901b05bc0b38cdf0982331a07ec16301fa331c0b28f0d198903f62608cdf02da03f466247f399b614bc12f86d90c9a10a4216842b19ae338c07f8cde8db3000400486d881ff14bc0bb843f00ca15146658ce104be031c2cf80d919b603bc62183d30fae03fc66c47d780f6109c32640ff99c203bc6218545199614bc0bb8bb50c3a334c07f8cc50fae0b7466a8e691df23ee23ebc3390cfa2ed483140ff823e426c07f85408f9f047c66247c98b52098c29983b908520e5c35186b50b211efe667826301ce0eec3c98ccb0f631ec43dbc1fb19a11ec667085330f6e33223cac42919b51e367d98cc68ef7169466d476d8eda329c1dd8e548edb0ebc1da8cba8ecf15f41508fe48ebb1e1c10a47558eaa08dc1198cea8eab339c11a8d948ea71d4c3fc81130fe51d4e086810f10dd1d3e2a2844105021d741d5474da09a35ea202c74d1b0a101466d474d880e100466c467f81ca19fc39341b3805a06cc43c838a8e970cc4816474589c63e82396cc41186214e45fb472b80a20e2a209c04f0bce17a419d84128e4f1004637472584da193238fc71f0a6a14dc619471f97f214cc5fa4713809e3cba387c98907720f4c5d4426984d240ea0a4c1491e090c0e181817b05f91c16420811310191bf6081814c8dd3012c03846e787760ebc65546e1997a0f0473146dd8a0a383a36bc5ab08111b4e2ee85d918fd1b4610c808300fa020403f80891a3633e41f581310ea9117e0ef845e8cf7043446940c78cf61efc0639061201615842b3855b0f621d343bd876d0a123d041a6837b20da1d9a063c67b18fa4184805808300fa1d14063872d0e3e1c542b085670ab61c9438987270a121cac75683eb0dce1b4c0c786d10dfa022436b8cd88da71c3c1438fce818f031c05e90670e8a063c36e86e918fa19ec80586d70dfa1b842b3810d0da51b8608686e08dfb127c80346e9a0c2020c040807f0dd2353c6ae8d6d0dfa0cac1808d6705d61d3c3a583eb0ea91bf603e8cd1010635b40408d5d1ac2339411a87050dfa0fac46146dd8e8a063c33d808300fa1b743ca86e1021a1ba46b68cd1080635ba36ec745031e418480585610dba1f2408682cb1dba0ac443d87528e8b402c83987450ac21f3c5e5878c8e8b19ec80587d709363a043a25073818e02f40cc907300fa34ee2c08d3aa0e7031c05e81950042107606380bd083a06625e5c49b07d919ee06380bd0cf606640ca8bcb083a2f2c0104fcf864a1c3a33dc0c7017a419c6898c7d017a00540408025063a) (ReplayFast.packedGroup 6 0x30c1398cdf0166331c00690491dde13e40a284ea84cb02cc6638105020600a45da826519b6099c62181ef0f62335a132c26519c5099e0f7826719ad09ce1398ccb086233140b681ef19ae02bc3388ccf19a2322410181fb064e310c664803700d618fc63f8adf0d4a14bc8674327840633841e08c4284e718b42188cc502da07bc66b80af01eb33e47e68d01073102ce059832719c60074011800d04ee18b46a7832719c610c4662816500ee07bc66b8059015e109421e865719b2336c352827281670c9c6718431198a059403b81ef19ae01640578ccf191202cc32b86a501ea10f466c8cdb04e70cd45fc839281eb10c4662832719c6333c07a827319960b74669861d19be32240b280af00ee016405986570d6e00ac26d84b3096a1042059c431198a09cc66580f505ba334c1938ce303de335c21a80b281eb07bc66b8795199e322407a441187fa3362193c62d03de335c21b8273199614e42188cc502ca01dc02c80af0caa195c77b86a50822003c1cc427380520c9c2a38c89199e09cc0fb4547864e151c2188cc502ca01dc0f78cd7015e16446718cd10406338462185330c5d164619380290de9151e0f78cd7005210dc37a8ce2864f0c9c67040f58862331403b816501ea02bc32c432783de335c3ca862d0a5e10c4662816500ee07bc66b80af19a2080c3178c4283df10c466280590d922ed439281ef19960c9c6638165015e01dc670854519c607d42a3852f003a008c006877b0c3e164421f869101b2036c32b43278206041409d41ef83de10c46628119086233140f782dd19a602bc392852f0d9239a40068cd10c9a333c193831b19b6339c4698ccd2056331c03b8ef3033e2b84664464d83da310c36487250a5e02bc0158c890f2611041d183ad0db219323c9cc890d9210c466281ef05ba334c3c98ce29cd309d413d8ccf199a32244694d7b99b610ac66f46c9884a07bc2188cc5003a008c014800d10f2338c3648ccb05ba334c1418d7b01b11c960158725075531fe0578e77199a01e456f472588623314015802901ae109421f844103ee337c66d8ce3199605b467383a7075a07b43928c4283df10c466280af01ea07bc212843f0872337c66c8cdb02da01ec673865883df00ac0f783a283e32b7400281e883df10c4662802b001a2ed47538cd31cd202dc0b28cc703da040c0828c4318fe332c1d581ef0a82411c07ec0fd19c507be0f88ccf015e00ac5da83ab0a5e15040f78ce30cee16a475b4c7f84fe31fa734cea719a60eb421880af0056007401181ed0756310c29790491f92335466d8ce10de600e467380ab1cd13a9e1d68431198a02bc015801d02d60eac29781ed188641247e48cd519b63384055803919ce07c4734c271199e332c2d5854515be16f43a142718db21b0a0f8c431198a0164057802b1cd209cc13a82711996334c666816b00f207c43168f169cd30074011800d1a9d346e1e98ce098ff008c00e800d01b210c4662802b176a05b40b28cdf198e3eec0818c7e9a0719c46654c7f82760eaa0f8cf1b1ee207c2466c2dd03d11c963928ce08f2721bc67040fd81fa3382341ccd90a5e342a330cbf90f26310a316cce719b514fe29a8ce088630034786413b8a7e151c2f140af815e04ec67182630d0504ee057825b005207dc2ce80af04b600740118029001a036409d822f199a097466784311cd23652218c2ab0b4104ee011825b003a02bc015801700522ed48a2813b04cb07dc121c53d119904ee0158023003a005c8a282e9015e096c07a802908d604141fe8cc719b207dc297854519ae0bfc21880b38c3a337a057c01d0046332c135825f19a6333c3798ccb04da338c21e8cd90882335c19a844319be0994666825f199e09ac66980b3015e096c07a8029045208bc12182e905f23324663819f02761984316803718fd193e29a826d03d619dc348864e803f00a400687cf0a5e007c0f98cca803f340c012801f001a346c03c807b199a336413884391a9f03cc06c4d1b84da10b4673819d1de5340e012801f02da05ac66f8cd3087e1bca656c52f0a8a1b2c66b46a1999a196e03c82330d01003632d8c43001a0eb468186a119ad196e0068cdb1a06335c06a83d1078e196a006ccdb001a10ac0bb8cde8d43035406083a3003601c2006ccdb19ce1a846568ccb02c600340b881751886331c669807704d61932673c0e518fd1a8663f852f1a06335c0b180d519ce1a841d290170672336466a807b1a35339e6568ccb04d605d466946a18a5e1a846818cd702c60f5c66a803915be01ec6734d1b80722b7a681cd0302e633121d7c3af1f21340e66d8429195a332c006817102ea310c6638cd301ca3a9a392c26d0e4906d60da822e99cf342c66c4cad82c607b40b8817702ea310c6638cdf19a601dc66881ff03f633846678cc901c6098401b8cdb0d670f4c3594c8981c631fe0f68c428cdf098c337480d9f92335a359c42b15bd1a860b990488d07333c338c1ff19a119be2d3828e8cb733747e48cd481fb019406380d9207209fc13a8ccd1996333c03c81a31e5e038c07e90a88c9f09b42128590872b11041d54267840230cc66741ed801a080c668400d99c203bc6658cad0c9e3374357800d19ae0f6c1338eb120ae333400d8031199232240d1866e801b193c66e8d4f19be1abc66a8cad1996338406380ef0a6e)) (q (ReplayFast.packedGroup 6 0x10c40f68c43208e002c31b826d19aa014400286a701e6333c000904901b607ac0f4852f0232008c6708cd710de16ac19383d70c92338a002c1ed188609b466a801f017e02f400e819d000a00bc0d1833919ad002e00081ed188610c46628cd10652007c06d8057176a3bfc00486c1023205940f48f49198e0674666902904921852004c07900ee1632000c01f000203cc6674001803e036c0f68c4300ae10c46628cd302d6000478b8f1b0d8218dc062800b19aa002466582dd0d8607c466d852f00d2068c7ba8cd6801310c46628cd302d607b46218057003e036c00086c10c6e002c66a8009006200dc66481a7003e030c05f80bd03da310c00e81f70a5e00bc3ff833919b2335c7598ce0801310c46628cd302d607b46218057003e036c00086c10c6e00e4823400199a610c4662801f017e007403c807b0012333466c8001199206a45b48cd5001618dc77f88cd0f6e332a005c01f03da310c136904680030a140f681bb041e007c82381ed188601e4666800b00020a142188cc501b639dc297812719c216ac1e9806b0c6e18f434d8695195a15ac2de8e810e8500e60f68c43003e036c68d806a8047007c06d80f4803f099c66b801f004610fc3c68cde8047099c66b81ed1886007c2188cc502d6334c059800d02ca331c03f806502da337c7c980fc803f336c059826719ae007c0578ccb04be07b46218c890046335401c83c715be1b6403d8682804709c466680810166099c66b8065003e02bc665825f03da310c6448057001a0ce40118f1700f6336421c80d904fa338c05b852f0db20eb475440b7815e332c29f87b48047099c66b80230746008c66d80b304ce335c00f80af19963224220843919c633642d4807b074e14bc05b884119a509c666d80b304ce335c00f80af1996097c0f68c431912015c03c88d320de3c5c29786b50c7609b466a83390046405c3248cd919c615bc2d4858e804707b46218cdb0c7609b466a826719ae0f5c011426d80720f1c63740b78166007c0578ccb04be322400e800d04e61b0a059c1ed188610c48248d7b04ce335c3de8cd519b607b462180b704ce335c00f80af1996109c1e38cd90166342a08cc01d001a04643e7426799b6007c0578ccb04be07b46218c89077610a467c8628835f015c32840af803e0a140f68c43035e0a046718cdb015e09963df8cd6815f099c0d7828119c6007c66d827f19a609e4666825b191207b46218ce107a609940fa8cc9202e02ba133c1af0502338c00f8cdb0b5210b413c8ccd00f209fc669825b0192018c64481ed1886007400683ad04ca33240d38c3319ae33841338cdf03de14bc08f8cc502d63be2133c1ed1886015c00e816f0d661b0401886a70669099603c8057006e08cc0d0806b0c6e18f433c868904423c9c138828b0612162c36040af834e007c0f68c43035e09e4666828119c6035c0648063003a33642b780af1f723354028802f0672335c1e0853303ea2b3a0d7ccdb00c6007c142800d19c2031c06c826504ce335c3e481af03ed09960f68c4319c2007c644801d001a0d0466b8545087e10e46718cdf19b207cc08f826d04c90d06297842503da310c1e9801f0b56322400687c919c610f466c8f370d463c5434486ab18fa13b40cc831d1a6a0a44666823118a509c612e8bca84db05b4662401f803e333a0d1c3bb18dd007e6708d03003e031c00685350a6e338c66b82771189007e0f68c43003e018c032862d1996335c1e08cd1040a33240cf803700d618dc34d8eff03d602e41cb401f8682338c06381ed188600341c9801f1996154413681a31e8a0364666862d04ea01e47808cd31e360e642188cc502d60b7443c8270873307b462183cd07aa335466e87bd10f22b4466f401f87260d0467180c7001a3d1c00f8cd703f233243168398803f109400e843f07420e7c66d8cdf074a00c400f8eaa874b07b46218cdb07a616946738c6f0c7a18fc34a86ad0ad6115c2fd84ed09de12bc66e43938726340a1ccc1ed18860f0401b84251f790e4e1a08ce303da310c006826d03463d14666862d1e023bfc31b839919ae10dc1c9439983da310c32e81ed188601ac01c843119aa412419c83d70749068e13681ed18861094316839319ae10fc21c8cdb19be33642d283d30fae193c0b4816f0346331c6698ccd05f2416c0cf8cc887270f043144341818e07b4621800d04ee336c06c8ce7084a110421e844319ae336466f8f3700f61a8c78a8ef71f8200dc66481f919962b447808cd3199a416c17c8ae0866b00bc193c3390682335466c83c50e4d09ce16e87ce84d3097c21483b90a6e31f43558f151e363e320d7cce3087a33642218cdf17f20cd403d805d19ce10940d78ccd04ba1e3477e4267999e16ac64484410872338c66c81f7034e06bc6648f11199909961e9805700f6098c2128ead15be413401883391d5507be338843f199e0eac19c8cd500720d0466c81ef19ba0f4433f85ab19c107be3de8d1b19aa342c01c8cd919c219c466785ab0cfd008e00e800d004502ce64487f2815f003403189e7199a18dc35f80c701b23d1c1408ccf19c6169c21982688047047c824401d83de335c3ca8cdb03de335c0598ccb17f2008c00e80af19c609cc66f890d199e07b46218cf9164d02be66d81ef19ae02cc665862d015e07b433040b383da310c132843101ae) (ReplayFast.packedGroup 6 0x17c53187ad05c61f063cd87c094c71e6c39e84a50f8129260eb82d68f37292439ed0b70e45033604d80f4817f16047bb406189123a0202fc6df0f82017c39e8e81092a1e6a02fc723019a02fc030805f0332127c03c4a4989123a0439e4a3d890a178416a49e7894a1eb24e4c4a10f5927162be907c935b118c7424963958a158c5c2495f92060de2338c671197e43547324941959241c445b490b84f619fa338ce4f0ce232d2473c2b7056a242a469c1811e1e348a1b8c3711e81234608290de919b17642518fe28d83045436048c59492158c5144879971a2e3c51e8b96816301fc05847558eaa34b40738d248eab037c0708e1889171d54245487581120002437c57f21ad211630185c309722de2325c4270806114c325808e908339fc24248118bc620362358469005d1fce50a8a85060e292219accef066a33c42038db28faf0cec1b883f68f9f03cc19582ae8f93113c2d885872102299424484cd0db51efe0bb84fa8f6f17bc78547b586a63ce23d8c43d07ed1e560a5810788d6041a08dc0e7078a046a3c9c3af1f863eb23c6c0811b911bf60bd82f70df91dee18882fc8edb1534152475d9cbe384c2b78e528eab124424688b48e97070c78c474393aa12544f847279aa60002392c8fb11fe155447c47218c4224343114705925e0cba37dc5e108ca119c59182d68deb1dbc559849989322d32373c5db0bbe152a36cc4cd1d251b2624f84868d873b5c24490748d831234280847d1c0a234428b8c6c8cdb1c74783866c8ccf005470b446188c20c82313c6270cce0722230c46109e51afe0ba8266824f31640938d448d6f01f412846b5990a0942359c0091c8107660e681d9005d099619882648d4f3ca4087810d12c91a961838f7a89a32dbc26846a3821a341448d46a1856a33fa348c6fd1da60532344cd9109091a0e84c84c48cff176c2ea85e1036919de20d90f9083119c61dc86e68cc710b457e46618afe3fda049c5150125021e28a80868823127c289416781a61042001c167000519761e98ce48cb7160c83443af88520eba32cc58320f9037601980dc8caf0c5c4a044118626298a053c411014d06ae24781aa8cab13a459546519d52107a327c75d042519360758fc6872303ac1c8464984fa3f721d8c3b30e9501a6034876d077e0edc1d88ca480d301a432483cb078632ba324ce4b07a23282034c0691c9918c683c82eb1b7918be2ab8ace8c5b172c1784629939212da30ece8b0041183674885d90c1112fe2f085d9227a12fc75f459189ce3e822c7c5f721ae07ec856458d869a0f9a2c5c3e71eea0f922a3c10f1af9150e25084828a7f04c425c452d8a12271228fc5e72175136e2509020886f0e0c6be41eb83a207aa034c0691cc110ce26f8a648863383469882351c39104624e8495152d042e08581ab16190c9e193875519d10e960798198859b0ad416643a184fe07da169c2e105a6176c306437986f2188a162c54304863b9c1624399935a2a8c1a98ae2872f17e4271859d0c3d0e4e1b8852c86f30cbc4868620868332942018ca2866b33bc6d44327810a1d546c982391b310c261a183a285d709fc7cc428b81863e6a13cc029005a43047fc838884e71c14087810d12bd09c62fc862284cf3d84311426580ee06843188f94809b01340b0423f8432459a0f8c57d1f4907be1a183a68013002473381ef0aca157c5c441ef9cce2e4428a8e67047d07b60c18dbc83d73fc429441e9889e16b20cec2991d4904ee3908528823314241bc40fd9c4a382c1758dd281eb160c12c40b98172043c0898810817321140868962815702ac05bc4951e25018e041806305024432059c0830876417a005c00b1a5634341198d20815f21a4086899a81572d342478b1680f705c45ca407991ce01e46a1812918cd01e6093812518ad01a63b683c7196101961ba84810bba42fa01cc5db0bb2121416b834d0a3d008e0b8883910e9007e2c18662803b10ac0b786c0801b0a0c832400b8016380c11b8de4801708e411a8de08013323437d8c9115b100161e08d808003000400f80f3199e0974666826319c6097c66580b903da310c0028e630c6d001600f80f3199e001466b800104be332c6758d94800b000412e8ccd04c6338c12f8e871995000600f80bf000202ac8234001800a332c000801f01b6030c0f68c4300ae003466881fb0652411c0798cc90636333c004800b14220b9c00e8a6519ae338467585ab0c6e398c350401d801600040028ccb0012007c0f68c4301e6333c668832903f6332482380db00ae0b9c5328ce11d0e16ac350400b800200146658009003e10c40f68c4301e6333c66880c3001a0ca418d81fb1992411c82480db00ae13e430e819719c616a432d8ccd05ea1efc4c78ec119ad00260f68c4308623314668801f01860034194831b01e6411c0b2816d198e337c17b861d001209946714009803e411c2188cc502da337c0b28cc703da310c5da81ef1f7604ea002c0051992067c00586371dfe07a46688001003e036c0f68c4300ae046436083290011002e0028cc903da310c01b8431003e0314824904704da068c4068cd4800b007c05f81ed18860074823800b0c6e09b466a80050cee3bdc352802300f201ec6668f5919b1008e0f68c43003e10c4662904704da335482480db2146337c3de8cd707763de40d14005803e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x122454b8d23060a18bc23b8357151118be22d85cb2126324a316c5ff0b8217c46a689ae85db2ac45558ab30267158417640df89be373202ac0550bca037c7cb8132837f17d435f8d2281371334775809a80ab037c099857b00aa286c54e81bf115e1d2c83e8934891704c483c8dbd099a0c1431684b8837f037c09980551436134441580a7153204c4552895d108a1dc454f409ba0f226ea02ac09b037e037c099857b20fa015455b8abd127222cc4678ab480ab037c099857b20fa287404d81bf00aa33dc245874b0bfb34f455f40558bfa15ec83e80550c5325143a588be80ab117402a834d1dd618a44fb87968c5315ec83e893f0ee218a22fec57b159a16be4ae8a93158d134674585cf054203343ef81a904f708bc70f827b0c4106fe50e813301be026c2678aab037e029c22e857b08ee0d3420c83e9096e13346e644cf8bd63e5a04dc0df026628744e284cf003e029c04d8d151579026e22e809b09a2045483a44d1906639f4302851708ed026e22e8945100a14fc2668eeb20f224fa00fc57b0136007c1508f851f89133e09989c5159a125c49e4409892a246a0dfc9390e9622ca099c1331dca04cc2f280df037e2a744ba89351d1622bc0e19015136106fe09985f501be06fc84086df091210244ba84d11576133c4a144d192ea134451885e5210212242fa8e8b0b5e133c48f45af80aa145c78c886b20960c1c48044d18bea2adc49e84cf82261b0a204ca1f08ba0b8c6dd8916837f04cc06f8409088a06fc55d8a51116626d4183904a837f13440df8a59117a26fc8708ad4837f133c15b845d0b5e22740df8a568b5f0c1c2b8d04b1161133e2f289a1129a133a268cacb14aa253445b44458bca3a2a204ca27142e102448b81130e722672204c409129a225a204c1d7116904ce54b84090266031c004857114522b342d784d1157a111451445af807617e416f853106f222fc18289c1056e41c456b45718012031c28385710ac216bc268884d157516be01d85f905be14c41bc88bd060a26fc15b907115a915c62b88577927a10344dc4571807617e416f89b906f20adc18289410a630b7c3c1450794461584513413382662aca222c445210a2b12222c945157a063c41987231db906fe28085af20e217342c38daa8267037c2048133037e086c55d884d1285086e05390d2837f28740df8abb08ba26fc56a8501043506fe22289b50be206fa222c45d0a0e17c410d85ff0a021112283c659110626f484686070b5e06ec4dd85870bf2188475d8305056241c2267ce8b1105102654b8409156e2aec55e85610e6226d2204ca1d01be2aac2678879026a141c4e082b7060e102483881bb117e40540eb89448a0f15846b189be899f037c50e8aab05da296c56b908d03762704204c2b7060e39e43529071042e04c445f8833068f160c04d825685db1cc44d94133959a04cc30241bf837e17fa169c9bf0ac2270209aca590ac2296a06fc1351dca04d406f82d315162864543845d15220d1c50c85f50bca26bc1768a8f0b2618c43738551087e0c221a3c45d20f22a3c4d782ed856e370a169ca97026a037c16987c1154d0b4e55b845d05a641e42668e9315910b4e55b845d158e2b2428282d30db22992169c3eb223904d609a8a88843b164c394421b856e17c42e64135954e287406f813504362a8455283eb0a0215dc10c88af0c0e15f45498a9e8437086c83c84cd08ba0d5c7498ad7088a015210dc45d0436087456b8ad30a020fac2bb8ef51d120bb429885cc843b17f4317421b86ae3a0c6c78ace826b287406f8a9d159a117456483eb1d123a4c2669079158e17bc2828f2b1fb104ce24a8acc81bf1cbc06f8a8b150e117484086df09120b8c6dd893281bf1cbc06f813315320d1c84086df09120b8c23e8113127104ce06f872f0f822a5a06fc72f08122a745648ab707d6117456587770ee63a247498131026604d426687f110622994563858705a61de42b8821d04362afc28386c5099e3f4c3e4835901be3bea204ca251446286c50f8a2707d60d5c2048e828e5f2a2454b879f143a279c3978abb15aa2b642fec50107d611741ab84771c0e3a247e885fd1e551cbe3cf8a1d13ce0d5c4ef8abd0e5e2ae24efc79f143a279c1ab89df10f20fac204c4091de9277e1ab8e0713be2b5a204c5a50811279e5648acd15962adc22e8e891d2604c426688310ef22afc24683ec8ef300ec3bc85f91f060e5c31182831fd11e7e3cf8ab106ae4114567872f15a51e7e55b8ac915961e7c56349df9ba235324e4c9af081a24ca456c029115922d617182d88f830d5c78f80548e0b00ec4af82a70e091eee72e8e530f6712d46eb47af954a11b4566479790ba22d23b4c4a10e7b137c27d47239e9e2a9238dc4df0c3d1ac601d87968b9344f42e785d9062209c4312875b098a18545b6857b17e90d062fa87d904cd0bbe257901283d700ec0f542d38bf209c430f83050b0e0bbc2e4857280bf0d04625403b8076017c3e0871b0d621c8c16984a50ed11c6e38d87c08e4743143e046b180be1f0417287230f8206ec39e89e700be1f0467e87b313be1ac43dd86ef0f5d26661988998819f033c16b497b85761dea3d6c7e5094243da3cdc5a10c3d1d960eb8a108e6b0b5c2f084848e2316047d2405f8e7a017c3cd87ad12f60b8c38889c90eca00ec20687348f5b) (ReplayFast.packedGroup 6 0x42042f4861d0bea122410f84611519087e7d2821f06821bfc266862e86830fb455a421f868204bc10f43418fce2aba10fc16122ae092c75740df8f1e033601c80cd01bd078e257848681bf007c2f481e301be2aaa0f1c01f01ef17a453d40cd949e2ac407b821f0682078c37a90d3138240540dd80cc83c7087c37a821f0682434c0f14341959a2afc24d8605064a16ac27b421f80722aac0df8489003e120c2ec85e110f61d440e041bfa1a62aca07bc0390eca24da01cca4f15622aac40880f7007220a40df9081091220c457784cd1162070c80a84f3136d06fe0df85f5003e118c1a48340837f17d400f85e91d16087c0df4349899a007c23185e91d16120c2448543025e0d2426585e31ffa19f22a1caa90db6150a10fc6ed043e17a424286ed1aee0e1c0be801702a921064db83ed135d20ce6bb8386906341ec480482990c62882408c0390f1f17d43f2801e81ef00e400f85e90c2a03dc0df84cd0dda087c3c7480d94b2292c36d8a528f1f120c24484f31551150e35289ae81ef12842a180cf090e11940288387082e3b8410f8160807300e48b1803901ee1e3c40686f5099a20442798962902315844d18ac2901b2afc566849b1345061e51181871591201656c896307da2a523c7c0390dea181455940cd90a603323a3c60503c72b6454a83ed1589061e52a89b921c222da07bc1870072007c17381e30bc2118c23384650dea12bc08e80f71b411ace15b81f3220d03de01c86f5095e1acc2978e3f0e8e007c2f48d7101ee187c88288cb1c5e38d43c78e8115651d1e2fc86f5095e1aca283c21101e208320f1c039163a007a078c0f100e1061e00f80390df62c72088cfb31a4d03f62838a2880ff3ff41844039830e007c01c85d903c500e600f803902220b9c0c3807f03022014310880d12c20a0413e80091b4a382c4ce89bd0432220a03fc07f0102031c07e8746901b061c271847a900b139427188051a82078c2ec8621050209f42f481e30bba1784464816109f23cec04b81b90dc920166a0847a830f00e4088827100120b9c7128a4f143a0c1c4d94111830e00e408841ab8cca0934107411185ce044418d40399556007c6a081ab100a007c1388623001200e20d5c01f101a06ac558480d9a82201637d81e389f2120a0e9cd410bd23a2c0f181d3129200ea0d5c01f0bd218546a08aab0df620340d58f83100a1612406c485069a17a430a8d411636105c1be81610d4604bc0dd90511452296c404c6a5138106ae30c82830356099a402c1d705ae176c30f826705061ffe06a85a08fc30b943cf4575862245440c581850e4615d2153c311228644f20a4c4bf16da1312011c31105be008c76f8149054e06523b9c2a70ee51f560c880d88fa3008c2e4c4df0b91008e1888f0512f60aec16f8edf203e0a5c01146d9a0f2139436c401f803e2a5a10dc0ed0145007e00f8913043500ee01d88408f1b00ec3c640b1807602c23e4c03b12bd1f0601d88108f7300ec40646fb80761bea390c03b0e41076601d81d88f3f00ec488437980760de23cbc03b101102ce01d80b284f300ec13c477980761f423bbc03b1acd1dd601d8b68801b00ec006477380763d4a3b8c03b12051cbe01d892e8e4700ec496470980762432381c03b0ffd1bce01d87d48dcb00ec68446d980761f82361c03b0e111b0601d87028d4700ec372462d80762c8a314c03b228917f601d8ff88b9700ec3dc45af8076371a2bbc03b207114ae01d877489a300ec379447d80763f2a23dc03b1fd111c601d8fec88bb00ec7c9429b80760a6a204c03b1d31036601d80d8805f00ec01742b7807639fa10dc01f1a3a021e6f18ab280ab15f4549401f803e102404385e51d16015415b88b11b7224da043c40900aa007c15b89c906ae043c2fa8ed7091211f202ac0550436007c043882c881325d400f42b7803e25d42bb40878bea179455588a90cea021a00fc01f08120adc4198945014e1a8a15bc497126d007e02a821b155610246a0801f09a20adc5558471128a2af4089845d08f5007e268801f012511ee3d7847a89a300ec26f887688e3125424b8eeb127d0ade2fc82c7056d102610d80550bd63e5c5558471155610243d78833021e11ec0ad845b08ba04bc6498abc8813125439b860306ae170c204882888e317ac33a80a7010d086e10d8a968647029c302421b843625d423889b284372aac559821b15610ade25681c180760c8a06fce8b0125015606f85f50c16015406f891309be06fa085c4df1926070426440df952e015408582b709a215ec83e80df143a2aac5598aa9105a2abc49b82b50d81134602a8a1d056e042c2bd84d120fa037c29586291a3a22c442e89368a572b342fe85ae856f2a5c2e5810b143a347429582b7155514ae5558ab30afa14aa2e5c0df00a914ae316855715262ab215bcab30c5a22c42ab8aaf13662ab415b8cf31b79042e1768ee50216244c176410b95620bb402a852b021515c610c85728a5717d426f8623060a17947458571149d042e0858ee505d905460a884c88217042c55841ab807603547f4410b80aa172c26684df03562a1c54d810b0db506ae02a85cb09be13340d5862f0a562a32317c6db1551172e55582ed143a015431785cb149a218c54d45cb85da3c7c02a8a1d05da2aac5448d23060a0d5c23b845b0b96443c178462f8e7a)) (q (ReplayFast.packedGroup 6 0x165c2de81910b2902b62af80ad0b2636f418287290642248a056c55f015a206441f91110ff102b62af80ad0abe0b2c08682ce8597070c16588868abf157c49480c70b2636f418287290c621d943fa8357064224823fac32112551d9639b848d12d1157e2af89290eca4054494855f05961d9640b881d104225fc3fa455f9c22157a318cdbd20f2060c36c84d28abf04547a889e885970acc3b282ca869f0d3c2ad855f0c622ac21a7c34f0abe2ab2435c60310bb17c44f548538112214a318c55f10b9159e22d80d08abf157c2b3834f16b2344c318485d9a26007a359c5870ae517762eb85dc8b2b165406c434f90ba0d3c00f86b303be21aa0eac1d5056d21ae06386c10f45102643e80cf0906119c20446b390d61acc42e886f837621ba359c85d069e007c28487a307020db435980d090df405449b486b90ba26ca37ec4df0df9217624e856710ba1e12359c0c70bb21aca37ec6fd0c451c1e635870721e632823abc757192a0f04716485d92a618c2426c5f90b2636f483c84e50b8a09fc36c831a90570c844d54741818e17e43a285931b7a0c5414d85bc8c631274740856513d10d3e31889770c620d3c42e89b1154222bc3a081df1056293450890e1143520ae3a082df200a18c23a0c34f10ba24d44d882b3109a2a8c2f88741149a31d44574741926a21ac0c78741105521ae2fd8d1d0c052176426834f0ace2c521a7c34f0c62077c31887a3069a125439b4853821e00020a0c1d30282137c133449183be21ba1a7c495069e214c49b434f90ba21342b38491069d217624888538c621e0673e81bb0f021e8a426c9530c611e061a687368c63007c2b3856516a6007c24e85650bf2031c549859320f215ec2e287290c621b643c08e8113b51e062b28e8113961e044fd484586a22bfa341c4e3032601bc2c545dd8bba137c341871a908303141574833a1ea083a418c3951f16187a417c36b1e8120a628490ad0672441a40ac375093e2012407c1df027520160638805101e1202408c1bb1009203e2328467101120360899088901307840e8802e900b14a42ee84808fcf0f041dc8c6086f70dec80e8e9e8fc3125458747a98f5203a405180a507c6448400d83948fab125458847d18aae2604476874b14751f1e685898a8f1f2bec5c34779a01e373c6414765a122070c3a94747818e1f5233ec02101bd18be1bb84868c0f11a423583f7162613222ffc5dd090517162a8854b087e261a2e1c0510f8d14fe2ca839f0aa113ce2448e7c8917118c17842f3821e38120a2c49b1695041e0a2810685e317a41798f6c85a71de43e041bf9a821bea011cd410df6120a00fc0230bea182c00f41879f663c1209acd910075007e00f8023149e420424485f50fca118455440fda0f21d1c6de409b89d2348c0bd8c82807315f468c4023956604d404d8039062236f407e8aab0046181c0df82d2804700e409a801f013603f4178818700450bc653f85c90be63bb40c782ed9d0a1a240a742d38c0e26ea0dfc93f222222e207ec1bf0071026e01c80fd1556026c07e85f105a5026e4db849b013613ca169c6f50c0506fe0f8801e830f07c4010415b9326057209acaab00722acc5278321060a181c6de8aac81fb03f455580390c0e2874556848b0bf2164c38d8aa681fb26cc07e801f00722aac2f48675126e444445840fd905a007c6a086fb0cfa120a01cc187007204d43c889368073061c07e8039102a2404086815b025e06fc4ce8ffb1d7d06fe0868f20830f03f44e882ec82670d34884412b9c721882011c7d1004503f652780fd210204ac0998135126e043419082cb02b60c148744133956204ac555813318ea1d9445f412b949e03f484080fd1562007c8098039155620b40958a29157a04c4404412b8ac2181c30085c30b8a2de450e8aad026214fc17884cd060a09c207eca4f003e03f45558187094212240df8b1906420c1476c8587158204ac10b826f136e1e4449d41bf803e061c250803905a5061e2448187155612240df40fd81fa1b7c33e42d389122c6441741878f0a2b6209ac039105903f600f80fd0942293c414907b10c626da07ec62f05ce19642ff80fd030e21e416981351562158487088be8bff12242ff462f8912007c31784a10fc21334406878f20f6289c50c86db14411f865778a4e8f1f21044df474783061bfe89f831a8c5f1bfc244874701fa18bc1698e8110091d46149829f01b11bfe00f84a10cfb1224043462f94aa41ec4dc45ff8bfe296c31783208bff377c2ff462f9452296c18389c08a873e7c312434981ca3f02177ce311a5e38ec3c98e28812f20dc2d040398072025c00f82ef202606160c781850906176415342ef8072025c18891510fc20bba1a0c18b030a3a843c6814706010bbe01c821f831e12ba04bc0391dca025a02fc05f18a210042038c4e81ef09746f440978072007c07b809683c7400c3b841d3901e0554272862281ef063c58e85e90c2a063c231846701be105c0f140df913e058204bc01f012e03da066ce210c45025e066801f03a6007c06682ef019a007c0f1809702c2364444f409781be007c2f480971065037e00f80cd05de037c0e9c5d91639037e00f80df02c205c444f903503a6352a06fc01f007217a430a824f1fad03360c78039949e2ac400f85e90072037c30e8fa50b0a037c00f8039019a) (ReplayFast.packedGroup 6 0xc2e30191530f0227520f2c061028a12341a780650ab603440f289fd03be0e4c1f689cc83cb051403080d1091a070628487dd069a1cdc4ea414580ca156c0a2886b01a20d3c1ba87a3018e04640e8803a828b03443ca834e81a301942b089e900c317c4301806500c21a0c1a7814500c201942ad856103ca03440e08b4e83cb01941a7814500c2156c2b08747169e0c2c0f28b51093e1cf427d84e50326108c037858c884715845748b3d14da0fac36b832483cb01942b080610ab62d3c063865a8383031c24f85ff0bf207944ac81c08617127c774901b06de18bc2cb83e71d7a01bc33b42118a1e0e741b184691c8505160308e8108460192030c14500c20d3a0a2c1450fa101861ba8061100907862fc84f2828b0d3c0a280d103c201942f888150c0625dc2fd84f1031e31d418541e1869e20540f041e5893e031c2cf81c083c301942ad87d51d0105161a780c706be45b2032c06503c205120eac735090a07940ea41e180ca27bc0f0834f00ca1db41088747212e2d745a989710a02159c26c476d869e20540f04747893e008a382c4df0d9b0e5c7c1859f08f519ee2c2907c86bf177c15e82bf0b961f72108c35f01a201941a7867b212e1b3403282110c051b36032835f069e034433d840b1d0119ee1ba880e86bf01944f780650d460d3c03281e106be19ec068849f14e60c841828307146617e415d82ff1c02188a33dc0650d46031c068835f0cb70b7c11145ef893e404a1afc065028b05142f7427380560fda111c5f9072e1c12108c49513c103461a7835f0422034440a91531abe255a108c0d1104620ac068c211044615842ad827306be0d3c03285fb102a1b24751885b140a0d341b7873901a22c0c22d846316d61e3c4058e888423088c2b0827306be0d3c24f862f0bf6031c40a86c913d2034480a8597056e06ec1ec81f30422083c19682e685e3137c152422380ca1d1c40e41b9844606e2139c2f10cb6156c24b89dd04e61ce232dc0650cb61db44f0465b80ca425c6af44f38b3e152a178c4f305e2125441e42f189e60bc44bb834f1f62046405284950f22270c443810d10e913ce178867b1d021e0440c41e180ca102c2f7411983c20462178c7850ac242441788785084715843f042f19fea019474082f08817125458a435f86be454c366435f8cb60d7c2ad834f09e61f1c21183750816204440f440b86ea273c2059019091219ea279c7c7069e196c1ba85090a5206ec27988048f8f0d7c2b0884b0f8e0d7c2b0849b0f2227ea3e3c35f0ac219ec40b465b8cb602dc8b54729862209c232dc7d10cb612363e3848d13a9196e33d881a88470dd47d8857f1d92108c68583e30cb618ca1afc06512e21ca41af482b80ca25c2205c811103e27f44e68891141a102c4fa437b8afe0dea411c56112d51e56244879488170fac205481d80ca27ba40bce8110390d7e032867b1d02208a008c0110d320d7a408ce810566122440882c88fa317ec0558e808f0b01944f789710edb02e439c47478f22213a341c5610d051ca603281448d472d642ab8b528d07126c5a245ef80ca1e122cbc0c70bb2045c15b42f193c215844ed42cb805e0d9401d40658072019214ccfff05f904f673b8252826f0a842be87671cee075c41940ad8d2a15a2032c34f026e019414c80ad0b321a8c16540ad815a0d3c09e806f0bde3f9c2c5413d80ca0d3c09b82990042031c1658a7f0df61a8c3f184850e46246442e813d113d0a66063849f0382166c14c85bc85970d3c09b8065104202b4010883f09360bc2032c0ad069e04dc16586830b2e17bc301848900c91a0e380849f09ca1a0a2cbc0ad11062d142ab8b468a370b9c32742f18fa22d12165c2a9071a0d3c15480ad0e8e205c09b87290a360c442f98eed032a165c4d6806f22420bc4153814f0bb600a416542f18bd21db430b82f11d9e083c16081f68a3702b41a781370e8e205c15488810a36220c415887711ce030489088570bd2118c3f182a50996185c34848838bde3a5243bc0ad0e8e21dc41548818b3216f243bc34f015a1d1c40b88e7026e146c0ca817702e2320c42bc8570aae23b457b8b65210e2dfa42bc85711d62dec83f8b6290bb13a41524137818e21742bc813710ee16fc3cb84e5200220fa43bc0ad0bde17ec05586028e53031c3c3913900de1ca418a872290bb02b441f87e10aae1f523a3c2a90b7a166c2cc8746907f02b42f78602905728e42ab8a3a8e8f06243a345ef8bde2172410c9d706ea42c23e3c49513b11a8e06387f90df612142de837706ca0814351479586ea201228dc57b06de1f1c28d42c385861e5240bc2df1e0605d43c3806f03291e1e154821504261e1c13f832e8ff328f416a87f586ee0d9436147a583fe16f23a0c2d90a7f077429540ad818e02b43a08630815b02b4010821d0ec914ae36182d4858f0e741f140ad815a0d3c10e87a50eca41e46de81830b2644842fc82bb058e14ac2de81ff0a7d1e9641c8765a0f236f40c184d28dcb073c0ee86e48b2f030c0ca42cb84524282056c9530b2e02b46de830506422492056c597069e02b416589068d9b1b3430142cb8be2180c16586cc8b2f02b41a780c70b2e164c39486310b2a03422cbc0ad069e031c10e8dbd0c620c142ca882b0f4a0c8444045959b7a41e40c186d308c6157e1cf84ea85970aa4063849f0f7e))) (q (q (ReplayFast.packedGroup 6 0xcd64c8847680bf087c02f81230669102e2058b608a571d4410744eb83e6083a193c327024631120e2c4ad038912762578022893341742db4497893e196a240c3810d05087669b8c9f043a1f8a1e7c4811455055606f80a1018205521ccc399079d120652f89d3118e4384583446f9c0e2e4a1a4c037069111960f28a748727143c1c942af84ee0aba204c6e107a642f4659435187360d4459843f9a09e2d7a1a8c35106aa2c021cdc35306aa2b921bcc70b04321d621b1ce7107f10d2e5158edd15e90b7e06b8840810f034c06082ae80f301e40c782df0f4e021c29f8fd6810f0b7c04387a700f2064420486730f060b542f085db0bbe0c8c1bc87c906260c54271839b0c3e11bc1a583630cf51026154913911021dc203cc2df0e6e0b7c7eb81dd0f4e14ac16f87a706f2021c4ba80790bfe062c25587c907360f7c1b1832b11023f5c0eb840583be19ea03cc2df1fae102424b808712ea12ac3d3840500f1102616f80870f4e3f5c2028379062a0c4c1b2900f058e3ad4275861f0f0e1682202c06f040e3ad43b8832e87a306d412843cf908a2cba1e5c3830f810dae6c6860319810d1e25a8cb885c31b1c7bf81c5838a0b841ea83c9079e3292185c493093a211a10fc4050e9a35e20e2c2e1038a0f2c1e18cbe838b32ac1e88e58813300ac1c4408785be07144e8821f1bd6119404382df01320dac6248346813311947eb80510132021c16f830b07120ce43ca430b9a820c2a043c4650132120420480a705be17043c280868903008c1c14465890e029c04382e185c211941e283c71981119665d83cd1cd90fe656c8a95089e2b1210fc21f0131088e1fc89a91f41026616f8099038b03bc39d409985b2026429881c520460aa41098f03039e088c1d041c58a620714232805105aa408c361830b20fa0db42c24465947a071204cc2d9038a026423284af1e0605d40ca80bd0e8511963c7809981321dbc4e886f503be002424c8cc1003e0f8464d40998ede183c0ee809908ca1e9c29583390d8e2aca232c1c50ede1e9c23284808edf27442574499803e1e043b784988a6714cc29a85371c6514ce6f985331bfd061e78781868f8319c400f41c5838a3f5a170ce5b1caa0f4c65341c59fbe0b7c17081c50552077c10985bd0f261e56363801e8f27151482e42e1838a12b4170878f99fa1e1a382c2350f251bce7118da305ba37ea0e2c70505be07144e884ad0de63902382c7050bf6029c256806105be39023c0ce5b0f0233023c2c38506721b1a3c0c3c71cd91de606180d303291c1e2f58c7b05761f02019c03500660002338c7070ce11db665c8c79096a2d0a3abc3bb1b06048c6d8473ba0ae0b621b4c7570e750c2e1b4830a8e871194241473b993238ec1dd8e308e6f176c16a47359f12417453247058e0a12246f580a68e0b2744559870513a219cc39a856316a91cd658b8e1b16a91c164e884ad05be2ce4434810f1ae11bf62258b088df7106c2c246f99c6637fc29b8e448de719cc43c45c786aa14642e384768db341e42c985c48daf0a043104257810201f412b45958bb6387c2ca86208d830c8c2f1458b89be3e0a2b3c0c50b150c2e2b382d483cb079424d85fb0e860794244849b093a0c2c80389b286170794244806117060c2a35fc1bb1fdd1ac61b790cc8d070db4361467784c22e0232dc7bf0325195e2c0873a8c630a2c23e462f837e12120eac1df03a9159e2f085668bfb422c38241e38622078a13cc02504f106ce0d381b28aa30eb42a844238a1617f20eac42303a90c8e2ed832283ab35040ea45ff9a821fe2204cd410811165e13a87ce8a17142c417459585ea242a2abc0d30cad04e60b4813884f3006413c41b3803206ca2a8c3d3131910863ea8b5a868f1bcc16c4225868e08942104497823a0afc16a44239a821b021c9c34b0bb2153a191c5e10dfa324a116ce1f0aa1026604c8556843b03543bc4099813225dc2cb821d00c21b2424b421d813225dc1a680610615026604c81df05b202640ef8a11043a17e404c81df0a121f7403085fb045a20a40f981ff0646352c1b68381005e01f400586f8843b026428487dd06ea155a04cc423043a02621b9c39319e902de2c985bc8133108c05b809918f61b6204cc0b7084636f4801863080a701b41b9809900a502de2ca80b703c9165621180610c0a17e42f584890ede16543b282bb0bfe178a301c1231b6d17c6083862c8b83077416c44238846165e00f8061093a18122c6c2bb0bd63e3c0ee8a108acf28dc361422d98a608b4115851103c1108e211855780c217ec24d87430c0913ce26f84f18d7e188a26cd00907c5126e03087308847108c6a086fb090612240f2446585be178423384650d61108e2f5849b084629ea24dc061092f1814246c6010936451a211c49f06de406c1ef83e71d7a18cc20d439386ee0d3e15b8d54861718042e085f10a3227a20f2c0610c090706188812a837323442f141459486155c51f40d183e606e2032c39d1f6901861a780650ab603440308145102a07040f289dd092e243a0f2c1e5069e03440a281c100c2205418541e5828a0d3c03080d1102a07920e0c061028a0d3c03280d10ab620540e089dd092a21aa0e0c34f00c203440a28815038207962fd8742828b01942ad8061028a07941c989dd13fa2034487439380c205140f280d1091a) (ReplayFast.packedGroup 6 0x2d54145829307ce1224151827a858717e44ff82b785d6152a151c501162e264459985cd05e620ea149c1e504de032403c813103a60af416885950bf213c4272819301e61934128428b843a1dba067c26f05a2033a09ac0c904de0c8c16881e512ee1e8c09a8481066909be06480790eca079403c82d703ae074a098d0791b7a139426940c992ea03242f58f9701921964149813105860794064809316a904c609885eb051504c609882c3056e01e40f28293142206ec1378a7d15021bbc542426f94223d0c15d8ec3025e09bc10b8fdd04fa189426684df0546414c5a142b780f2065c16182d503ba0a4c63d81cf069e002415b81e5090a0d345b081e500f2183c237877117161ccc5c742d594220a4a161cf5501910a8e59a8b370a0a2cd459c9165166d0a4e06485eb1d16079406484cf16c223845ad8a35047e2d7a145ce8b019109ee4338b77123a2cda0e9cb610dea29d206fc3450c490326064883901921e0c06f419d930a168205ec0bd00e1037e0ce828b03be06ec0e980de82ab0da400f40df83ca01e406f80c916aa09ec2ff815484f7037c0f284af004608741fc41d381be032403c828b03ba0b5486f85db057e09ec0e9428b81920b62113c5ff0939037e064883901bd08761a887ae833b032436f415587f20f3c1ab853082a729f45c78a411416438447c4137887a187a06fc079032e04dc06f41358fda1b8c3ac870b0f321b443e540df81be04c603c819681bf032436f81e5026a05545aa80c90f062c5c0988b6102a612b40538383003e11b42a380de82a71ea40a94131962e0d7c098810f2061055603c81550bc2176c3c7848282ab032416a41358192401206fc84710aa218418589968193032417181e500f204d40eb865714220b5c2f082bf023a037c09d80ab095606745b081550f021b1c68f836a833b15f43b3819d0cfd055606f813503ae0b5c03c8a110439037e064813503ae0b5c15f82bd0bb6178450882e303ca01e42f5861504f6040406f81ab0e8e0a8a09ac0c900f204d40aa82270576263a113c0c9026a01e40aa81111a820b8c11381cf03be077410482d10f72041c363813b0956191c0cc856707520f2a113c0c9026a01e40aa82e303ca0b5c2f082bd057e1b1c09d9157074a089a0aac135019201e40aa8a1104f60b5a0aac0c90bd618546a081df040a05542c2427b89be13842f085db0e6d04d613d81e505c6077c10481bb026a2d5414584ab07f20d341cd83e7003d0a2e0f282e316aa0324317834d0a3a413c27f8b9284f701e409a8a1105ae08762ed873a82770b8c341849c826b03246a081351422081409d815588e216f209dc135080a284209ac0c91a820b8c03c813b039e077c0ee820921be055401581350716087400f84ad05c108761f384f907c60eac1ca80d70a8504ee064807905ae176c15f81d301be437c48c80e900361e3c09d862f07ce0e9c1e5421b8a2e2d5209bc0790439032606481370192075c50882d7057a176c03c821b032d09ce2ca853e843709ec29f8101041e0a4c095831b01aa13943cd410183ee0e8436b40c98bde032403c82e30bd6040463d82bb1422061c0e781dd04120814181821b04e60b0c3dc819709be1cf426284ad205e1dd41f142739d86053c7428ed10bc60a2c7ee82fd0c3216f210dc2bb14223b0c0e7830303ba31ec10d818718f60b8c80790130f0a0d9419d82f1095d086e03c814f032e04d615b8373026904060f282e3043601e40808153032e087626f88370c0e042c26282731625054e098821d108d04c60a98b5f16422b94516898307d604c425e421d90a2054e08780010dc202241a5410180f2065c2f781530302047408087010d11054e2f78079019208740f282e3019e082424b801f10be0b440fd8205039e17ac41b87e3075219c43338d9102a61ddc2de86190ab21d3224bc497093e159a0a9c20905c6079400f86671b221b940a984f90cb61d7c3b681230eae36d2067c07905ae033c2ed878f89f213c22acc559148a2e4c5ba8a0f160a366c47d45ef9a260326064867a86bf200443388650fa62182064c2e303ca032410d807903be28441af86f516c10d7e455882714be214c533433583be04ec1a681e505c60b5c191835f162e029c19a40c98bd6032453d421da01e137c2f7821c8f0f1e045b0478594220b0c316478196aa15545ad421ba22e086c31980a3014a083c061801903ed03260ef813b142245b42ed84810192400c095446fa08a11ba307ca8514fa183c540477191fa381c47c476f870612b40538d7d194e048c0908dac843b087415244d789ae3bc4310474d96022dc45208a0b171e366c47c42a38e6e147c27884cd14ea1d345af8321060a18842c382a31de91d365988b0116e22e3c4c88e928e870c6c095473b8c8e3a8427846cf82ea188a113c12f015612ac0af81990186089c43886cf14e91cde0a08c928deb0c8463a889b060e2252370c89b10023b7447446cf91361a9444a46c789d21f620d1c03703451ad63938d50867f0cfc367406980d2007a0a2ceb902891a8e2b086a28d07350431783650fea18b416b436f80460dbc257467383ca28d21b7c36f0c5d196e70a8c648607034c11483028c1f2a0c3e988aa8c07156c35145c183ca2d52116cd39045914fe10586b48a632cdc46a8a2d13c64384533423d811208f2032c0650d85)) (q (ReplayFast.packedGroup 6 0x81c8358ddb1bd2011428b81a1002106a603b8dfd1bda08342d582d108aa098412e86a91bde37a432f81a9048e3dbc766436787ba012c283820707dd0d9631f80dc86c705646ac435f9902048c6ac43518d360eba171c42d05c50d3e07780f30425068e64081a31bb50d2e31d80dc868b19246f443438bea29947cc862086832f6430a433585860662193c17707490c56285880908450c4e2bb878d0c410c2e0f28a8314260c1c5234255860a188c26684f4839f0794353409589be160c2e985cf098e1c6c311817b0506073c04a8d3301e6095208ac37502290c0e161819700420c6a177c47f071107760ee82ee85e70c9c137c26f0d690bc6011897285df008c4b542eb8bf6041c17342e38b4a1152170ca15020e28220c5c18b01b10b666df87bd0b1d090e247846082530b644d98129149e0b8c5558243155a0b8450e82eb11620bbc5588c970b0e2abc282857085df04a452782ef1dca2aca177c24305e22ab2170c2ef156204a45278243155a1dac170879f15660bc62ad873085c304a452782e505c10bbe1718aab02521c64527412985c62aac6898243155a2ac417587b7156617d409489b30f2220b401087e5081a2a5a094c2eb11622abc50e821902510bae1718aab0b0226cc2068fa5152d0b8e28a801e85b3008c49b4243803e26cc17185090a4e15fc01181e5156617dc3d1882903e625dc49b89b30bce0b643b5840d0f222a5c416838110fa446c48c802f0206090a171c02310dd0b6616c82e183ca2aca16cc749003d0b5e2ec8ed705ae11fc25185d90fca191c2f085e90612065c0b081711a3e1f0216bc46708c617643f2905508fe065c6df85810cf902f600a80bc85ab008c17342d38352008c0f342259c0e42341a681bb044901fe03f83a285a3039c3408f3504620ffc07442c585ee40d20d6c8ad0359013679d804c858705d40bb8d22858313e458984c6857f3b641758a64824f049c2a94129936639e450e4127824e04a40928c6885270a4c0b04099802e026215ec303029e2cb215dc2751db10ade7c4905d0c3d0ac6014801703cd0a8e1bc87ec833b0674532429382e20e920ecc1d904a10a2e68583e1083109ee204875e84e71c0c20f426f80021c9c11c8d5a849f043440042279a3a12c410e843684231fac24241eb89ba0fc40a841df838639ca0eec99b0aaa26520ebc6f103ab0e0c33841d38706129c10e8d1d1caa0d8c5c286fd15b1073e4728feb01b106e604086b6820f01840834137816604da099c4e70b3a3e0a083c605020e063c246410780c2008c09981b9039e1cc408389d4839f1cc440c84950c0904ce30281331ef906fe2f484630bba1b020dcd1530c01034628880d0804b006401241ab919a18220c3c4430681054e21d87e28287008c1624141849e06aa09dc0231ed9034616080d0804b00940f54135a216187a098cffd213904568588528822303843254107822a432a07ec08911a9033e2a080c98ce20f8c00f4079915a3b9a036c6d505dd013602690de80d317e47c186210a92060c2af40658626258201dc3150299008e4ba80c90bf2008c15d8c7b0bd620e45088187039e075c0fd8ec300ca00ec0a1862d0eee0d0c84e839280cb008c50881dd039e31ec06487070a1e1e1201dc079032e079401d80231422077c2f580c90bf20aec0eb88391d86073c1818e850bc613f410481bb072e2d54032851d069a0f9c1f1853b09f23e0a032c0231072284410481df019217e415d85eb0b1a12b41848068807717ac01180c90bf20aec50881d71d86073c1818e850bc613f40f281df03ba06ec63d803b069a14745aa40538ac6171a011c0c9201a01e40f280230192014c5af806522c61d04234806d0a1e09bc5b08b17200a0b645aa81bb1d362bb41f98211098a007c26686eb169901b60298023044e01e4029819680cb014c064807901fa01e40f281d300461e0a029c1e500f229d402981e50cb22d7c33989f121c22382029c0230f0601e406481310269008e03c81e50046033c083836f162e133c5b080c909222d548b1811116be019403682d11a2e007c10880530d8501b606484911a2e007c10885f105ad019603c81e5019e041c26780c900462d7c1b78b17015612ac5b0849116aa458c4c88d1708ee007c1a683e70412080c036806505ad008e06780c9072e008c2ef8d4112b611ea011c0cf00f2079408385eb0c2a160c01182d7041206ec29880c90922054c1fc8d41019212441a68355003e1b3427c83e6804703242fc80790f1e008a083c0cf0192079403c8141020e178415f82d1027606e43639157025e29d451a86a513e106e658b8aed0156264423b8b33069a1e8c5aa41079492050406780c90bf201e42f581b90222458c16b8107039e077416941b983ca033c06485f9037e2c5c0dc8b5505ae06ec1b383f8837303242f581df0a121e8c1bf81b9067d06fe0f280cf019217e42f581bf03aa18bc16b85e316aa0d340dd84fd0a39050606780c90bf201e41cb81410bbe350423d84f10b3e0b0a0a0ca4900f2032409880cf0bd618542fc858503be1e8c13982bf02822462139c079019204c42f5861522da1612067c079019e065a137c5f920f236f42c982b6826b19ec03c81e50192117c0e940cf8192079403c8131019e19640e940cf80f20324098826f06460b4415e82b103ca04d40e98273019e) (ReplayFast.packedGroup 6 0x35c3eb83e2814720dc35380e10fae35bc6ae8d611ad61c146b4403b9a2610f401d85a0812b008c007851a80cb422c26f80b1001a3c94649403b887a030c02e85d91926137c4c2800f0bae034c2c383e91eaa44d401d8147032500ee0f28b5b004614a40dd87e901f1003e84584df0b9200ec007818f03121cbc032819102a2036469186230c4a0fa413b827d004617642e78c93162600a400b802b013a0fdc27d8095082219840f381cf1f5609bc470810711ea23dc3f888f2812b12b48318484801f04cc06a80c501ae00ec26f85c9031e07ac0a880a3087a10e48b8813709f608ac31285d905820ca41958029002e0e840078eb10c9d003e32783dd001d00ee26f85c90a3e04940c7803b012a131409a80d5026610f421c83f5191e45c40a686250052005c194839106561fbc1d08e97001f01b4022800e826b063c09a80958b920254745413589be1724092803b098a0fdc0158189029900ee2ec846b0076188a092c4df1926132409a84691d1a1ec208ac115024a128c011848902b22d844b983ed02721ac457641158946008c4b981650946127c08a88f082cb1224251802312e604945b088e113e20fb4576911102c73d545aa4115822a280a0acc4a3093e2d32092c1f1024904e6428879113e10496251802311c2128c4f8812512e504b6245820e822b127c2519015222206ec08a8b7c824b128c888882116a9047e252902082372d5c59f83eb15d503fe6c38d8507a6317a07dc3c1025103e60f2896f1e32291a07bcda710a103b627184e50535039e19682d481c703b4107406583220624032839701b103863538000816b0f1462d40b3821e043448240a99cee0a040fb802903620bf40a640a180a20e1c251872a811b00b400d81e6810716cc0ee407b81c6088401b8f3c80ef11ec02ec4df0e360a0c311404d895602ac61f40479ed60372022c00316521be2020c3c7025100fe1e98128807b12cc1fe401188860362007c06116b5000e6fb801100062fc4020800f008a3204023834f002201040078193007e02a405a831d17e2000c022803d1be608c430a8f3b049a37b470481a2801f0044001800f0cca321430884110046073c6ac403f808200440018bf103120114640803f008f1ff46ac80170246047c6cb403f97e2000c00880451902039418e803d1be610a402e8f3b0c2a376c125824d007d01166428e8b0c650106008803d1be60174001834f032a065c0b1817102ee05d418e8dc11bf637bc03b80410c663e7411886771bd901061a78011032a003e0b9800e802335640088044807f37b46ab8de88023000c6ac815f1b8203e40ab803d1be610a41a78bf10cca011c1d681211b2e04946fc83671be237f400884ed09f237ec30a83af02723c5425a86ab1bea31f420a90271bd9004601e8df300ba0d3c0018d59007e04846cb81251bf20d9c6f88331008e057c6e0816500ee19941d6842901f200440218dfd02ae06640ba8def075e1a7432f86690c5603ec7ca817f06ba140c15c81a4807f000c33283ad008e35640af8dc101f2055c01e8df300ba2fc401f86150656081c14e8297204e37bc6ed8b25082e01041158df104ca37a201fcdfd063a37cc214805d1bda039c2d5803f1bfe14cc337868b0d7a0126030856a807f057c1068ded01ce35646e080f902ae2fc4197804d0f160ffc6fd8169035100f6001803d0cca0f6c6fc8d59024a00fa022cc81024600fe0908d96807b0484007c35f1b2d000e0908d970006003c6fc4003800637c40908d97069e0d9c1af400f824a3562001c003078a37f2001cd0f080e00fc1a68003001e00f402280831bea106c199835b0046072c38a4045850a320402b8407007e038408d826d190e18e431f863b09da190c356808d0b6a11540ab82310b461a7c2cb81631bde03fc4fc823a807b000c6408d0f0d320d92007c003190237b4687834b080e191435585b50e3a198c11882351bb60d146ff40039a1e101c01f8003002a01246ed8d591bfa145c05080451bda1c7401e8645001e29e2022c407007e046c022807b1be61a5c1ed836108ea37e2050cdfd0a2e101c01f834f07de046c03d866b0d2e05fc059836080f7101c07086450d560234229815702b213b403d8dc0808b101c01f8331008a0d72001c34f00e2343c203803f01c237f400182071bb6145c0508dff0b4a0b8c3558f150d2e1aec1d883610ada37cc24a83db1bf102866fe80c7069e01c4001811b1a1e081c6ed80a11b82145c0338407007e1c246fd80f70259072e0898d58825b101c07086450d560234229815909de04b208dc42d085637fc3848dfa814337f4063834f02e20284212842d0ea21e5c3b982af1bfd02866fe8517080e00fc07080a1011a191407bc66b0d2e05fc1b08d590167003c08981ca814305c41a78157032a13b422986ab1ab21a5c0878360800737f40118d0f080e00fc1a680e1069e37b410685ab000637040b880a108aa1aa4321808d011e055c1188235032a37a436482d3071a02e46ac40a18852109c2158df31bea13046fd40038b56031c20380e1069e028408d866308b211546fa8dff09da1094215800d1bf637bc059877904fa055c0018de881431aa43218363011901161a88692802337f41a783ff014208c4022820720d600446ed8de906ae0d640d08626808b37f46f6820d0b560b4412380f68023)))) (q (q (q (ReplayFast.packedGroup 6 0x4c00e41878026194a0bfc4e30625035e086815c80a705a41d680531dca035c0b987350bea3b5c155817f09420cd20bfc5f500a6145406b8169075a3b6c105817f02ea07520b9ccfd03fe066a06bc02301ae061c02981690de231c44a540d7832605cc0c980d7202a222a06bc16900a6444437880d7138d061e0d08023030e25e20d0c0b700a5061e02980b700a6064c0b48b7311c6070c3788187209d05f60f6907882f705ec0be8d22833717d436c41938072014a0c4c1b5115a08ba0c3c35315e505fe0b483ad122505d63a28cfb0de203fc3cb416f8bea3b6c83c85930f4a1712029c053004625f40b4816f02ea2c7a029c16f00a62c2a0bac35501a1014e0b4849300a505ce0e188d682df1b7c17287ad0bea29a47a180cc81db03b42de41678bb61dec0b385f90622168431288730e1905a60b4816d83ca2d0a0b4c16902da17d43058a690bea44ac58585f504862cea0b6c169004606f449c4169917604a20b2c165046e08e45fd416597be08d45f04159879a04a20aac1551c3a16ac71e41558b4a169c70c401383ca004c3e1415182262c320a6c00522e5004e01185e5002618520a2cbd7179a16a45ed413987c604a209bc1e516b504d672e8e6f078e330a008c177002104ce0bb8b94816702cc40c81131005049626887208217042c3c341118aaa2d52085c6a30c062d3a083c56116b503fe27286ce81f309dc15d40df8586347a06bc3531e661472068c113220502ee18881c10c42030c0368194816309740d09042812b02540af8836814745c41fb4097a1220d4c1aa8835021a251a04ac171020d020e19e82ee80ef073406840258052009203ac17b058901b60c7818680c701bc2b3403b84720572018c1231b69007e77a85ad08021462007cd8b078e35fa002c4df006200142f482a520c6403a002c1e5003e001401180630d4e003c002908b0076162c26f8271072e167c0188c9302f6036407784c5003e0c8c01182e71eaa2f3c83180ce80c7018c746803080c7018c01883ff003e0014011803b0b16167c26f873d072e422c276806d0caa036423e80ef0d4e12b46b98c571ade0eb40198f5a80db116c00f80050046003c01884df00761cf424490791eaa01b4353807700ea377446a407788f2259203ac075059a070c6ee8b3080eb3774516406d904a209c434881310ce21840ef880080c70014011800f05cd00c6018908b00760e5c2c5859f09be09c4085817b01b203cc007801f03ca40ac2fc81bf000a008c39e84ed08fa03bc35382e701c212b46b68c571aba35846b783ad006608d4088403180760e5c26f810b04e217e400f800f02f6099c0f2902b037e17741918005004639ec3538f65179d007e2fe803a800b00ec1cb908b0bf2179439e84a500ee0c8c184858b0b3e0b0c06c80ef08fa137c13880f30ed2003c46986df0046007c2ee810b0bc6153c81584c303f609441798753000222c432d80ff1186100c0028c60803f00ec39e800f09be162c3b484a521160e5c2cf82c301b203cc2fc807708fa03bc19185e5061213cc4698023022e43c406d84ed07fe3a2c18a8229003e19c413d8f8f0f1200c40314065801609bc84885630171018e25982f30ea6000432d808f0c82066c031816d09a9018e6a383d318a901765d88c31076a30aa022c87f0226235201dd08b09be00ec022805d09f61da481284a50866348c39a800d09a2007c07781d680bb003c02281e509be008c5ad805d02ea019438d80630bb213142a68d0b063609fc1738b290005019602e81750046003c022908b0b320a0c39184d101de146a031c1750046003c0f284df0e3617642e784c51926153481590590636035c17381070cea10c4470405d8046011484584df0c46189402e85d90b32166c2628c9308f61534589802b0de20fda022c03b008a01b426f86230bb2131468580a309be189431185d9098a10f4032825b001e324c0b881e500c63ecc1f485871a46008c2598193020e0b9c0a380751c461bcc04a830a80eb000c02d875509da020c6cf8ced1b3a10ac03a816f0175020e001805b0eaa13b40418d2913da025677a8a0a810705b421a87c3017501b602284df0c4617646498fb30c4a13147658d0b1a46008c01d80a3001e036c0c680ef01d60b9c0aa83ad0e02073c0008d6f1aba358462b8d431ae635ac03a842b04ba05b40d740458146137c02280c3018a03bc0ce8094808b05d4007908b09be01140068283087a025c18d404582ea00ec051800f0e361764649902b0162035c13f8317020e137c0078a6500460b9c10984df09f62994011800f05ce1c6c2ec84c51a161abc106804500da06ec5ad80831e320512058c4df0e361764649800f211603e406c40a3801e422c079805d20b205d426880a30e36186c0c940a382ea003c26f843d012f1bdc0c9405d81e6137c31186250bb209dc262843d00c900ee00784df1a2600ec079851f055e037a01dcd13001e137c01d84c9098a05c42ec826700ba1c6c0a380968077137c01d8a65001e189438d85d9192607945ad8d0b00460b9c07c80a301de02c413f80448147003c26f803b0c4a05d438d85d9192603e4051810782be18c2051c4df0076003c38d85d9192603e40519137201d03e606b8837028e150a051c00f09be00ec532802305ce13ec312871b0bb2324c81581e51a1612b405181470a86) (ReplayFast.packedGroup 6 0x2edc1198bb880ef011c10740678e3e1cb202ecbd50a6e2f22023c0470bca17a403380790252020403b805d08823e0407b8ba680f301740238077220a006c078407780ee020403380470bce17442e785e50a9e00241508079175230b410380d700f901e6023808100ce04a41dc8079175901de03380768103019c067405d80ce017403bc20103fe2e9202ec081008e179c2f2861300ee082c02e84990012308202ec08100ba011c09485e70bca029c004871f05422d6c2b288f2814f02a403bc07700ce01845d840778102019c02385e50c262d6c053828b00ed02062e885cf0a9602043fd40a780ce011c2f385e50bd2029a040c613008e019c2f385e50bd208040fc8bb317622e7403080810ca2029e1c1821d174d02060308067008e3aa45d585e70bca1c4c1228ba71742145c2b78b8e80cf019c02386131d52020406d86508103179c2f480470706029a033c047025217942f4806718620efc04040678bd2011c09485e507aa0f042568c2e80bb011c09485e70ba2173c2f485eb0462019c0468207140e07e488383a700b903de1e484ad175d029e02381290bca17a405384ad18520f3461f405d80ba03dc6268ba881ef0ecc1e08ba680cf0444033807984163072033c11100ce01e4023812901ee2eb4093cc2d078230ea088c06700f208c4023812901ae1c3c07bc047025217942f487130389035e023861301d2035c75480db8e26106206bc20b1832082c02381290772308203cc0470252179c2f48613178201e45de83830ca2107c5df833b07760e240258b9880f3011c09483c51785019e04280470252179c2f4861300ce035c03e86510706036c0738079174d039e1e683c51759036e2f385e9008e184c042806701ae01f43288383025217941058c1707920f142568c3880fb04a42f385e90c2630b41e283d3184a01f45d440d780ce021402381290bce17942f48613187630c4328838318560f0c040c4ad187d019e0238129071e020403383c11311020604080cf976202a61058c208103021402381290bce17a430983b30772309c5d6807d8706026413c804b04e5011e02380a9018e3082023c0a90102184c2ea887b018e01f41d685e503fe082c1028bf717622ffc5e182570546126c02340bb863a0b52054c5d10b9e03cc0678c2101ae02a405d852f073e30642a787fb03f2080421e8be3174a30741a48c1a817703cc06785e501ae308403080a9084a0eb45ad80db000607e41008be3174a03841548199183a13b432e80e51e5a02ea070c5e70bca042a06dc5370a6a30642208c22815302a406c40d78b9e035409240cf8bca039a05dc5e516b6179c0888456809b17942f4804c8153173c13a82770c41027e61d8bb1025226247b383c7185501e61e98c2680ef2e7c5d48539176501b60db8a60803f140400f406391263c6409781bb047e2d6c86b87a30afe246202cc65b0fce3172019c19b0ea100a62fa81e5004625cc2fa81e513e217d40f28029000a1f6c2fc806d16b500a601980291fa900ce2fa806300f200cc5af8b4d0bea17e45ad85890bae2d541b8812908a215742d6403380b201e403b8063006617d45af85f50bf22d6c2aa84ff05661f4c4708dcb044a214203cc0630bea173c03c8f97167101e6019840d00ed018e03180778bea27c2031c033056617d42fc8b5b0052175c58b8aed21720d341ab8b5500c611cc29481bb21b501b615980639b862d7a02cc5f5162d00ce2fa82f0805317d4055401780f20402008c31122a200cc002818f0322005c89e86210aae004200bc033031e3b940f280050622064477680230bb2176c3bd8ebf029e005c015809f07f600a435380e100b234ec1c5821f15d901660f280f6805300140a780291f4a120c6aa8eef05da18942c0892680673b940f2803300b20614188913d00da188202cc03306223bb477280230d3e2e5402c8dbd00c6188415380bb0be61c64054812c80c707942ec81af09050166776819501d60c443bc8b951d6a1a7c0198ee503ca454402c84bf1f4a05240a984cd099638040a584af00c6176c2eb85f90ef639dc03b82490a5501de2c28fdd06ea14a2031c0230c4204ac03180d70349018e2c085e900ee0b2c00d837703b20bec06740598622059c06640339dca079405580330aea2d3457683ed16c100ce7768311006618943ad827d0e523b9425581e50046065475a86a70b421c6403182268067133477281e5062200cc010857500da18842ed861b1d7e1f6c097815f1a76074c1d684b902d100ce09081e5015612ac1888eed05d2008c18e869f0266065435380db01d6049c6a48d6518c6362402c816b04c200cc186868d0d1e18ec343818718de112414741b1910a21b44608e110fed061630d8185035f068c25741a996c223843be8b5481af214407b80d6834b25c44b48955089e13d20d1c1150955068629c800280e701cc0004031806232fa0cdd1410c4502ee776800503e2052430b80ba821f201c0878946807700ec167411b82362d3c28f819a82370684537811b168e07944318b5a823700140cd81a315d604dc7f9811b16b244b43da81288347111409b419b91b6008c4b6819b13d5068677281368337066c5a3840d162207943d68b5a83370acc1649111081a06ec5a78b1103ca3fbc6898b5b15d62d640d5844f225204a20c9c57f1111004e0098ec6803b)) (q (ReplayFast.packedGroup 6 0x31046088c3b185610642d483988003001c00182090002001c01a80470c2616fc1ee83db000600640f285e70ba2173c2f285e90bd613640858c1117d6004c02280491d9608e420c80e91785004e0008007006a011c30985bf0032179c2f280030ba20f742e783db09b2042c1018bf7186230ac198804303ca30ec5f585e90bd61a9c1d68253219a3b2c0098401186d00d600c879d187e00d400180470bce17442e785e50c2616fc025854f0215012e1018006806b006400081e5000e0f6401a804d008e184c2df85e50bd211d40258b3917c216ac5f3404d808e184c2df81e5180a309c2d58fe08097179c2f285e908ea145c5984035808e184c2df85e70bca30345f48c39185216ac28b8b90803317940f285e700322f4c01a821b178d00d630983408033184c1a080070006080c00081e50ba2173c2f283d90a9e01745ad400183ca000c00380470bca17a430985eb01de082403886650032012c12c8001008a249c03c40018c26011c12c85e70bca0d045e38bcd17a6000428b823911f1000e2f285e9000612ac60f85e50bd202aa001c0070bce17a460e8003025230841e283b9182e3cc460c40039842011c6008c1d006a13b400385e70bca16ac02683db07ba306460b8269000607f45f1851700c22e42026c047180230742d580c7006a001c2f286130f7e13ec077878d08ba0cbc60a829900c21fca003c007006b011c7b4401d8b5230ea003c00700e617942f48bd7006a12ac0558c38800f01cc003801d0c2616ac0268341006b17942f485eb05aa063c0e74007808e016c7d18057003a001c2f385e500e601dc18e832905c201ec118807d17e6098414786850c7601ac01a8bc880fb179c2f5825f051e1a1431d8fa900d600d45e38bd105620b7408e8bc480f7011c7d182910d0a18ec035803517922f4416e8121178901de2f282d500e7011c003821280b72e6c02d81e51fc1016e00e80731759004e0cf805b0bce17942f485eb0026253c0f28fae8027044c084801280e716ac5d84057800e011c10783ad0bce17a402b8073174e2eb4503833917520ee45d8407380ae2eb41e28bb080af015c0398c2701ce30ea039c057075a049c2f385e9000e011c2e18f3e80af15440038076806f17a42f383830c2600da00ec04718162e8c7d1800717de01cc31b8057008e2f340918bdd1e1e300c135801d0302303a039c04700e601ac01a8bcc80e7011c1368c050bce17a430983ad07760e0c60380378e261942003c007008e00dc60580cf00e608cc73b8bfc80e7011c0038037187601ec0fd8613027a022a01bc00700e600dc73b80e10093011c6088beb04662ffa01bc073008e01247d180070c2601f418e8e7704a6022c6088beb17fe00dc12e8f730d0a18ec035826d075a26241f08c2a80fb001c73b8073008e01247d180070c26094c0458c1117d62ffc03e83ad1312027c80b8c41208230da03ec047000e184c0398253011601245f58fa31f5218dc33c807c8117179c2f280610e4901f602385cf18222fac5ff808f0162310417482810ffe1d0a03dc073008e0852039c1a7000e173c0804049809207ec5d24049800e2ec403085e50bce011c5d18bad0b562e442f58613173a04f438b4007800e2ec4023807b0092001c29786131876022c62085451862262403e8c2103f601ca045c5d10b9e161c054854880f70124003808b00f6151461d8c41015302a45f581fb184102a62d482630bce17a404783ad078e30ac1c1871307fe19b45e1408f806e17942f585a912e2098c2f38c8b038607945c8407b808e022c7d181f30092001c29785e70bd630ec61887fb131201f421485870f423efc5f5803715ba18dc31c869b0c6a10bc61b841318a62ffc005807b1dea0722045c007176101f64c4813880e709645f58413006e2b7461b8f4d1e6d012600380471821001e0248047000e07ec60040498092011c0038ba318160f4c2978be10cba18f410a869501ad012602380071746302c1e9812901ca14bc2f285e90c2616946098545180e0f8c1f28429091201240fd8fbf17c2197401b86370c723f0434d86430c6a30243658413066e2eec12c8c5300f207240e3808f011615846ee80fc8093011c60080078a5e01f400385a70b5630f42a28c2d078204a41f180471f46033c01b8fa91f8218e461a8643087a104c5e0871d07fe44d2003c07d0a5e02a41d6807304c601240fd80d7008e3e8c29786b90d7a1a6c31f806b1f52001c0678bed0d9615145f2404980e6098c297807d01520eb460e804918461ae435e85450d3618fc60c8c6f000e1b2a039c52f00fa02a41d681f30bd625c40238fa30bce02b406780bb042a012435d86bd0d0a18fc1468c6f01ba08c401a807280930eb4297804881770eb40238fa30bca02ec06bc56b0ad217ac17540bb8d761a1405d828e819f2f9c0fd8c1c815b00dc56e8c8b0c7a070c05640a98bce17a409480e707820f4c6168c271e7e15141c1871300a230f41ff8bc101522f9a03ec5e70bd22eb42d5807d0252039c1dc8ba717520e0c3898f3f0a8a0ffc5cc805117662e74054c2630cd901f65d685ab0a5e02a40f28baf075a2eb42d580470bce179430985eb0ad62e4435c869b174a07ec5ce807d0e2e0f5c12c8ba9082610bc5d540a98bca17a420540a783ea0362040c555020d01f65ce8517174d01e602381651776) (ReplayFast.packedGroup 6 0x2312057c1e5015d03160f28446817f07944c140bd83ca1f1205dc1e50ec102e60f28b16816b07945b040b383ca27c2058c1e5169902b60f289728153079453b40a783ca2a12052c1e515c902760f289d2813307944aa409783ca2bb2047c1e514bd020e0f28af880f7079442c407983ca21a203ac1e5126101ce0f2891480cb079447f405f83ca23c202cc1e5133d01460f28894805b0794470402783ca21fa012c1e510a1006e0f2809302c500562318002801f403c001400d898a000a005c10d02b5000684084f9001a3d540068001210217d4469898514ca129409484a1002a008c0a6800b0ce20adc88284410f46009c00d847b0376003c05280b3202a017c087400b802a00340008025130a08a436f8d13210229942c384a50252128400280030046199410582090f4614a427e800b1186383c46e400b84de002c016855d023500b64b881131629000600686df210217d468988d314ca188c4c284a50252128400a8005004603fc2cb86af1eaa3b1401681fb0f26000402c83970a12314c23e807300ea05841798752805b083c291801c801b42044c285f50c46128425286df001a1d1483c873502ea0e0c06480bd08f63c72006c6df130a29942fa86232102129409484a1002a0014011800d07061cfc07f85970d5e00ac0fd8793000209e402c83970d9a08a43a9847d00c900ae2e1820f010601aa006d08114ca17d431184a502520054015818d1a82003436686650e6a19c2015d08114ca129409480150bea008c01586330ce20adc882854500360234071809c8057420425080230dbe29942c389850bea188c2528129002a0014001807b1d52441403b841b005a00ac04683190452053c0288079001e082c032407b8dbe17d43118f1d019101e60118753043e06c2006c00d22e21bec7bb4077888201da00ac0152101012e63984b51945005600a804b04121b7a028d091012e02e442185631dea1ecc72e404b894a012c39a83971f022b6c00a84a500961cd41cb85f500c2177c2508023074600ac0138f81025200140018039000e1b7c00781fb0dce07842c380ff01b2063427c9091012e02e4421814f0ac63bd46eb84b50269012e00a804b002a00142fa84a100f21294094807b0ce20e0c02880990b0609ca03dc1db002b01ec14f908100f6005406584e3011d005625281290942029c00a8027017a0e8c05483850ce102a62c1908e814f17d4092408f94ca17d4311801d0b06147c0068a650882023c10586de811f129425083ca80f700142fa808f04a2029c05484fb0c46261425080ad00f644f417c8161106d02b604785f504a2029c05485af0c4502a6272817e814f03bc84084a1225a03140478251015202b405380f5070502b62fa807f00c20bd41078e871db1029e896809f8ce204a2047c1b90bea420425284a10cca04a400380a90706027c04780ff0ce2024439a801d072e029c0a0409f800a17d40b7809e811f420425280070942199404780a9800a17d44bb809f8002083a047c023025219941c186711d520074107824b0f26023c007c00f202202d4630400f801e3192047d0910172025c42185630eb901fe2fa802300ed01b60368a73011e269c03f8a6d00464444492408f8072228a036c08f025201b416d8a6a80db119401189250bea001484087e500061224036408f804624940458a5d00fe29b4232808f0bda046c3be80071145023e535808b14ba0114530802305122492045c07f14da022c094856306a6381c538408b80fe29b4011892508ca42042518a6106ae034203fc07f14ba11946898a730bea4204244808b14c21f941f68a6a8117269c011840d124901fe0118925134e37142864017800a000a000c001002d01f6000813080f700040c44079800206b203bc00100fd01ce000833e80e300040f7406f80020f42035c0010275019e000869080c30004184405d80023e5a02dc0010285015e000877680a700046bb404d80023b9a025c0011e75012600085e2808b183420881e50089011e000861c808b068c289404383ca2d7a01bc1a912e500d64b9810d10a1007600086148033000414a813a8007000c772816c800729a4011800312cd004e2ae81288007000c009816d017e235a001c16d2102122400184a1134a2c2a001c16d210212242fa800308c227ca001cb410462000c010816d210212242fa90e108c228ba009c16d00a62cf2004c44d0251001e0008e8a8007008c4b389e50f222122000c0070006000402385e50bd2184c2dd8019081605147918489015613ec3df806f0012179c1ef843f01b2004c0858c41003a3042004c007000600041ec87fb008e184c2dc80190bca17a4205842100ce080c0aa8c20800700d400080070ba2173c00480030406152a004c001008e184c2dd81290032179c2f287fb001230c41db8c3a806b04a400c803518320ef461040358252006401b8c170792308200cc001008e184c2dc8001000e179c2e885cf0bca006401a8c3f183e080c2a5810a806b001c02182090069010e000800707b61fec2f385e50216308201ac00707b60f741d68001008600d462040438002001c1ed87fb01c100d60038c3118562fac101899917ed00662f285e9095a000400385e70ba2173c2f28c3f0012152c1018c1e802700042e885cf12b1000e01b81290002011c30985bb0bce17942f48009202e))) (q (q (ReplayFast.packedGroup 6 0x2e63a800b12e1006600c80230022034c05980ad006a1ce200dc0170046006c0028011008a001c02190fd0b82006404980df0be61ca40728179014900660028011002e001c01180450b82009406580c5003100962e080230022001c01280e9005900962e0908d0085006e00280df026e008c00b8011008a001c257837b006d00664b880d71e31005e077801701be008c00c81cf0022001c012806d02b600b200cc0b90022001c00d86a10ce5005e05c81130156341a008c023002202e4056840d016500460088025004602b43c880b28023005c04b8023015a001405a844f00520c740ab8fa50022147c2e080430a0202cc80a84f5099a00642c381e90b6215cc28b825d1e12103a008c011004602b400280b5005a02cc88885c100c6010a014c03b002e025c0148109089e13dc2448487069a00ca01dc017012e00a4084801500760fa400684cd0db61224071403b8052005c04b81090d8a0d3400740298052005c2768023013100ce57880428053042404580170212113c01482550641005e00280b5006600ec02180b10a3e170402f806d002e0fac77a8f4300a1017e047801120f6027201dc0430022008c019806512d2020c054805f00760a1c10c85c1047a018c03d4065805a019400b8043002208643bf830500a23a3c0784065804601d400882e901b239e403940518b0e1624073403b92d21d2c02f403381be02c2008c051002e19cc00880230066041c00280ef0112019403c80a7015e00ea044c673002200cc0168c7500d901460288025008602240638136811302242668673008603d42fc8509012e0fac74984bb08b602fc05e812f00920844314836d224d022633980890212042c09b87291f06161c05d80f68217010c063c1090b121b7404b40bb818e149405d4109800a02d2053c005064a029a078cc75011d01460198023015a043439c805081cf27fc09b40338ce600cc01180f0806700cc073410780660082080c19b1f4d000e04680028063362c357803081ff376473784b51cd503f665b84b5197903de01986cd00410146028815c81eb02cc2e08089222203ba074c1c30159034e019801a811300b4019c03306220c14190806c8067001c01980430a3e0224069808d05fe176c31040d38b82085c0698fd08113147c2e080430a0200cc10b86b28067147c2e080430a020c0417e808d0bb600cc3ef86210b0e383c04b403385fa176c180813f22a200ca028c0510112027206fc0df004603a4078c0b30e7202b2077c0230159037e08f90c705ca03a46ba80ef1ad20f846b580df1add03be06e8d6e81d3063c01180e90002073a076ccc3068e31e2074c18f09b6039e011803481cb140428e8e07018a035a069c3eb012d03466c08caf024636ba040cd2316ce02040698fa680d307442754027804e034403440e3802a120a070c1771f4d037e1dc812881bb0f1409440cf876604a2066c451025103162b181288007131c00140b78992000a04dc4cb000502360a380028103001409540678002037a02ec00106690166002819c80732294181401fa1fa04da00cc5811f06170409b80810b12007a002c0190072001401080590b7e15ec008819680b3001401082a9032d015e6c8805680ab1214254401980aa006402c85f5000a033416186ff04cd01567728058803301642fa860b000a019c68f805500b2344c2fa803900ba006436f860900ce001420e85910f2e023410782bf020206cc3a783e2811b008c04682090e5620c41f1406780b20174051817b09d2132200cc0590bea3b5c02c85f50072164404d80191db2400c2de829b2079006602a80590bea02dc231804d00ba028c04d859b0b2234fc68984cb00ce062c01c8019000a1e5c062404d809a0402062cd1f041d02de00284a881370164002809a814717d4011807d0145026e04d84a880b3008c0568039005a344c2e081c300b20b22052c34d1dc5016615a82b300b1015602a80b680d3009c39c805080ab01542c98069215600148b14069850a36f418280551fb60c7c05d405585520294494895300aa164c6de907902fa001406280690bbe14443cb843f1a2240f41f183e500420af406d87aa818b41e40be80ce814b05f483c80c5014a033e2738796814b03140be8797125241e454989a90afa36f44a98129050a0c142fc8005004610fc36982a902e6000c02180a50b820fac0588951089602e4056802d0032070c6f340c58b2616dc06380230afa15e40b980430b820314846400580ba000404b80050006000402183eb01ba033c01480e10c3e133425b40e180020014001804307d6344c48485c081bb001400180011a26170406e85871142010a06ec0011a2617040028003004616dc2be80430a02037438084cd1d26116c05687cd0059037600080dd1a26170409480e10bf231c409b40e18002344c2e0812906a60ffc00282230006010c1f580e101c6199c71340e38002344c2e0812906a618841ff800504461d14001804307d6038471b8e271daa3e04715884d0742068409b40e180020b5206ec5b70afa03743a2862103c60ab42de40dd8b6e15f468985db207e037409480ed0e01037600085f9026e31c42e040a5863e023a04cc0a501320a24041403783ca00da01ac1e50069018e0f2806281b7079408a40d983ca1d8a06bc1e50e2d03460f2824e819f07943ed40cb83ca) (ReplayFast.packedGroup 5 0x18c254800d0026005c05984848027022c0bb802d01923e9c03f8ea90032004a006c005007e007c01584a9011602d4011800b00c63b5433391351b223f2423f800d02ee010423e8fa70136023400e8053045a07642c2400d807e022c00f802b095211fc89a800b0cce3b54031800d00ba02ac04e812500de00bc048807305ee01b402b82508057001401f80470242007c254808b016a008c0058063005a0174055800709ae02bc03f80eb01e602b4008858700c2032401580150f4214f402d804901360fa401b812105e6237c09080cd006203440628035008a2264183888e806f0bcc4778ef511d5005e04a8665002e027a017c0ab007202da00fc03f003e00860478024803f008c033830f12d1002e031850912ee002c04283710232012c03c802121be007c0b88092803f007c08c8d13006e01a42e582c7005d008602490de8017007c4bb803f000202ac0258039004201bc058857f0016025c00080230a12018c254801100ee005404d8c470092016a05bc001016d019e03380db161902de080806e802f3aa47e48017016d028e04e80d500b101260828103009101860318116803310fc2f0806080230064008400b8146002a040c081001501fe03f800a817303e400540b58032229204ac01901290286050800a8167002c00c82d680bb002c00c805c81630b6400540af80320d0c0054039803200e400540ad80323e1a02cc059001502ae161800a815300643a140878032021a053c0191d3902960d5800a813b006413340998fca002a04bc7490015024e00c8d1e811f218c005408b8032191a044c0190dd902162f6800a810745c4005407b8032148203cc01922c501d688d800a80e700648ab406f9a46002a036c0192055019e252800a80cb3b5c00540638bee002a02fc5f50015014600c8a60809700640cb40458032229a021c4a10015010600c8326807f3d5c00540018002002a01dd081001500de00585f703fe08144bb90ad0f4600dc1eb839d1ce900de00c82de806b392406780fb1c8e1abc64e40338e6a002a016c00b0032019a014c0190526229403740279176002a012c01900d9007e36f800a803705444b440199dca002a00bc0170032006c00f815901fa31da00fce51096a375200dc03f01ba012a00cc019007e03746544019997a056472b401781da1eec02080fe8027023404d401184ce04047af8fa68017005c00c87110046006c0368011004a034c009800b004d004e68980188017009400980d3001601e2009c019002e004c01481bb0a5a04dc39980428027005c02280190026007a014c2870032005c12080850325009600880ef0ce6006400b86bf1e31)) (q (ReplayFast.packedGroup 3 0x1d404c806501b6002c025807100f604fc0498012800b009400380050e223714052800100be0084517800f0022223450082870012412c18290dd0c41004646c90e11691003e0008ae6801b017c23040078016009c0068011000a0004003803b0046017c029807501420e1c02685c3009e02e401480a6800f001402f800f000e01d41be801500d6013410780b9010e02a200ac00500be1ba406180c10151003e019809f0cca003a008c03b0002004400a80548023017c05180010022060c040400f8046017c20d807d010600f4007401789061764032401387c6027a005c00b001b0004025400b8002007c01f808b0016) (ReplayFast.packedGroup 2 0xec2448005000e00040018d0700a100060018001001a0c3c5864007804a008c000808f12d1001600180010046008400d4003800e001400480170086002c001808d0111002e00b80430116002c07080588013001c24180430095001e00285d90bc2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27847 : (runProg 6 (evenMask 217) (s27847,get4 s27847 0) p27847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h74 h76 h80 h84 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s27847 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4935,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1002 84),(R Z5491 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1925,(R Z6494 u28 28),Z1925,Z1925⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7639,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5209 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),Z5645,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2183 u110 110),(R Z6808 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3545⟩,⟨⟨(R u65 Z428 65),(R Z5315 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5741,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z6925,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4231⟩,⟨⟨(R u71 Z749 71),Z5398,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,Z5845,Z1758,Z1758⟩,⟨(R u126 Z2816 126),(R (R Z7153 u74 74) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4507⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4962 u91 91) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,Z5525,Z1046,Z1046⟩,⟨(R Z1975 u110 110),(R (R Z6562 u28 28) u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7737 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z296,Z5237,Z296,Z296⟩,⟨(R u84 Z1221 84),(R Z5668 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2280,Z6856,Z2280,Z2280⟩,Z3647⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5341,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z5766,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2592,(R Z6980 u116 116),Z2592,Z2592⟩,Z4286⟩,⟨⟨(R u1 Z817 1),(R Z5431 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,Z5982,Z1803,Z1803⟩,⟨(R Z2874 u117 117),(R Z7253 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4563⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5016,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5575,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2022 71),(R Z6710 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3372,(R (R Z7764 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z320 71),Z5258,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1279 121),(R Z5689 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,(R Z6879 u116 116),Z2336,Z2336⟩,Z3818⟩,⟨⟨Z629,(R Z5359 u117 117),Z629,Z629⟩,⟨(R u65 Z1698 65),(R (R (R Z5792 u43 43) u107 107) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,(R Z7041 u74 74),Z2656,Z2656⟩,(R (R Z4356 u91 91) u117 117)⟩,⟨⟨Z881,(R Z5452 u91 91),Z881,Z881⟩,⟨Z1828,(R Z6082 u104 104),Z1828,Z1828⟩,⟨(R u57 Z2939 57),(R Z7322 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4614 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5045,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5608 u43 43) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2102 57),(R (R Z6743 u74 74) u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3445,(R Z7823 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5283 u43 43) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1433,Z5711,Z1433,Z1433⟩,⟨Z2431,(R (R Z6899 u74 74) u116 116),Z2431,Z2431⟩,Z4112⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z5378 u117 117),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1738,(R (R Z5814 u43 43) u107 107),Z1738,Z1738⟩,⟨Z2677,(R (R Z7118 u28 28) u74 74),Z2677,Z2677⟩,Z4464⟩,⟨⟨(R u84 Z906 84),(R Z5470 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1866 u104 104),Z6358,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2963 121),(R Z7510 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4942,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1010 84),(R Z5496 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6510,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7648 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z267,(R (R (R Z5213 u43 43) u91 91) u107 107),Z267,Z267⟩,⟨Z1202,(R (R Z5654 u43 43) u107 107),Z1202,Z1202⟩,⟨Z2242,Z6818,Z2242,Z2242⟩,Z3550⟩,⟨⟨(R u12 Z443 12),(R Z5319 u91 91),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1556,Z5750,Z1556,Z1556⟩,⟨(R u121 Z2535 121),Z6953,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4246⟩,⟨⟨(R u80 Z794 80),Z5403,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1762,Z5854,Z1762,Z1762⟩,⟨Z2826,(R (R Z7163 u74 74) u104 104),Z2826,Z2826⟩,Z4530⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4991,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1072 u117 117),Z5530,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1984 7),Z6614,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3318,(R (R Z7746 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z304 7),Z5244,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1226 84),(R (R Z5673 u43 43) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6860,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3690⟩,⟨⟨(R u12 Z561 12),Z5345,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u80 Z1638 80),Z5772,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2610 u116 116),Z6988,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4298 u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z5436 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u107 107),Z6002,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2888,Z7266,Z2888,Z2888⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5021 u43 43) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1109,Z5584,Z1109,Z1109⟩,⟨Z2036,Z6720,Z2036,Z2036⟩,⟨Z3378,(R (R Z7789 u104 104) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5268 u43 43) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5694 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6887 u74 74),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3854⟩,⟨⟨Z641,(R (R Z5364 u43 43) u107 107),Z641,Z641⟩,⟨(R u65 Z1704 65),(R (R (R Z5798 u43 43) u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2660 u116 116),(R Z7049 u74 74),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4379⟩,⟨⟨(R Z887 u20 20),(R Z5457 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1832,(R Z6118 u74 74),Z1832,Z1832⟩,⟨(R u57 Z2946 57),Z7335,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4628⟩⟩,⟨⟨⟨(R u12 Z156 12),Z5054,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u7 Z1145 7),(R (R Z5617 u43 43) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z6755,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3489,(R Z7830 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z361 71),Z5290,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1447,(R (R Z5719 u43 43) u107 107),Z1447,Z1447⟩,⟨(R u127 Z2443 127),Z6905,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z4200⟩,⟨⟨(R u7 Z720 7),(R (R Z5383 u43 43) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,Z5821,Z1743,Z1743⟩,⟨(R Z2689 u20 20),(R (R Z7129 u28 28) u74 74),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R (R Z4478 u43 43) u107 107)⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5475 u43 43) u91 91) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,Z6386,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4949,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5503 u91 91) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1956,(R Z6526 u116 116),Z1956,Z1956⟩,⟨(R (R Z3123 u116 116) u128 128),Z7661,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z287,(R Z5217 u91 91),Z287,Z287⟩,⟨(R Z1208 u20 20),(R Z5659 u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2256,(R Z6837 u116 116),Z2256,Z2256⟩,Z3613⟩,⟨⟨(R u12 Z454 12),(R (R Z5323 u91 91) u117 117),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u127 Z1583 127),(R (R Z5756 u43 43) u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2548 121),Z6965,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4266⟩,⟨⟨(R u80 Z804 80),(R Z5408 u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1771,Z5860,Z1771,Z1771⟩,⟨(R Z2850 u63 63),(R Z7178 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨Z35,Z4996,Z35,Z35⟩,⟨Z1076,(R (R (R Z5555 u43 43) u107 107) u117 117),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z6646 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3323,(R (R Z7752 u28 28) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z5249 u43 43) u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1235,(R (R Z5677 u43 43) u107 107),Z1235,Z1235⟩,⟨(R Z2294 u76 76),Z6865,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3752⟩,⟨⟨Z609,Z5350,Z609,Z609⟩,⟨(R u1 Z1663 1),Z5777,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2618,(R Z7000 u28 28),Z2618,Z2618⟩,(R Z4316 u91 91)⟩,⟨⟨(R u65 Z851 65),(R Z5444 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1820,(R Z6022 u116 116),Z1820,Z1820⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7276 u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,(R (R Z4600 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5027 u43 43) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1123 u94 94),Z5590,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2047,(R Z6726 u104 104),Z2047,Z2047⟩,⟨Z3385,(R Z7803 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z329 71),Z5272,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1316,Z5699,Z1316,Z1316⟩,⟨Z2405,(R (R Z6891 u28 28) u74 74),Z2405,Z2405⟩,Z4060⟩,⟨⟨Z649,Z5368,Z649,Z649⟩,⟨Z1723,(R (R (R Z5803 u43 43) u107 107) u117 117),Z1723,Z1723⟩,⟨(R Z2664 u116 116),(R Z7083 u74 74),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4399⟩,⟨⟨(R u84 Z894 84),(R Z5461 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1836,(R Z6134 u74 74),Z1836,Z1836⟩,⟨(R u121 Z2951 121),(R Z7343 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4654⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5199 u43 43) u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1158 71),(R (R (R Z5621 u43 43) u107 107) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2140,Z6767,Z2140,Z2140⟩,Z3501⟩,⟨⟨(R u71 Z366 71),Z5296,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5726,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6911,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z4211⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5387 u43 43) u107 107),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1750,Z5826,Z1750,Z1750⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7133 u28 28) u74 74),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4487⟩,⟨⟨Z943,(R (R (R Z5479 u43 43) u91 91) u107 107),Z943,Z943⟩,⟨Z1899,(R Z6410 u28 28),Z1899,Z1899⟩,⟨(R u57 Z3022 57),(R Z7589 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4956 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,Z5521,Z1032,Z1032⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6542 u28 28),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u127 Z3255 127),(R (R Z7692 u28 28) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z291,Z5229,Z291,Z291⟩,⟨(R u84 Z1215 84),Z5664,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u12 Z2260 12),(R (R Z6846 u28 28) u116 116),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3641⟩,⟨⟨(R u12 Z499 12),Z5334,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u127 Z1595 127),Z5761,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6975,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4276⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z5413 u117 117),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R Z1791 u43 43),Z5954,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u127 Z2859 127),Z7227,(R u127 Z2859 127),(R u127 Z2859 127)⟩,Z4548⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5008 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,Z5566,Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z6674 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3352,(R (R Z7759 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z316 7),Z5253,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1253 57),(R Z5683 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6872 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3793⟩,⟨⟨Z621,Z5355,Z621,Z621⟩,⟨(R u65 Z1689 65),Z5786,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z7022 u104 104),Z2632,Z2632⟩,(R Z4328 u91 91)⟩,⟨⟨Z859,(R Z5448 u91 91),Z859,Z859⟩,⟨Z1824,Z6054,Z1824,Z1824⟩,⟨(R (R Z2926 u116 116) u128 128),Z7308,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R (R Z4608 u43 43) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5040,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u94 94),Z5595,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2056,(R Z6739 u74 74),Z2056,Z2056⟩,⟨Z3425,(R (R Z7810 u104 104) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5278 u43 43) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5705,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6895 u74 74),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,(R (R Z4088 u43 43) u107 107)⟩,⟨⟨Z657,Z5374,Z657,Z657⟩,⟨Z1730,(R (R Z5808 u43 43) u107 107),Z1730,Z1730⟩,⟨Z2669,(R (R Z7097 u28 28) u74 74),Z2669,Z2669⟩,Z4416⟩,⟨⟨(R u84 Z902 84),(R Z5466 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1848,(R (R Z6162 u74 74) u116 116),Z1848,Z1848⟩,⟨(R u121 Z2956 121),(R (R Z7390 u104 104) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4665⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5203,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5639 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6777 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3517⟩,⟨⟨(R u1 Z392 1),Z5301,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1487,Z5736,Z1487,Z1487⟩,⟨(R u80 Z2487 80),Z6920,(R u80 Z2487 80),(R u80 Z2487 80)⟩,(R (R Z4220 u43 43) u107 107)⟩,⟨⟨(R u71 Z742 71),Z5392,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1754,Z5835,Z1754,Z1754⟩,⟨(R u126 Z2809 126),(R Z7146 u74 74),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4492⟩,⟨⟨(R u84 Z997 84),(R Z5485 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1921 u117 117),Z6446,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7593 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,Z4927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4937 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1004 84),(R Z5492 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1928,Z6498,Z1928,Z1928⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7641 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5210 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5648 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6811,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3546⟩,⟨⟨(R u65 Z430 65),(R Z5316 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5744,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2516 57),Z6926,(R u57 Z2516 57),(R u57 Z2516 57)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u71 Z751 71),(R Z5399 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1759,(R Z5848 u117 117),Z1759,Z1759⟩,⟨(R u126 Z2818 126),(R (R Z7156 u74 74) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4508⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4963 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1054,Z5526,Z1054,Z1054⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6566 u28 28),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7738 u28 28),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z297,(R (R Z5238 u43 43) u107 107),Z297,Z297⟩,⟨Z1223,Z5669,Z1223,Z1223⟩,⟨Z2282,Z6857,Z2282,Z2282⟩,Z3649⟩,⟨⟨(R u12 Z548 12),Z5342,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z5769,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨Z2605,Z6981,Z2605,Z2605⟩,Z4288⟩,⟨⟨(R u1 Z823 1),(R Z5432 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),Z5986,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2878,(R Z7254 u28 28),Z2878,Z2878⟩,Z4567⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5017 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,Z5578,Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R Z6713 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3373,(R Z7765 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5259 u43 43) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),Z5690,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2339,(R Z6881 u116 116),Z2339,Z2339⟩,Z3823⟩,⟨⟨Z631,Z5360,Z631,Z631⟩,⟨(R u65 Z1700 65),(R (R Z5794 u43 43) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,(R (R Z7043 u28 28) u74 74),Z2657,Z2657⟩,(R Z4359 u91 91)⟩,⟨⟨Z882,(R Z5454 u91 91),Z882,Z882⟩,⟨Z1829,(R Z6094 u116 116),Z1829,Z1829⟩,⟨(R u57 Z2940 57),Z7332,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4615 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5047 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),Z5610,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),(R Z6744 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3446,(R Z7824 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z340 7),Z5287,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1435 84),Z5714,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u127 Z2435 127),(R Z6900 u74 74),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z4116⟩,⟨⟨Z705,Z5379,Z705,Z705⟩,⟨Z1739,Z5817,Z1739,Z1739⟩,⟨Z2678,(R Z7119 u74 74),Z2678,Z2678⟩,Z4470⟩,⟨⟨Z907,(R Z5471 u91 91),Z907,Z907⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6362 u28 28),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7518,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4946,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1013 84),(R Z5497 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6514 u104 104),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7650 u28 28) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z268,(R Z5214 u91 91),Z268,Z268⟩,⟨(R Z1203 u20 20),Z5655,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2253,Z6823,Z2253,Z2253⟩,Z3551⟩,⟨⟨Z450,(R Z5320 u91 91),Z450,Z450⟩,⟨Z1559,(R (R Z5753 u43 43) u107 107),Z1559,Z1559⟩,⟨(R u121 Z2541 121),Z6955,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4248⟩,⟨⟨(R u80 Z798 80),(R Z5404 u117 117),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1763,Z5855,Z1763,Z1763⟩,⟨Z2828,(R (R (R Z7165 u74 74) u104 104) u116 116),Z2828,Z2828⟩,Z4531⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4992,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1073 u117 117),Z5540,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1986 7),(R Z6622 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3319,(R Z7748 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z306 7),Z5245,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1227 84),(R (R Z5674 u43 43) u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6861 u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3691⟩,⟨⟨(R (R (R (R u12 Z569 12) u16 16) u28 28) u140 140),Z5346,(R (R (R (R u12 Z569 12) u16 16) u28 28) u140 140),(R (R (R (R u12 Z569 12) u16 16) u28 28) u140 140)⟩,⟨(R u80 Z1640 80),Z5774,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2611,(R Z6990 u116 116),Z2611,Z2611⟩,(R Z4300 u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z5437 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u107 107),Z6006,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2897,(R Z7267 u104 104),Z2897,Z2897⟩,(R (R Z4592 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5023 u43 43) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1112,Z5587,Z1112,Z1112⟩,⟨Z2041,Z6723,Z2041,Z2041⟩,⟨Z3380,(R Z7798 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z326 71),Z5269,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5695,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6888 u74 74),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3866⟩,⟨⟨Z644,Z5365,Z644,Z644⟩,⟨Z1706,(R (R Z5799 u43 43) u107 107),Z1706,Z1706⟩,⟨(R Z2661 u116 116),(R Z7054 u74 74),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4380⟩,⟨⟨(R Z888 u20 20),(R Z5458 u91 91),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1833,(R Z6122 u74 74),Z1833,Z1833⟩,⟨(R u57 Z2947 57),Z7336,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4644⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5196,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1146 7),(R (R Z5618 u43 43) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z6757,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3491,(R (R Z7835 u104 104) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5292,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1461,(R (R Z5720 u43 43) u107 107),Z1461,Z1461⟩,⟨(R Z2449 u107 107),Z6906,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z4205⟩,⟨⟨(R u7 Z722 7),(R (R Z5384 u43 43) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,Z5823,Z1744,Z1744⟩,⟨(R Z2691 u20 20),(R (R Z7130 u28 28) u74 74),(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R (R Z4480 u43 43) u107 107)⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5476 u43 43) u91 91) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1879,(R Z6394 u116 116),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7572,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4711 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4950,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5504 u91 91) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1957,Z6530,Z1957,Z1957⟩,⟨(R u126 Z3204 126),(R Z7665 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z288,(R (R Z5218 u91 91) u117 117),Z288,Z288⟩,⟨(R u84 Z1209 84),Z5660,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u12 Z2257 12),(R Z6841 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3632⟩,⟨⟨(R u12 Z456 12),(R Z5324 u91 91),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u127 Z1588 127),(R (R (R Z5757 u43 43) u107 107) u117 117),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2556 u117 117),Z6971,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4268⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z5409,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R Z1787 u43 43),(R Z5864 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u127 Z2856 127),Z7203,(R u127 Z2856 127),(R u127 Z2856 127)⟩,Z4543⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5000,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R (R Z5556 u43 43) u107 107),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z6650,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3326,(R Z7753 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z312 7),Z5250,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u57 Z1239 57),(R (R Z5678 u43 43) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,Z6866,Z2295,Z2295⟩,Z3754⟩,⟨⟨Z615,Z5352,Z615,Z615⟩,⟨(R u1 Z1666 1),(R Z5779 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z7003,Z2619,Z2619⟩,(R Z4321 u91 91)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5445 u43 43) u91 91) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1821,Z6026,Z1821,Z1821⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7278 u104 104),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,(R (R Z4602 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z5032 u117 117),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1124 u94 94),Z5591,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2052,(R Z6729 u116 116),Z2052,Z2052⟩,⟨Z3386,(R Z7806 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z330 71),(R Z5273 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1336 u94 94),Z5700,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2423 u43 43),(R Z6892 u74 74),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z4076⟩,⟨⟨Z650,(R Z5369 u117 117),Z650,Z650⟩,⟨Z1724,(R (R Z5804 u43 43) u107 107),Z1724,Z1724⟩,⟨Z2665,(R Z7084 u74 74),Z2665,Z2665⟩,Z4400⟩,⟨⟨Z895,(R Z5462 u91 91),Z895,Z895⟩,⟨Z1837,(R Z6138 u74 74),Z1837,Z1837⟩,⟨(R u121 Z2952 121),(R (R Z7360 u28 28) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4658 u117 117)⟩⟩,⟨⟨⟨Z194,Z5200,Z194,Z194⟩,⟨(R u71 Z1161 71),(R (R Z5622 u43 43) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2145,Z6771,Z2145,Z2145⟩,Z3503⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5298,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5727,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R Z6912 u104 104),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,Z4215⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5388 u43 43) u107 107),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1751,(R Z5828 u117 117),Z1751,Z1751⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7134 u28 28) u74 74),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4489⟩,⟨⟨(R u84 Z947 84),(R Z5481 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1902,Z6414,Z1902,Z1902⟩,⟨(R u57 Z3033 57),(R Z7590 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4957 u43 43) u91 91) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1038,Z5522,Z1038,Z1038⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6546 u28 28),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u127 Z3256 127),(R (R Z7695 u28 28) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z293,Z5233,Z293,Z293⟩,⟨Z1217,Z5665,Z1217,Z1217⟩,⟨(R u12 Z2261 12),Z6849,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3642⟩,⟨⟨(R Z519 u43 43),(R Z5336 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1600 u91 91),Z5762,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6976,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R (R Z4278 u43 43) u107 107)⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z5415,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1792,(R Z5958 u74 74),Z1792,Z1792⟩,⟨(R u127 Z2860 127),Z7232,(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R (R Z4554 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5010,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5567,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2018 71),(R (R Z6682 u104 104) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3353,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z317 7),(R Z5254 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1268 121),Z5684,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6874 u104 104),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3795⟩,⟨⟨Z625,Z5356,Z625,Z625⟩,⟨(R u65 Z1692 65),(R (R Z5789 u43 43) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,(R Z7025 u116 116),Z2651,Z2651⟩,(R Z4330 u91 91)⟩,⟨⟨Z864,(R Z5449 u91 91),Z864,Z864⟩,⟨Z1825,Z6058,Z1825,Z1825⟩,⟨(R (R Z2928 u104 104) u128 128),Z7309,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R Z4610 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5042,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,Z5596,Z1129,Z1129⟩,⟨Z2083,(R Z6740 u74 74),Z2083,Z2083⟩,⟨Z3427,(R Z7813 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z334,(R (R Z5280 u43 43) u107 107),Z334,Z334⟩,⟨Z1353,(R (R Z5708 u43 43) u107 107),Z1353,Z1353⟩,⟨(R (R Z2427 u43 43) u63 63),(R (R Z6896 u74 74) u104 104),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z4092⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5375,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1734,(R (R Z5809 u43 43) u107 107),Z1734,Z1734⟩,⟨Z2671,(R Z7107 u74 74),Z2671,Z2671⟩,Z4427⟩,⟨⟨(R u84 Z903 84),(R Z5467 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1853,(R Z6166 u74 74),Z1853,Z1853⟩,⟨(R u121 Z2957 121),(R Z7491 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5204 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),Z5640,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6794,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3519⟩,⟨⟨(R u1 Z398 1),Z5305,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1490,Z5738,Z1490,Z1490⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6921,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z4223⟩,⟨⟨(R u71 Z745 71),(R Z5393 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,(R Z5839 u117 117),Z1755,Z1755⟩,⟨(R u126 Z2812 126),(R (R Z7147 u74 74) u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4496⟩,⟨⟨(R u84 Z998 84),(R Z5488 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1922 u117 117),Z6450,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3071,(R Z7594 u28 28),Z3071,Z3071⟩,Z4931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4940,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1007 84),(R Z5494 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1931,Z6502,Z1931,Z1931⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7646 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z247,(R Z5211 u91 91),Z247,Z247⟩,⟨Z1182,Z5650,Z1182,Z1182⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6813 u104 104),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3547⟩,⟨⟨(R u65 Z431 65),(R Z5317 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,Z5745,Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6931,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u80 Z787 80),Z5400,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1760,Z5850,Z1760,Z1760⟩,⟨(R Z2821 u117 117),(R (R Z7158 u74 74) u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4514⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4977,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1060,(R Z5528 u117 117),Z1060,Z1060⟩,⟨Z1977,Z6602,Z1977,Z1977⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7739 u28 28) u116 116),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z298,Z5239,Z298,Z298⟩,⟨Z1224,Z5670,Z1224,Z1224⟩,⟨Z2285,(R Z6858 u104 104),Z2285,Z2285⟩,Z3651⟩,⟨⟨(R u12 Z550 12),(R (R Z5343 u43 43) u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5770 u117 117),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2607 u116 116),(R Z6982 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4292⟩,⟨⟨(R Z833 u145 145),(R Z5433 u91 91),(R Z833 u145 145),(R Z833 u145 145)⟩,⟨Z1814,(R Z5990 u28 28),Z1814,Z1814⟩,⟨Z2884,(R (R Z7255 u28 28) u116 116),Z2884,Z2884⟩,(R Z4574 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5018,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,Z5579,Z1105,Z1105⟩,⟨(R Z2024 u104 104),Z6717,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3375,(R (R Z7768 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z322 71),(R Z5264 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1282 u91 91),Z5691,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6884 u74 74),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3824⟩,⟨⟨Z632,Z5361,Z632,Z632⟩,⟨(R u65 Z1701 65),(R (R Z5796 u43 43) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,(R Z7044 u74 74),Z2658,Z2658⟩,(R Z4360 u91 91)⟩,⟨⟨Z883,(R (R (R Z5455 u43 43) u91 91) u107 107),Z883,Z883⟩,⟨Z1830,(R Z6102 u74 74),Z1830,Z1830⟩,⟨(R u57 Z2941 57),(R Z7333 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4616 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5049,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),Z5611,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R (R Z6746 u74 74) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3447,(R (R Z7825 u104 104) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z341 7),(R Z5288 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1438 84),Z5715,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u127 Z2437 127),Z6901,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z4190⟩,⟨⟨(R u7 Z716 7),Z5380,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1740,Z5818,Z1740,Z1740⟩,⟨Z2680,(R Z7124 u74 74),Z2680,Z2680⟩,Z4474⟩,⟨⟨Z910,(R (R (R Z5473 u43 43) u91 91) u107 107),Z910,Z910⟩,⟨(R (R Z1869 u104 104) u116 116),Z6374,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7520 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4947,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5499 u91 91) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6518,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R Z3120 u128 128),(R Z7651 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z269,(R Z5215 u91 91),Z269,Z269⟩,⟨(R Z1205 u20 20),Z5656,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2254,(R Z6827 u116 116),Z2254,Z2254⟩,Z3609⟩,⟨⟨(R u12 Z452 12),(R Z5321 u91 91),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1577 u63 63),(R (R Z5754 u43 43) u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2542 121),(R Z6957 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4256 u91 91)⟩,⟨⟨(R u80 Z799 80),Z5405,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1764,(R Z5857 u117 117),Z1764,Z1764⟩,⟨Z2848,(R (R Z7168 u74 74) u116 116),Z2848,Z2848⟩,Z4532⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4993 u43 43) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1074 u117 117),Z5549,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1987 7),(R Z6634 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3321,(R (R Z7749 u28 28) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z308 7),Z5247,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1228,(R (R Z5675 u43 43) u107 107),Z1228,Z1228⟩,⟨(R (R Z2292 u76 76) u107 107),Z6863,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3696⟩,⟨⟨(R (R (R (R u12 Z572 12) u16 16) u28 28) u140 140),Z5347,(R (R (R (R u12 Z572 12) u16 16) u28 28) u140 140),(R (R (R (R u12 Z572 12) u16 16) u28 28) u140 140)⟩,⟨(R u80 Z1649 80),(R Z5775 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2612 u116 116),(R (R Z6996 u28 28) u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4304⟩,⟨⟨(R u65 Z847 65),(R Z5440 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,(R Z6010 u104 104),Z1818,Z1818⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7268,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,(R (R Z4594 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5025 u43 43) u107 107) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1118,Z5588,Z1118,Z1118⟩,⟨Z2042,Z6724,Z2042,Z2042⟩,⟨Z3382,Z7799,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z327 71),Z5270,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5696,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2401,(R Z6889 u74 74),Z2401,Z2401⟩,Z3868⟩,⟨⟨Z646,Z5366,Z646,Z646⟩,⟨Z1712,(R (R Z5800 u43 43) u107 107),Z1712,Z1712⟩,⟨(R Z2662 u116 116),(R Z7057 u74 74),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4388 u43 43) u107 107)⟩,⟨⟨(R u84 Z891 84),(R Z5459 u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1834,(R Z6126 u74 74),Z1834,Z1834⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7337,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4651⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5197,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1148 7),(R (R Z5619 u43 43) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2131 u107 107),(R Z6759 u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3498,(R (R Z7844 u104 104) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z363 71),Z5293,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1464,(R (R Z5723 u43 43) u107 107),Z1464,Z1464⟩,⟨Z2454,(R Z6907 u28 28),Z2454,Z2454⟩,Z4206⟩,⟨⟨(R u7 Z723 7),(R (R Z5385 u43 43) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,(R Z5824 u117 117),Z1746,Z1746⟩,⟨(R Z2692 u20 20),(R (R Z7131 u28 28) u74 74),(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z4484⟩,⟨⟨(R Z941 u20 20),(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1885,Z6398,Z1885,Z1885⟩,⟨Z3018,(R Z7578 u28 28),Z3018,Z3018⟩,(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4954 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5506 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1960,(R Z6534 u28 28),Z1960,Z1960⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z7673 u104 104),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z289,(R Z5220 u91 91),Z289,Z289⟩,⟨Z1212,Z5661,Z1212,Z1212⟩,⟨(R u12 Z2258 12),(R (R Z6843 u28 28) u104 104),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3633⟩,⟨⟨Z459,(R Z5325 u91 91),Z459,Z459⟩,⟨(R u127 Z1589 127),(R (R Z5758 u43 43) u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2560,(R Z6972 u28 28),Z2560,Z2560⟩,Z4272⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z5410,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1788,Z5866,Z1788,Z1788⟩,⟨Z2857,Z7204,Z2857,Z2857⟩,Z4544⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5002,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R (R Z5557 u43 43) u107 107),Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z6654 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3327,(R Z7755 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z314 7),Z5251,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1242 57),Z5680,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,(R Z6867 u116 116),Z2310,Z2310⟩,Z3756⟩,⟨⟨Z618,Z5353,Z618,Z618⟩,⟨(R u1 Z1672 1),Z5781,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,Z7010,Z2620,Z2620⟩,(R Z4322 u91 91)⟩,⟨⟨(R u65 Z854 65),(R Z5446 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,(R Z6030 u74 74),Z1822,Z1822⟩,⟨Z2908,(R (R Z7285 u104 104) u116 116),Z2908,Z2908⟩,(R (R Z4603 u43 43) u107 107)⟩⟩,⟨⟨⟨Z88,Z5034,Z88,Z88⟩,⟨(R Z1126 u94 94),Z5592,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2053,(R Z6731 u74 74),Z2053,Z2053⟩,⟨Z3388,(R Z7808 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z331 71),Z5275,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5702 u117 117),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R (R Z2424 u43 43) u63 63),(R Z6893 u74 74),(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,Z4080⟩,⟨⟨Z651,Z5371,Z651,Z651⟩,⟨Z1726,(R (R Z5805 u43 43) u107 107),Z1726,Z1726⟩,⟨Z2667,(R (R Z7085 u28 28) u74 74),Z2667,Z2667⟩,(R Z4408 u117 117)⟩,⟨⟨Z899,(R (R (R Z5464 u43 43) u91 91) u107 107),Z899,Z899⟩,⟨Z1838,(R Z6142 u74 74),Z1838,Z1838⟩,⟨(R u121 Z2953 121),(R Z7372 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4662⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5201,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5623 u43 43) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z6772,Z2151,Z2151⟩,Z3505⟩,⟨⟨Z387,(R Z5299 u117 117),Z387,Z387⟩,⟨Z1484,Z5730,Z1484,Z1484⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z6918,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,(R (R Z4218 u43 43) u107 107)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5390,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1752,Z5830,Z1752,Z1752⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z7135 u28 28) u74 74) u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4490⟩,⟨⟨(R u84 Z950 84),(R Z5483 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1908,Z6422,Z1908,Z1908⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7591 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R Z4922 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4960 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1041,(R (R Z5523 u43 43) u107 107),Z1041,Z1041⟩,⟨(R Z1973 u104 104),(R (R Z6550 u28 28) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z3257 127),(R Z7696 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z294,Z5235,Z294,Z294⟩,⟨(R u84 Z1219 84),Z5666,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u12 Z2262 12),(R Z6851 u104 104),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3644⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5338,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1606,(R Z5764 u117 117),Z1606,Z1606⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6977 u104 104),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4279 u43 43) u107 107)⟩,⟨⟨Z811,(R Z5419 u91 91),Z811,Z811⟩,⟨Z1794,Z5974,Z1794,Z1794⟩,⟨(R u127 Z2868 127),(R Z7248 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R (R Z4556 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5012 u43 43) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5572,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2019 71),(R Z6686 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3357,(R (R Z7762 u28 28) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z318 71),Z5255,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1270 121),Z5685,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6875 u104 104),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3799⟩,⟨⟨Z626,Z5357,Z626,Z626⟩,⟨(R u65 Z1694 65),(R (R Z5790 u43 43) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,Z7026,Z2652,Z2652⟩,(R (R (R Z4334 u43 43) u91 91) u107 107)⟩,⟨⟨Z869,(R (R Z5450 u91 91) u117 117),Z869,Z869⟩,⟨Z1826,Z6070,Z1826,Z1826⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7310 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R Z4611 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5043 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5599 u43 43) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R Z6741 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3428,(R Z7815 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5281 u43 43) u107 107) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,Z5709,Z1358,Z1358⟩,⟨Z2429,(R Z6897 u74 74),Z2429,Z2429⟩,Z4100⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z5376,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1735,(R (R (R Z5811 u43 43) u107 107) u117 117),Z1735,Z1735⟩,⟨Z2672,(R (R Z7108 u28 28) u74 74),Z2672,Z2672⟩,Z4447⟩,⟨⟨(R u84 Z904 84),(R Z5468 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1859,Z6190,Z1859,Z1859⟩,⟨(R u121 Z2961 121),Z7506,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4667⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5205,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),Z5641,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6795,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3521⟩,⟨⟨(R u65 Z424 65),(R Z5308 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5739 u117 117),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2507,(R Z6922 u28 28),Z2507,Z2507⟩,Z4224⟩,⟨⟨(R u71 Z746 71),Z5394,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,Z5841,Z1756,Z1756⟩,⟨(R u126 Z2813 126),(R Z7148 u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4505⟩,⟨⟨(R u84 Z999 84),(R Z5489 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1923 u117 117),(R Z6474 u104 104),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3079,(R (R Z7595 u28 28) u116 116),Z3079,Z3079⟩,Z4932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4941,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1008 84),(R (R Z5495 u91 91) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1937,Z6506,Z1937,Z1937⟩,⟨Z3107,(R (R Z7647 u28 28) u104 104),Z3107,Z3107⟩⟩,⟨⟨Z265,(R Z5212 u91 91),Z265,Z265⟩,⟨Z1197,Z5653,Z1197,Z1197⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6816 u116 116),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3548⟩,⟨⟨(R Z436 u74 74),(R (R (R Z5318 u43 43) u91 91) u107 107),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1554,(R Z5748 u117 117),Z1554,Z1554⟩,⟨(R u57 Z2524 57),Z6947,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4243⟩,⟨⟨(R u80 Z788 80),Z5401,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1761,(R Z5853 u117 117),Z1761,Z1761⟩,⟨Z2825,(R (R Z7161 u74 74) u116 116),Z2825,Z2825⟩,(R (R Z4518 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4989,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,Z5529,Z1070,Z1070⟩,⟨(R u7 Z1981 7),(R Z6610 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3317,(R Z7742 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z302 7),Z5241,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1225 84),(R (R Z5672 u43 43) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2289 u107 107),Z6859,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3689⟩,⟨⟨(R u12 Z555 12),Z5344,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1637,Z5771,Z1637,Z1637⟩,⟨(R Z2608 u116 116),Z6986,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4296⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5434 u43 43) u91 91) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u107 107),Z5998,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2885,Z7261,Z2885,Z2885⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5019,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,(R Z5582 u117 117),Z1108,Z1108⟩,⟨Z2035,Z6719,Z2035,Z2035⟩,⟨Z3376,(R Z7771 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z324 71),Z5266,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1288,Z5693,Z1288,Z1288⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6885 u74 74),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3825⟩,⟨⟨Z635,Z5363,Z635,Z635⟩,⟨(R u65 Z1703 65),(R (R Z5797 u43 43) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,(R (R Z7048 u74 74) u104 104),Z2659,Z2659⟩,Z4376⟩,⟨⟨(R Z885 u20 20),(R Z5456 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1831,(R Z6114 u74 74),Z1831,Z1831⟩,⟨(R u57 Z2945 57),Z7334,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4627⟩⟩,⟨⟨⟨Z141,(R Z5052 u117 117),Z141,Z141⟩,⟨(R u7 Z1143 7),Z5615,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),(R Z6754 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3488,(R Z7828 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z344 7),Z5289,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z5718 u43 43) u107 107),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u127 Z2441 127),Z6903,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z4192⟩,⟨⟨(R u7 Z719 7),(R (R Z5382 u43 43) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1741,(R Z5819 u117 117),Z1741,Z1741⟩,⟨Z2683,(R (R Z7128 u28 28) u74 74),Z2683,Z2683⟩,Z4476⟩,⟨⟨Z915,(R (R (R Z5474 u43 43) u91 91) u107 107),Z915,Z915⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6382 u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7552 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4948 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5501 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6522,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R Z3121 u116 116),Z7654,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z270,(R Z5216 u91 91),Z270,Z270⟩,⟨(R Z1207 u20 20),Z5658,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u12 Z2255 12),Z6832,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3610⟩,⟨⟨(R u12 Z453 12),(R Z5322 u91 91),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1579 u63 63),(R (R Z5755 u43 43) u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2547 121),(R Z6961 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4264⟩,⟨⟨(R u80 Z800 80),Z5406,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1765,(R Z5858 u117 117),Z1765,Z1765⟩,⟨(R Z2849 u63 63),Z7176,(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4995,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1075 u117 117),(R (R Z5552 u43 43) u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1990 7),Z6638,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3322,(R Z7750 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z309 7),Z5248,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1232,(R (R (R Z5676 u43 43) u107 107) u117 117),Z1232,Z1232⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6864 u104 104),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3750⟩,⟨⟨Z599,(R Z5348 u117 117),Z599,Z599⟩,⟨(R (R Z1654 u94 94) u128 128),Z5776,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2613,(R (R Z6999 u28 28) u116 116),Z2613,Z2613⟩,Z4308⟩,⟨⟨(R u65 Z849 65),(R Z5443 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,Z6014,Z1819,Z1819⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7273 u104 104),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R (R Z4598 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5026 u43 43) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1121,(R (R Z5589 u43 43) u107 107),Z1121,Z1121⟩,⟨Z2044,Z6725,Z2044,Z2044⟩,⟨Z3384,(R Z7801 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z328 71),Z5271,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5698 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2403,(R Z6890 u74 74),Z2403,Z2403⟩,(R (R Z3939 u43 43) u107 107)⟩,⟨⟨Z647,Z5367,Z647,Z647⟩,⟨Z1717,(R (R Z5802 u43 43) u107 107),Z1717,Z1717⟩,⟨(R Z2663 u116 116),(R (R Z7058 u28 28) u74 74),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4392⟩,⟨⟨(R u84 Z892 84),(R (R Z5460 u91 91) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1835,(R (R Z6130 u28 28) u74 74),Z1835,Z1835⟩,⟨(R u121 Z2949 121),(R Z7338 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4652⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5198,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1149 7),(R (R Z5620 u43 43) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R Z6762 u116 116),Z2136,Z2136⟩,⟨Z3500,(R (R Z7846 u104 104) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5294 u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5725,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2459,Z6909,Z2459,Z2459⟩,Z4207⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5386 u43 43) u107 107) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1749,Z5825,Z1749,Z1749⟩,⟨Z2735,(R (R (R Z7132 u28 28) u74 74) u104 104),Z2735,Z2735⟩,Z4485⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5478 u43 43) u91 91) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1888,Z6406,Z1888,Z1888⟩,⟨(R u57 Z3020 57),(R Z7588 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4955 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z5509,Z1023,Z1023⟩,⟨Z1969,(R Z6538 u28 28),Z1969,Z1969⟩,⟨(R u127 Z3254 127),(R Z7676 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z290,Z5223,Z290,Z290⟩,⟨(R u84 Z1213 84),(R (R Z5663 u43 43) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2259,(R Z6844 u28 28),Z2259,Z2259⟩,Z3635⟩,⟨⟨Z460,Z5328,Z460,Z460⟩,⟨(R u127 Z1594 127),(R (R Z5759 u43 43) u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2576,Z6974,Z2576,Z2576⟩,Z4274⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5412 u117 117),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R Z1790 u43 43),(R Z5869 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2858,(R Z7217 u28 28),Z2858,Z2858⟩,Z4546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5007,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R Z5562 u117 117),Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R Z6666 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3351,(R Z7758 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z315 7),Z5252,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),Z5681,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6869 u104 104),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3757⟩,⟨⟨Z620,(R (R Z5354 u43 43) u107 107),Z620,Z620⟩,⟨(R u1 Z1674 1),(R Z5784 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2623,Z7016,Z2623,Z2623⟩,(R Z4323 u91 91)⟩,⟨⟨(R u65 Z856 65),(R Z5447 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,Z6046,Z1823,Z1823⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7288 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R (R (R Z4607 u43 43) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5036,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5594 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2055,(R (R Z6738 u28 28) u74 74),Z2055,Z2055⟩,⟨Z3390,(R Z7809 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5277 u43 43) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5703 u117 117),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R Z2425 u63 63),(R Z6894 u74 74),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z4084⟩,⟨⟨Z652,(R (R Z5373 u43 43) u107 107),Z652,Z652⟩,⟨Z1729,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1729,Z1729⟩,⟨Z2668,(R Z7095 u74 74),Z2668,Z2668⟩,Z4412⟩,⟨⟨(R u84 Z901 84),(R Z5465 u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1846,(R (R Z6150 u74 74) u104 104),Z1846,Z1846⟩,⟨(R u121 Z2955 121),(R Z7375 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4664⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5202,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),Z5636,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6774 u104 104),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3506⟩,⟨⟨(R u1 Z389 1),Z5300,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1485,Z5733,Z1485,Z1485⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z6919,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,(R (R Z4219 u43 43) u107 107)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5391,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1753,(R Z5833 u117 117),Z1753,Z1753⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7141 u74 74),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4491⟩,⟨⟨(R Z969 u91 91),(R (R Z5484 u91 91) u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1920 u117 117),(R Z6442 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3046 121),(R (R Z7592 u28 28) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4961 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,Z5524,Z1044,Z1044⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6554 u28 28),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7734 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z295,Z5236,Z295,Z295⟩,⟨(R u84 Z1220 84),Z5667,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2279,Z6852,Z2279,Z2279⟩,Z3645⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5340,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5765,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6978,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4284⟩,⟨⟨(R u1 Z814 1),(R Z5429 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,Z5978,Z1797,Z1797⟩,⟨(R u127 Z2869 127),(R (R Z7252 u28 28) u104 104),(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z4561⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5015,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5574,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2021 71),(R Z6694 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3359,(R Z7763 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z319 71),Z5256,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1271 121),Z5687,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2334,(R (R Z6876 u104 104) u116 116),Z2334,Z2334⟩,Z3800⟩,⟨⟨Z628,Z5358,Z628,Z628⟩,⟨(R u65 Z1695 65),(R (R Z5791 u43 43) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,(R Z7037 u74 74),Z2655,Z2655⟩,(R (R (R Z4336 u43 43) u91 91) u107 107)⟩,⟨⟨Z873,(R Z5451 u91 91),Z873,Z873⟩,⟨Z1827,Z6074,Z1827,Z1827⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7320,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R (R Z4612 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5044,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),Z5606,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2100 57),(R Z6742 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3443,(R Z7817 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5282 u43 43) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1431 84),Z5710,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u127 Z2430 127),(R Z6898 u74 74),(R u127 Z2430 127),(R u127 Z2430 127)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u80 Z680 80),Z5377,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1736,(R (R (R Z5812 u43 43) u107 107) u117 117),Z1736,Z1736⟩,⟨Z2674,(R Z7109 u74 74),Z2674,Z2674⟩,Z4462⟩,⟨⟨(R u84 Z905 84),(R (R Z5469 u91 91) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6354,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2962 121),Z7508,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4668⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5206,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5643 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,(R Z6804 u116 116),Z2164,Z2164⟩,Z3524⟩,⟨⟨(R u65 Z427 65),Z5310,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5740,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z6923,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4227⟩,⟨⟨(R u71 Z748 71),Z5395,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,(R Z5843 u117 117),Z1757,Z1757⟩,⟨(R u126 Z2815 126),(R (R Z7150 u74 74) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4506⟩,⟨⟨(R u84 Z1001 84),(R (R Z5490 u91 91) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1924,(R Z6486 u116 116),Z1924,Z1924⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7596 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,(R Z4933 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27847 ok27847)
