import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s38141 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98963160465419) (lf 1071953475719790618) (lf 155653)) (node (lf 11611185315) (lf 8412697168098940895260) (lf 11611185315) (lf 11611185315)) (node (lf 125907571875973) (lf 9150611993433217990732) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196226605860044872) (lf 138000118644778) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 352267) (lf 1117004867103031372) (lf 7453277332776530870314) (lf 352267)) (node (lf 26941055082509) (lf 9150620983040286703660) (lf 26941055082509) (lf 26941055082509)) (node (lf 927853687049044106) (lf 9150621008329054142554) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 1130525566756962392) (lf 1859763) (lf 1859763))) (node (node (lf 5570256915) (lf 1117024657037197323) (lf 8191327250706466537534) (lf 5570256915)) (node (lf 3557187619) (lf 900822185827434554) (lf 3557187619) (lf 3557187619)) (node (lf 52232641470487) (lf 16442818572) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195157) (lf 8191264170624869285896) (lf 3195157) (lf 3195157))) (node (node (lf 10738704532) (lf 131948912230424) (lf 10738704532) (lf 10738704532)) (node (lf 1564735) (lf 1080969471202246720) (lf 1564735) (lf 1564735)) (node (lf 122610177917086) (lf 138003608223770) (lf 122610177917086) (lf 122610177917086)) (node (lf 109960491499544) (lf 7453205263087864905748) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 1204363) (lf 1035930178205564986) (lf 891813892027105312) (lf 1204363)) (node (lf 8412526040113556504708) (lf 7527082324569524437036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 8855419056655101018196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 2007224) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 125353654517846) (lf 909820590197129258) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 8486403092794760036404) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062962225558880396) (lf 1117018059967381604) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023655) (lf 7969660047360073564168) (lf 2023655) (lf 2023655))) (node (node (lf 117110136283283) (lf 1116987273641295896) (lf 118760812511306) (lf 117110136283283)) (node (lf 29140413874196) (lf 1008908577555529786) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526426882073) (lf 134702523645972) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178789) (lf 7453160222693544607756) (lf 3178789) (lf 3178789))) (node (node (lf 12819095703) (lf 126450951569432) (lf 12819095703) (lf 12819095703)) (node (lf 4362584096) (lf 1008916274136924232) (lf 4362584096) (lf 4362584096)) (node (lf 15504023779) (lf 1130525562998865952) (lf 15504023779) (lf 15504023779)) (node (lf 131950724382744) (lf 909828289731313684) (lf 131950724382744) (lf 131950724382744)))) (node (node (node (lf 4630814725) (lf 1080969473014235200) (lf 8781415881189735350308) (lf 4630814725)) (node (lf 11879637129) (lf 9150485875051465343020) (lf 11879637129) (lf 11879637129)) (node (lf 57730333745223) (lf 9150666041026793046100) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407076245678) (lf 1103490773510832196) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302673) (lf 1117012562409111563) (lf 1071953475720249392) (lf 1302673)) (node (lf 11745452199) (lf 8855392017465150701620) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1130496974085505032) (lf 1728595) (lf 1728595)) (node (lf 7986864223) (lf 8191075019440519381000) (lf 7986864223) (lf 7986864223))) (node (node (lf 18143619768341) (lf 1080966172666970136) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819161239) (lf 9150620990736868098106) (lf 12819161239) (lf 12819161239)) (node (lf 136354476007636) (lf 1130534358286712852) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277107) (lf 828755799320117260) (lf 3277107) (lf 3277107))) (node (node (lf 106113677910173) (lf 7822230220953321111580) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033746499) (lf 8855464086054305038408) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260004) (lf 16845668388) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1080949681804935196) (lf 7453205264187376533526) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 1122439) (lf 109960223342664) (lf 8781415882289246978086) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 981879282807259180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 118760746303624) (lf 126450951569494) (lf 118760746303624) (lf 118760746303624)) (node (lf 811059) (lf 138001997692998) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 1117018059967332359) (lf 999910180299456586) (lf 3288473613)) (node (lf 11216124835161333678096) (lf 8855446060660679245876) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48384216547396) (lf 1130484879725854732) (lf 48384216547396) (lf 48384216547396)) (node (lf 3350935) (lf 999900281473581064) (lf 3350935) (lf 3350935))) (node (node (lf 50031738707987) (lf 1008918473160097816) (lf 50031738707987) (lf 50031738707987)) (node (lf 136902151184565) (lf 1026926274868330560) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826911) (lf 1130514567211335702) (lf 1826911) (lf 1826911)) (node (lf 3211625) (lf 828744804740546580) (lf 3211625) (lf 3211625))) (node (node (lf 3422904355) (lf 9150485866255372320796) (lf 3422904355) (lf 3422904355)) (node (lf 55530505183301) (lf 1026932871938097228) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846502) (lf 1130525563401519142) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1080958477897957420) (lf 108861718052886) (lf 1080958477897957420) (lf 1080958477897957420))))) (node (node (node (node (lf 548883) (lf 1080962875944468532) (lf 12348882970) (lf 548883)) (node (lf 125905692565667) (lf 8412724189696705167388) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 1117004865827848268) (lf 125908377182341) (lf 125908377182341)) (node (lf 58830516477995) (lf 1130514568956166192) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1663115) (lf 981901276328181844) (lf 972878685991010346) (lf 1663115)) (node (lf 26391299260428) (lf 8412553066105004310580) (lf 26391299260428) (lf 26391299260428)) (node (lf 1679437) (lf 1026943867457142880) (lf 1679437) (lf 1679437)) (node (lf 2007269) (lf 1130534363252768862) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 85767678558232) (lf 111063828348996) (lf 12013723795)) (node (lf 12550840499) (lf 8486403096093294919738) (lf 12550840499) (lf 12550840499)) (node (lf 4353854988144777773078) (lf 1130534357749841932) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3277079) (lf 9127657480) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 1035947767908483096) (lf 1302559) (lf 1302559)) (node (lf 11732417495893935505438) (lf 8043699260418551283784) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510329888) (lf 1130494776672829472) (lf 6510329888) (lf 6510329888)) (node (lf 9060401176) (lf 6272631656766815633428) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 1597587) (lf 1116994970222804999) (lf 7305766425083811184672) (lf 1597587)) (node (lf 1324114368157466630) (lf 810742498040643628) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 113812943986883) (lf 1008922871877861460) (lf 113812943986883) (lf 113812943986883)) (node (lf 7584211023) (lf 138003608961118) (lf 7584211023) (lf 7584211023))) (node (node (lf 6346382602072256233604) (lf 136347495612423) (lf 12349472816) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 7822338320538517733428) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 9150666050922397696102) (lf 6375989323) (lf 6375989323)) (node (lf 8121139304) (lf 7231799291609604079624) (lf 8121139304) (lf 8121139304))) (node (node (lf 117110136283269) (lf 1008905279020367896) (lf 14899019870) (lf 117110136283269)) (node (lf 101716973625493) (lf 1080966172667199546) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865737) (lf 1103489670777962516) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227943) (lf 765688905285713932) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 136347495776280) (lf 1318945) (lf 1318945)) (node (lf 106115691389105) (lf 1080973869248593992) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 1130494776941264932) (lf 15504007331) (lf 15504007331)) (node (lf 774704907143184412) (lf 101165002719252) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 13221568645) (lf 918844284206678088) (lf 999900283352629284) (lf 13221568645)) (node (lf 12416491657) (lf 8412634126500250615852) (lf 12416491657) (lf 12416491657)) (node (lf 48933166948361) (lf 119853881704534) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129789796400) (lf 1103500669115629636) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1433739) (lf 123154631311456) (lf 13154844740) (lf 1433739)) (node (lf 16040583343) (lf 1026919677798563892) (lf 16040583343) (lf 16040583343)) (node (lf 5704933395) (lf 1103490769484300296) (lf 5704933395) (lf 5704933395)) (node (lf 7919747166) (lf 828753600028393480) (lf 7919747166) (lf 7919747166))) (node (node (lf 48930482233367) (lf 1008911876090232856) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107989974287270054) (lf 900825484362317888) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1794139) (lf 1103472078725873686) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 8781442889593360089100) (lf 3350935) (lf 3350935))) (node (node (lf 123705863938193) (lf 8855247889082935050268) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624713411) (lf 9150620998433449492552) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 1130534359360454692) (lf 1892455) (lf 1892455)) (node (lf 810742500255236140) (lf 7453232285785140805654) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 1122313) (lf 1117002668079775816) (lf 972878685722574886) (lf 1122313)) (node (lf 102816082665643) (lf 1116987273641639980) (lf 102816082665643) (lf 102816082665643)) (node (lf 50032947060803) (lf 136347495776342) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056437) (lf 16845979722) (lf 2056437) (lf 2056437))) (node (node (lf 9731940489) (lf 126453166194790) (lf 14899675230) (lf 9731940489)) (node (lf 12953460911) (lf 8855464075059188760628) (lf 12953460911) (lf 12953460911)) (node (lf 119311307530437) (lf 1130491476795719692) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293449) (lf 7453340364479616499720) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897410068490) (lf 981901273039798296) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576115755) (lf 981890278997311552) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510338135) (lf 134700241584150) (lf 6510338135) (lf 6510338135)) (node (lf 3285391) (lf 720657306387431444) (lf 3285391) (lf 3285391))) (node (node (lf 12013838499) (lf 9150503880653881835548) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021381) (lf 1117004865827684428) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870067985174806694) (lf 1130534359494672422) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 864790093830291508) (lf 909809595080851478) (lf 864790093830291508) (lf 864790093830291508))))) (node (node (node (node (lf 1138821) (lf 864793392365174842) (lf 999917870841004058) (lf 1138821)) (node (lf 15369347237) (lf 8855464061865049227292) (lf 15369347237) (lf 15369347237)) (node (lf 8412670170696942895236) (lf 1026937269984608340) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 58830449360938) (lf 138000521297968) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 42334217805837) (lf 116557561544788) (lf 7453340383171314171946) (lf 42334217805837)) (node (lf 130303739125901) (lf 8412580087702768582708) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336164282380) (lf 9150621011627589025888) (lf 42336164282380) (lf 42336164282380)) (node (lf 991351) (lf 6272523563778688778248) (lf 991351) (lf 991351))) (node (node (lf 29139004465171) (lf 1080949679992307736) (lf 972885278631592004) (lf 29139004465171)) (node (lf 1466531) (lf 9150503897146556252218) (lf 1466531) (lf 1466531)) (node (lf 48934106603593) (lf 1103469879568367636) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244315) (lf 666609712409772044) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 1026943867054456856) (lf 2080595991) (lf 2080595991)) (node (lf 12953575599) (lf 9150503904843137646664) (lf 12953575599) (lf 12953575599)) (node (lf 123709958062240) (lf 138001058627616) (lf 123709958062240) (lf 123709958062240)) (node (lf 123151744958475) (lf 828753600833699860) (lf 123151744958475) (lf 123151744958475)))) (node (node (node (lf 872488965) (lf 900825487650652224) (lf 8191246169420499304480) (lf 872488965)) (node (lf 1433767) (lf 9150422824656682041388) (lf 1433767) (lf 1433767)) (node (lf 8486430125394151096454) (lf 1026937270387376212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110620845065368920025317422) (lf 138004682702958) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046286980775231620) (lf 1008926172627337306) (lf 7969849220534656024624) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 8855355988668131672116) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1103464381204840456) (lf 7449862223) (lf 7449862223)) (node (lf 136905708437688) (lf 8191029983444245594120) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 954862087049461892) (lf 1080962874132037656) (lf 8781650096957661364312) (lf 954862087049461892)) (node (lf 1098977826827436180) (lf 981886980462428218) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287234073) (lf 1103492969312894996) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195179) (lf 1071933684510310412) (lf 3195179) (lf 3195179))) (node (node (lf 35736342732817) (lf 7822194192156302082076) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115624272048) (lf 8486484168583169130568) (lf 106115624272048) (lf 106115624272048)) (node (lf 57731139018789) (lf 1130500274499485732) (lf 57731139018789) (lf 57731139018789)) (node (lf 918820095219302428) (lf 8191246162823429537812) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 11074183301) (lf 109960223178824) (lf 111061680865316) (lf 11074183301)) (node (lf 96768164659336) (lf 9150503889449974857772) (lf 96768164659336) (lf 96768164659336)) (node (lf 119310502125765) (lf 1035951066443415638) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507124990128) (lf 1130534361507938372) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695879) (lf 1117015862219309152) (lf 1071964475802632260) (lf 1695879)) (node (lf 62126769446959) (lf 1116991671688151092) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916739) (lf 16442785800) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 7305676339897124077576) (lf 3187075) (lf 3187075))) (node (node (lf 48929945329673) (lf 954873077803057176) (lf 48929945329673) (lf 48929945329673)) (node (lf 1107989973884518550) (lf 918839884214009920) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 51683154083866) (lf 1103475377260806166) (lf 51683154083866) (lf 51683154083866)) (node (lf 3260743) (lf 999900281742016524) (lf 3260743) (lf 3260743))) (node (node (lf 1008894837821505680) (lf 8412553052910864777244) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161600707) (lf 8265096220299510841420) (lf 14161600707) (lf 14161600707)) (node (lf 65428391780423) (lf 1130507971215212582) (lf 65428391780423) (lf 65428391780423)) (node (lf 918828891043889196) (lf 891813891356016662) (lf 918828891043889196) (lf 918828891043889196)))) (node (node (node (lf 9740205143287027277830) (lf 1008918476045942860) (lf 104464745218086) (lf 9740205143287027277830)) (node (lf 783720904639398026) (lf 9150566939844758159404) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99740291179273090748661770) (lf 1008926170412744794) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056439) (lf 1130534361910591562) (lf 2056439) (lf 2056439))) (node (node (lf 11879456905) (lf 1117019160485757030) (lf 118759604682840) (lf 11879456905)) (node (lf 132504104607917) (lf 1080962874132480052) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098997070630109380) (lf 1103475376589717516) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244301) (lf 7969876220142187741192) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 116555346771992) (lf 15944730714125) (lf 15944730714125)) (node (lf 34088820293674) (lf 1008911876761583680) (lf 34088820293674) (lf 34088820293674)) (node (lf 6376054815) (lf 137999715434522) (lf 6376054815) (lf 6376054815)) (node (lf 3219847) (lf 855765297221812244) (lf 3219847) (lf 3219847))) (node (node (lf 15235113123) (lf 954848890023739420) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 8412724216084984234060) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642343) (lf 1130507971483648042) (lf 66528037642343) (lf 66528037642343)) (node (lf 954862086377865268) (lf 765699900402040858) (lf 954862086377865268) (lf 954862086377865268))))) (node (node (node (node (lf 1138823) (lf 954865384912748602) (lf 828753601639006240) (lf 1138823)) (node (lf 99517413499013) (lf 9150620974244193681436) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630151028807) (lf 1117009263874195540) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676941) (lf 134703463465030) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017453136398098442) (lf 119855827861590) (lf 7453376411968333201450) (lf 81000834017453136398098442)) (node (lf 792728653582860428) (lf 900818887292551220) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886822541) (lf 1035953265735155812) (lf 130305886822541) (lf 130305886822541)) (node (lf 974935) (lf 5534689829625983565832) (lf 974935) (lf 974935))) (node (node (lf 46732801187861) (lf 94563771711512) (lf 122059079008326) (lf 46732801187861)) (node (lf 1482805) (lf 8412670162993851039802) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 1103473178103300116) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211553) (lf 7010429357724455305228) (lf 3211553) (lf 3211553))) (node (node (lf 6375596055) (lf 1035953265466703896) (lf 6375596055) (lf 6375596055)) (node (lf 864796144299262110) (lf 8486457146985404858440) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1859683) (lf 1130512368859136032) (lf 1859683) (lf 1859683)) (node (lf 126452897726488) (lf 828759098391920660) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 1409392645) (lf 981890281211904064) (lf 828755800930730020) (lf 1409392645)) (node (lf 11879637157) (lf 7527172396562072010796) (lf 11879637157) (lf 11879637157)) (node (lf 1646665) (lf 8855473099850629562452) (lf 1646665) (lf 1646665)) (node (lf 131957436235950) (lf 16443228222) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 647215) (lf 119856096428122) (lf 8781560002974881234992) (lf 647215)) (node (lf 11879702699) (lf 8265096207105371308084) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 1130491476527284232) (lf 14966972615) (lf 14966972615)) (node (lf 2056379) (lf 828750301493461000) (lf 2056379) (lf 2056379))) (node (node (lf 84023517438318590189256710) (lf 1008908577555300376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819308695) (lf 8855464078357723643962) (lf 12819308695) (lf 12819308695)) (node (lf 136904298930389) (lf 1103500665894404116) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178801) (lf 7010483400919983849484) (lf 3178801) (lf 3178801))) (node (node (lf 87046200935750735069642768) (lf 8486276978811053899804) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115221553312) (lf 1008916274808094792) (lf 106115221553312) (lf 106115221553312)) (node (lf 57181383196708) (lf 1130511269615927332) (lf 57181383196708) (lf 57181383196708)) (node (lf 1008892087766876188) (lf 8191327227616722354196) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 73735) (lf 1008916276754251848) (lf 8191327236412815376420) (lf 73735)) (node (lf 1400875) (lf 8412670155297269645356) (lf 1400875) (lf 1400875)) (node (lf 118760746303684) (lf 1035953265466703958) (lf 118760746303684) (lf 118760746303684)) (node (lf 974947) (lf 1103500669249847366) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 125353654567012) (lf 108864000032838) (lf 7600842271574581133446)) (node (lf 62126769446929) (lf 8855419039062914973748) (lf 62126769446929) (lf 62126769446929)) (node (lf 981901281160872082) (lf 1130525561388253192) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3252619) (lf 891813890416492552) (lf 3252619) (lf 3252619))) (node (node (lf 32437539397651) (lf 1035937872303685656) (lf 32437539397651) (lf 32437539397651)) (node (lf 1581241) (lf 954868681233039424) (lf 1581241) (lf 1581241)) (node (lf 137453853434066) (lf 1130507970141470742) (lf 137453853434066) (lf 137453853434066)) (node (lf 3244363) (lf 111060070252556) (lf 3244363) (lf 3244363))) (node (node (lf 1335331) (lf 864776897476165660) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 8855392030659290234956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 1130514568285077542) (lf 131407143526567) (lf 131407143526567)) (node (lf 1035922479140667399) (lf 101165136936982) (lf 1035922479140667399) (lf 1035922479140667399)))) (node (node (node (lf 900799099506311300) (lf 112159515033676) (lf 111061815083046) (lf 900799099506311300)) (node (lf 1417261) (lf 1026915280154820652) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 8855464095949909688410) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056419) (lf 2007144) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 136347495776263) (lf 130854232637544) (lf 1812111379)) (node (lf 16174686353) (lf 864793390150582330) (lf 16174686353) (lf 16174686353)) (node (lf 1098997070629994644) (lf 1130507969470382092) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3244303) (lf 7969885227341442498568) (lf 3244303) (lf 3244303))) (node (node (lf 15944663597068) (lf 123151745466392) (lf 15944663597068) (lf 15944663597068)) (node (lf 1126004372998078634) (lf 9150611986836148224064) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1008928926708908190) (lf 16845832218) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 102263909990424) (lf 6051252713483388846100) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 55528894341157) (lf 1026906483659030556) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 9150593979034708475980) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454227529) (lf 1130514568553513002) (lf 62129454227529) (lf 62129454227529)) (node (lf 1008905281906409524) (lf 909817289648668698) (lf 1008905281906409524) (lf 1008905281906409524)))))) (node (node (node (node (node (lf 286725) (lf 98965375500340) (lf 111063023042586) (lf 286725)) (node (lf 12148056227) (lf 8486484144393913319452) (lf 12148056227) (lf 12148056227)) (node (lf 125908377247941) (lf 1035940071595622476) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196226605860028488) (lf 1130534359763107882) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 614411) (lf 116557292945492) (lf 8781442906086034505770) (lf 614411)) (node (lf 26391299309604) (lf 1080958476085968940) (lf 26391299309604) (lf 26391299309604)) (node (lf 981897982156300426) (lf 1080983764853407834) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1728691) (lf 134704670769240) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 1117024658312331376) (lf 108864805060676) (lf 10134659219)) (node (lf 3557187603) (lf 8043681238323460374586) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 16845471756) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 8781559980984648679432) (lf 3227925) (lf 3227925))) (node (node (lf 10738704524) (lf 136347495612440) (lf 10738704524) (lf 10738704524)) (node (lf 4362592315) (lf 1116998268758081600) (lf 4362592315) (lf 4362592315)) (node (lf 1843297) (lf 16845176858) (lf 1843297) (lf 1843297)) (node (lf 112159514787864) (lf 7969714097152671875092) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 1335435) (lf 102261695397895) (lf 972878685319921696) (lf 1335435)) (node (lf 1368103) (lf 7822230229749414133804) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 9150566961834990714964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856929895) (lf 2056376) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112710479093893) (lf 126452897726550) (lf 122057199960106) (lf 112710479093893)) (node (lf 1433647) (lf 900818888634728500) (lf 1433647) (lf 1433647)) (node (lf 129756131000460) (lf 9150666049822886068324) (lf 129756131000460) (lf 129756131000460)) (node (lf 2039929) (lf 8191020976244990836744) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626117) (lf 900818886352863256) (lf 8191327257303536304202) (lf 99516339626117)) (node (lf 3557064724) (lf 1026922976333447226) (lf 3557064724) (lf 3557064724)) (node (lf 53332287332425) (lf 138001058529300) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227941) (lf 82472767504396) (lf 3227941) (lf 3227941))) (node (node (lf 14966579351) (lf 1080990361923141656) (lf 14966579351) (lf 14966579351)) (node (lf 35738289045536) (lf 1026930672914841672) (lf 35738289045536) (lf 35738289045536)) (node (lf 15369789635) (lf 134700912672800) (lf 15369789635) (lf 15369789635)) (node (lf 136348502523928) (lf 12349243412) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 9463472261) (lf 1116998269764829248) (lf 8781442902787499622436) (lf 9463472261)) (node (lf 12416508041) (lf 7822338316140471222316) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964745) (lf 1008926169741606998) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974385) (lf 1130514570298343492) (lf 1974385) (lf 1974385))) (node (node (lf 1433745) (lf 1117012563684425818) (lf 909831590682116158) (lf 1433745)) (node (lf 12819226795) (lf 9150539922645040398388) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 1130500272620437512) (lf 5839167571) (lf 5839167571)) (node (lf 7986864191) (lf 6272631650169745866760) (lf 7986864191) (lf 7986864191))) (node (node (lf 13745439023113) (lf 1116994970222805016) (lf 13745439023113) (lf 13745439023113)) (node (lf 16577454247) (lf 1080966172667363386) (lf 16577454247) (lf 16577454247)) (node (lf 136354006204616) (lf 134700240945174) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244351) (lf 7305676342096147333132) (lf 3244351) (lf 3244351))) (node (node (lf 123705863954589) (lf 8043591149838238384156) (lf 123705863954589) (lf 123705863954589)) (node (lf 5570650179) (lf 9150611991234194735176) (lf 5570650179) (lf 5570650179)) (node (lf 1099004218327990436) (lf 1130525563267301412) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1116978477548142599) (lf 7969714098252183502870) (lf 1116978477548142599) (lf 1116978477548142599)))) (node (node (node (lf 1237127) (lf 109960491778120) (lf 8781442903887011250214) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 1008900880974135340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118760746287240) (lf 1080990361923141718) (lf 118760746287240) (lf 118760746287240)) (node (lf 679987) (lf 1103512763877933126) (lf 679987) (lf 679987))) (node (node (lf 2214731785) (lf 1117018059967332363) (lf 111063023288394) (lf 2214731785)) (node (lf 11879702701) (lf 9150593965840568942644) (lf 11879702701) (lf 11879702701)) (node (lf 48384216547348) (lf 1130485979237498892) (lf 48384216547348) (lf 48384216547348)) (node (lf 3178761) (lf 101164197412872) (lf 3178761) (lf 3178761))) (node (node (lf 85231410240267290920763402) (lf 1035940071326973976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 1080969471202082880) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034775) (lf 16442900502) (lf 53332690034775) (lf 53332690034775)) (node (lf 3228009) (lf 7453160227091591118868) (lf 3228009) (lf 3228009))) (node (node (lf 6644129827) (lf 8412634117704157593628) (lf 6644129827) (lf 6644129827)) (node (lf 55531042054213) (lf 1035940071327055948) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071983720075411622) (lf 134701315325990) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1116987273641295883) (lf 8191246163922941165590) (lf 1116987273641295883) (lf 1116987273641295883))))) (node (node (node (node (lf 548899) (lf 1116991672695062580) (lf 13288128538) (lf 548899)) (node (lf 125906229436579) (lf 1008892085552283676) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172896167502018) (lf 9150666036628746534988) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 60480320979018) (lf 16443113520) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1155085) (lf 1008922873824018516) (lf 999900283755282474) (lf 1155085)) (node (lf 97318390292645) (lf 837768493851426868) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 9150612004428334268512) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007253) (lf 134706147213416) (lf 2007253) (lf 2007253))) (node (node (lf 14161207443) (lf 1008892084880637976) (lf 909834883848290372) (lf 14161207443)) (node (lf 12148170915) (lf 8855337977568157040698) (lf 12148170915) (lf 12148170915)) (node (lf 4353854987594686316566) (lf 1103464382010146836) (lf 4353854987594686316566) (lf 4353854987594686316566)) (node (lf 3293463) (lf 8191327221019652587528) (lf 3293463) (lf 3293463))) (node (node (lf 2214846491) (lf 119853881704472) (lf 2214846491) (lf 2214846491)) (node (lf 12953575611) (lf 8265060189303468556360) (lf 12953575611) (lf 12953575611)) (node (lf 6510280736) (lf 1130496975696117792) (lf 6510280736) (lf 6510280736)) (node (lf 9328836632) (lf 6493992585651732906004) (lf 9328836632) (lf 9328836632)))) (node (node (node (lf 1597603) (lf 1116994971229945914) (lf 7453340377673756033056) (lf 1597603)) (node (lf 1324114368627269638) (lf 9150395803058917769260) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 127007083520195) (lf 8855446078252865290324) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449960551) (lf 16443179112) (lf 7449960551) (lf 7449960551))) (node (node (lf 7526974222789667537028) (lf 136348502523990) (lf 972878686393663536) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 8265060178308352278580) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1117024657037197418) (lf 7449731147) (lf 7449731147)) (node (lf 8121139288) (lf 7453160220494521352200) (lf 8121139288) (lf 8121139288))) (node (node (lf 810733704834072708) (lf 1026919677798285336) (lf 130856782774366) (lf 810733704834072708)) (node (lf 1098979476296319140) (lf 1116994970223034426) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48933972287513) (lf 1130511268542185492) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260711) (lf 101164465209356) (lf 3260711) (lf 3260711))) (node (node (lf 35736342749213) (lf 1117024657037197336) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691389089) (lf 1117002666804428872) (lf 106115691389089) (lf 106115691389089)) (node (lf 1035953273856082082) (lf 1103475378200330276) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 810733704162213916) (lf 1071957876316946452) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 10000375941) (lf 918844284475113544) (lf 101166076461092) (lf 10000375941)) (node (lf 12416589961) (lf 8486421102795223040044) (lf 12416589961) (lf 12416589961)) (node (lf 57729259970569) (lf 1080983764853276758) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584202800) (lf 1130522266879852612) (lf 7584202800) (lf 7584202800))) (node (node (lf 1695883) (lf 1080987065200279648) (lf 972885284000301124) (lf 1695883)) (node (lf 8781505959783715651750) (lf 1035926877187522612) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 1130512367248523272) (lf 6107619411) (lf 6107619411)) (node (lf 7919747134) (lf 8781397851398063046664) (lf 7919747134) (lf 7919747134))) (node (node (lf 48929945346057) (lf 1026926274868150296) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974287270038) (lf 8043681241621995257920) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232909840411) (lf 1130493676490096662) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162439) (lf 909828289194442764) (lf 3162439) (lf 3162439))) (node (node (lf 123708011454621) (lf 9150395794262824747036) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161584323) (lf 1080973869248757832) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 1130496976098770982) (lf 61029942616135) (lf 61029942616135)) (node (lf 837764098019508268) (lf 91269531746326) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 9739988966106397196292) (lf 954875280517398604) (lf 999900283486847014) (lf 9739988966106397196292)) (node (lf 102815948431523) (lf 8486484153190006341676) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979623499) (lf 1117024657037197398) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 1130525565817438282) (lf 2007267) (lf 2007267))) (node (node (lf 10805715085) (lf 1080990363466727526) (lf 1507432) (lf 10805715085)) (node (lf 16174686383) (lf 9150611980239078457396) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530389) (lf 1103472078054785036) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326217) (lf 104462731952136) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 1008922871206674456) (lf 1286173) (lf 1286173)) (node (lf 34638576115739) (lf 8855419045659984740416) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510338127) (lf 137998776467478) (lf 6510338127) (lf 6510338127)) (node (lf 3309935) (lf 738671705165348884) (lf 3309935) (lf 3309935))) (node (node (lf 15235063971) (lf 954848888681562140) (lf 15235063971) (lf 15235063971)) (node (lf 112713432342723) (lf 981896876067078220) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454243941) (lf 1103478677137915946) (lf 62129454243941) (lf 62129454243941)) (node (lf 900818890849321012) (lf 10067181590) (lf 900818890849321012) (lf 900818890849321012))))) (node (node (node (node (lf 1204357) (lf 900822189115768890) (lf 122052770775066) (lf 1204357)) (node (lf 12148056197) (lf 9150611967044938924060) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172895966150788) (lf 1035944469373567060) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177957) (lf 1130534360165761072) (lf 16175177957) (lf 16175177957))) (node (node (lf 80999653353768227677749252) (lf 1080980468130512980) (lf 8781505956480817807402) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 9150449850652492824628) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167939596) (lf 1080987063388291168) (lf 5167939596) (lf 5167939596)) (node (lf 8121147495) (lf 6493884492663606050824) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004497941) (lf 1116978477548142616) (lf 111063962566726) (lf 29139004497941)) (node (lf 1466515) (lf 954865381355978810) (lf 1466515) (lf 1466515)) (node (lf 66526426882133) (lf 1130491477332590612) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277083) (lf 6051198665889813790732) (lf 3277083) (lf 3277083))) (node (node (lf 4228112411) (lf 1035951066443415576) (lf 4228112411) (lf 4228112411)) (node (lf 12953575583) (lf 954873077937373256) (lf 12953575583) (lf 12953575583)) (node (lf 15101313184) (lf 1130507970812559392) (lf 15101313184) (lf 15101313184)) (node (lf 123154631229464) (lf 828755799856988180) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 1409359877) (lf 918839886428602432) (lf 111061412429856) (lf 1409359877)) (node (lf 15503581351) (lf 8043645201829859950636) (lf 15503581351) (lf 15503581351)) (node (lf 1035937878814244998) (lf 8855464092651374805076) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507192058063) (lf 1130511271360757822) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 139271) (lf 1026940571136852058) (lf 108863462883376) (lf 139271)) (node (lf 4228243495) (lf 9150503893848021368884) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 1130485978969063432) (lf 13893198023) (lf 13893198023)) (node (lf 1121531563521802424) (lf 891787497707880456) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 954862087519248516) (lf 1116991671687872536) (lf 1071975465952804952) (lf 954862087519248516)) (node (lf 1098979476296204436) (lf 8855419042361449857082) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526963769369) (lf 1130514567077117972) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244331) (lf 6051252709085342334988) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293661) (lf 774704903586414620) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115624272032) (lf 981894677043822664) (lf 106115624272032) (lf 106115624272032)) (node (lf 57181383442500) (lf 134702523777060) (lf 57181383442500) (lf 57181383442500)) (node (lf 954848892238331932) (lf 111060607123476) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 13221666949) (lf 109960491614280) (lf 909817291662245924) (lf 13221666949)) (node (lf 101166211170440) (lf 954857684774584364) (lf 101166211170440) (lf 101166211170440)) (node (lf 110514274869385) (lf 123152416637014) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507124990128) (lf 1130514570432561222) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1433759) (lf 1035953267681312868) (lf 13289062470) (lf 1433759)) (node (lf 35737416605713) (lf 8265123228703135580212) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 16845438984) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 7453250292487068925960) (lf 3195139) (lf 3195139))) (node (node (lf 48930482233353) (lf 109956934729752) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953526453) (lf 9150503900445091135552) (lf 12953526453) (lf 12953526453)) (node (lf 51683154018330) (lf 1130496975025029142) (lf 51683154018330) (lf 51683154018330)) (node (lf 3293511) (lf 101164465848332) (lf 3293511) (lf 3293511))) (node (node (lf 1008911880453079196) (lf 9150422815860589019164) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15235342531) (lf 8412670172889455689804) (lf 15235342531) (lf 15235342531)) (node (lf 65428391780391) (lf 1130511269750145062) (lf 65428391780391) (lf 65428391780391)) (node (lf 918828891312324652) (lf 909828289865531414) (lf 918828891312324652) (lf 918828891312324652)))) (node (node (node (lf 9731907717) (lf 1026932871938015243) (lf 7969849215037097885734) (lf 9731907717)) (node (lf 837765199746654346) (lf 1008900881645305900) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 99740291233317385855918090) (lf 8855446081551400173658) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023651) (lf 16443441240) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 1117019160754192486) (lf 1071975470918910040) (lf 11879587985)) (node (lf 132503030833297) (lf 1116991671688314932) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098997070630109332) (lf 1130496974353940492) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3293453) (lf 882780300735184904) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 1080980466318344216) (lf 18143888187405) (lf 18143888187405)) (node (lf 34088820293658) (lf 9150593972437638709312) (lf 34088820293658) (lf 34088820293658)) (node (lf 123710025195727) (lf 137999849668634) (lf 123710025195727) (lf 123710025195727)) (node (lf 85771235328024) (lf 909808493555564564) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 8338730055520019054755) (lf 8855392004271011168284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 8486511192379956658252) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243913) (lf 1130511270018580522) (lf 62129454243913) (lf 62129454243913)) (node (lf 98965106901044) (lf 101165807435802) (lf 98965106901044) (lf 98965106901044))))) (node (node (node (node (lf 1204359) (lf 981886982408585274) (lf 8191102054232423186464) (lf 1204359)) (node (lf 125906229502117) (lf 1080949679992946716) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687899719) (lf 8265123246295321624660) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676909) (lf 138001998348358) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293082253) (lf 123154362794070) (lf 108863060230186) (lf 95118293082253)) (node (lf 1062946280693907620) (lf 8043681235024925491252) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 129756131049668) (lf 8855473108646722584676) (lf 129756131049668) (lf 129756131049668)) (node (lf 7986798679) (lf 828743704423596040) (lf 7986798679) (lf 7986798679))) (node (node (lf 83418980732527781374738436) (lf 1008900880973791256) (lf 13288407110) (lf 83418980732527781374738436)) (node (lf 29140480991253) (lf 954865382698156090) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348761) (lf 1130494775867523092) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244321) (lf 7453151215494289850380) (lf 3244321) (lf 3244321))) (node (node (lf 10805829783) (lf 125351439925272) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 954873079279550536) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 1130514567882424352) (lf 6913040483) (lf 6913040483)) (node (lf 126453166161944) (lf 7453277320681902964756) (lf 126453166161944) (lf 126453166161944)))) (node (node (node (lf 2483134469) (lf 1026926277485690944) (lf 7010528450110397169700) (lf 2483134469)) (node (lf 12416508069) (lf 900814489246040108) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964805) (lf 9150621005030519259220) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080995317645164718) (lf 16845881406) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81605370723245044590002182) (lf 1080983766665396314) (lf 122057602613296) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 8412670159695316156468) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1130493675550572552) (lf 16040714439) (lf 16040714439)) (node (lf 2056429) (lf 7453205256490795139080) (lf 2056429) (lf 2056429))) (node (node (lf 10256777031044682629126) (lf 1026922976333217816) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577454265) (lf 9150611983537613340730) (lf 16577454265) (lf 16577454265)) (node (lf 136903762026697) (lf 1130525562193559572) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211569) (lf 7453205258689818394636) (lf 3211569) (lf 3211569))) (node (node (lf 87046201075363972919820304) (lf 774704904928591900) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1597507) (lf 9150593976835685220424) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 1130512369127571492) (lf 125909316706469) (lf 125909316706469)) (node (lf 1026906486276390940) (lf 101165136298006) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 188423) (lf 1026930675532202056) (lf 828755801064947750) (lf 188423)) (node (lf 58827026571307) (lf 8486457131592242069548) (lf 58827026571307) (lf 58827026571307)) (node (lf 972888033719779464) (lf 125351439925334) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 974931) (lf 1130522267014070342) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 1080989263955099748) (lf 1071965575314260038) (lf 1187857)) (node (lf 11215908654132681342992) (lf 9150566944242804670516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 134699302060040) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 909828288926007304) (lf 3260675) (lf 3260675))) (node (node (lf 50029725442067) (lf 109958276907032) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711688377) (lf 9150539929242110165056) (lf 16711688377) (lf 16711688377)) (node (lf 137453853434058) (lf 1103489670912180246) (lf 137453853434058) (lf 137453853434058)) (node (lf 3260747) (lf 909804097522712588) (lf 3260747) (lf 3260747))) (node (node (lf 2617548835) (lf 9150449837458353291292) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 9150539935839179931724) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 16443031590) (lf 135805726941351) (lf 135805726941351)) (node (lf 1035922481624170540) (lf 7969849206241004863510) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 1138699) (lf 1080976068271767563) (lf 8781559997477323096102) (lf 1138699)) (node (lf 26941055131685) (lf 9150611975841031946284) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410282221763) (lf 9150612001129799385178) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056403) (lf 2056296) (lf 2056403) (lf 2056403))) (node (node (lf 3422724115) (lf 136347495776267) (lf 108864402407486) (lf 3422724115)) (node (lf 8855301943827497320592) (lf 8855301948771138011194) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232775721031) (lf 1130511268005314572) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260687) (lf 8191246156226359771144) (lf 3260687) (lf 3260687))) (node (node (lf 17594132365324) (lf 125351037157400) (lf 17594132365324) (lf 17594132365324)) (node (lf 137451705688242) (lf 1035933474525855808) (lf 137451705688242) (lf 137451705688242)) (node (lf 123160269373598) (lf 138001460477978) (lf 123160269373598) (lf 123160269373598)) (node (lf 105562176487448) (lf 6272613642368306118676) (lf 105562176487448) (lf 105562176487448))) (node (node (lf 55528894275589) (lf 85769021210652) (lf 55528894275589) (lf 55528894275589)) (node (lf 112713432342661) (lf 8486529206778466173004) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500738633) (lf 16845717546) (lf 66527500738633) (lf 66527500738633)) (node (lf 1026919677798285323) (lf 909820588183601178) (lf 1026919677798285323) (lf 1026919677798285323)))))) (node (node (node (node (node (lf 548869) (lf 1080962874132037639) (lf 118759604551706) (lf 548869)) (node (lf 15369281699) (lf 981870487788011548) (lf 15369281699) (lf 15369281699)) (node (lf 117111747289221) (lf 8855473095452583051340) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076801099) (lf 1130507971886301232) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1155211) (lf 116557561380948) (lf 891813892698193962) (lf 1155211)) (node (lf 26391299309580) (lf 1116987273641803820) (lf 26391299309580) (lf 26391299309580)) (node (lf 981896882577490058) (lf 1117012562409242714) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9224480056518695862450) (lf 134705073422430) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 900805692213133336) (lf 7969885260326791331908) (lf 12013707411)) (node (lf 11289668610479358230546) (lf 8265042167208377647162) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 65426780905495) (lf 1130525561656688652) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162391) (lf 118756383326216) (lf 3162391) (lf 3162391))) (node (node (lf 10537304204) (lf 1008926169741606936) (lf 10537304204) (lf 10537304204)) (node (lf 4362592303) (lf 9150666030031676768320) (lf 4362592303) (lf 4362592303)) (node (lf 6510329944) (lf 138004682096666) (lf 6510329944) (lf 6510329944)) (node (lf 116557292929048) (lf 8191075026037589147668) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 1597579) (lf 102263910383674) (lf 999900283084193824) (lf 1597579)) (node (lf 1324083581831888902) (lf 8043591158634331406380) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 98531217821735768226848774) (lf 8412724220483030745172) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584211051) (lf 134704671424600) (lf 7584211051) (lf 7584211051))) (node (node (lf 112711552835717) (lf 131950455947350) (lf 8191327239711350259754) (lf 112711552835717)) (node (lf 3288719403) (lf 8855337974269622157364) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 1080990361923174502) (lf 1695823) (lf 1695823)) (node (lf 66528440295513) (lf 675614712641273864) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 117108525670533) (lf 954862082686615576) (lf 122060286967896) (lf 117108525670533)) (node (lf 101716973740197) (lf 1035930175722405946) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769429) (lf 1103486372243030036) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162407) (lf 720652908340920332) (lf 3162407) (lf 3162407))) (node (node (lf 14966841503) (lf 1117019159478976536) (lf 14966841503) (lf 14966841503)) (node (lf 35738289045536) (lf 1035937872303800392) (lf 35738289045536) (lf 35738289045536)) (node (lf 15369789603) (lf 137999447556128) (lf 15369789603) (lf 15369789603)) (node (lf 136347495104523) (lf 972878684514615316) (lf 136347495104523) (lf 136347495104523)))) (node (node (node (lf 10000343173) (lf 1116998268757737483) (lf 909828290805055524) (lf 10000343173)) (node (lf 12416589989) (lf 918828887755554860) (lf 12416589989) (lf 12416589989)) (node (lf 57729259986953) (lf 1026940568519524438) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856913457) (lf 16443277380) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695889) (lf 1026943869671735392) (lf 972881985465417790) (lf 1695889)) (node (lf 16040452267) (lf 981883680853770292) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 134702523547656) (lf 6107603027) (lf 6107603027)) (node (lf 7986733119) (lf 6493992579054663139336) (lf 7986733119) (lf 7986733119))) (node (node (lf 48929945346069) (lf 954868679756480536) (lf 48929945346069) (lf 48929945346069)) (node (lf 16577257623) (lf 1116994970223198266) (lf 16577257623) (lf 16577257623)) (node (lf 136354476007624) (lf 137998775828502) (lf 136354476007624) (lf 136354476007624)) (node (lf 3277119) (lf 7453250294686092181516) (lf 3277119) (lf 3277119))) (node (node (lf 123708011454623) (lf 8412526031313100505116) (lf 123708011454623) (lf 123708011454623)) (node (lf 6644392003) (lf 1035937872572366920) (lf 6644392003) (lf 6644392003)) (node (lf 9003074083391570215076) (lf 134701181108260) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1116978477548142603) (lf 8191075027137100775446) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 1368199) (lf 1117002666804314119) (lf 891813892429758502) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 1035922479141011500) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1663051) (lf 1117019159478976598) (lf 1663051) (lf 1663051)) (node (lf 64877763379250) (lf 1130534361642156102) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 3288473609) (lf 1117018061242564708) (lf 1071967774337515594) (lf 3288473609)) (node (lf 106114751783085) (lf 8486529193584326639668) (lf 106114751783085) (lf 106114751783085)) (node (lf 46734747664404) (lf 134699569856524) (lf 46734747664404) (lf 46734747664404)) (node (lf 3211529) (lf 1071957875511640072) (lf 3211529) (lf 3211529))) (node (node (lf 85232590831888008332066826) (lf 1117004865827602456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 1116998268757917760) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034767) (lf 16845553686) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342697) (lf 7969669061156398088212) (lf 3342697) (lf 3342697))) (node (node (lf 11208532131) (lf 8486421093999130017820) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 112157300277324) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108012517094375590) (lf 137999850209318) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1116987274916986924) (lf 111060741341206) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991671687872523) (lf 13556596762) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 9150593952646429409308) (lf 12148121765) (lf 12148121765)) (node (lf 7822338331541218279556) (lf 981901273039814740) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 60480320978986) (lf 16845766704) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 42334217707533) (lf 1008922874092453972) (lf 101166479114282) (lf 42334217707533)) (node (lf 97318390292621) (lf 9150422829054728552500) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167988804) (lf 1035951066711900256) (lf 5167988804) (lf 5167988804)) (node (lf 2007221) (lf 5534653800828964536328) (lf 2007221) (lf 2007221))) (node (node (lf 945853788350218387) (lf 1026906483658555416) (lf 118760409858116) (lf 945853788350218387)) (node (lf 12148170899) (lf 9150485882748046737466) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 1130485979774369812) (lf 1777753) (lf 1777753)) (node (lf 3162395) (lf 972852293282758664) (lf 3162395) (lf 3162395))) (node (node (lf 2214846487) (lf 1080983764853276696) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405487) (lf 918844282260521032) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025179297) (lf 1130500274231050272) (lf 123710025179297) (lf 123710025179297)) (node (lf 119856096296984) (lf 7010501419716539875348) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 7158066364012550996100) (lf 1116994970222805003) (lf 7969849211738563002400) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 7084387488397454164012) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007486189767) (lf 9150593983432754987092) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449960527) (lf 16845832296) (lf 7449960527) (lf 7449960527))) (node (node (lf 7527046280383705464964) (lf 136347495612427) (lf 1071957878195994672) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 8486421107193269551156) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1130480481410842632) (lf 6375989319) (lf 6375989319)) (node (lf 8121024600) (lf 82472499068936) (lf 8121024600) (lf 8121024600))) (node (node (lf 954848892909928580) (lf 1035926877187244056) (lf 15972810856) (lf 954848892909928580)) (node (lf 1098979476296319124) (lf 8265123232001670463546) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426865689) (lf 1103490770289606676) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309863) (lf 855760899175301132) (lf 3309863) (lf 3309863))) (node (node (lf 35736342732825) (lf 6641602571436743295004) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691323553) (lf 8265123239698251857992) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 1130496975964553252) (lf 1876069) (lf 1876069)) (node (lf 837755301926486044) (lf 107762072190996) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 11074117765) (lf 954873081225707592) (lf 1071957877390688292) (lf 11074117765)) (node (lf 828759099600830600) (lf 918828889097732140) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57730333745161) (lf 1117012562409111638) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584153648) (lf 1130525565414785092) (lf 7584153648) (lf 7584153648))) (node (node (lf 1302663) (lf 1117015861950873696) (lf 999906881764573252) (lf 1302663)) (node (lf 1450033) (lf 98963160743988) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 1103492968507588616) (lf 6107586579) (lf 6107586579)) (node (lf 7919616062) (lf 6494019600652427411464) (lf 7919616062) (lf 7919616062))) (node (node (lf 18143619751945) (lf 105560230330392) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107986675349635222) (lf 8265042170506912530496) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 50033349713947) (lf 1103473178237517846) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211591) (lf 12349177868) (lf 3211591) (lf 3211591))) (node (node (lf 123708011454609) (lf 7084387479601361141788) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235326147) (lf 1117002666804592712) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 1130500274633703462) (lf 61029942616103) (lf 61029942616103)) (node (lf 864785695783780396) (lf 7453250300183650320406) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 79791760533807327459983364) (lf 981896878013235276) (lf 101166210678822) (lf 79791760533807327459983364)) (node (lf 102816082649251) (lf 981879283881033772) (lf 102816082649251) (lf 102816082649251)) (node (lf 58829979607107) (lf 8412724223781565628506) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007251) (lf 134703731245130) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 1080990361923141643) (lf 15973417070) (lf 11879456909)) (node (lf 12953460909) (lf 8855473082258443518004) (lf 12953460909) (lf 12953460909)) (node (lf 117112149942421) (lf 1130493675819008012) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178765) (lf 7969849198544423469064) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236565) (lf 1026937269984591896) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 9150566950839874437184) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087639) (lf 1130534358420930582) (lf 6376087639) (lf 6376087639)) (node (lf 3252619) (lf 765693303332225044) (lf 3252619) (lf 3252619))) (node (node (lf 11476983971) (lf 8412670146501176623132) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 8855419052257054507084) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500755045) (lf 1130500274902138922) (lf 66527500755045) (lf 66527500755045)) (node (lf 918833289358835764) (lf 8191327228716233981974) (lf 918833289358835764) (lf 918833289358835764))))) (node (node (node (node (lf 1335429) (lf 900822189384204346) (lf 7010501426313609642016) (lf 1335429)) (node (lf 15369412773) (lf 1035913683316555804) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172896167501956) (lf 116555346788436) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175177933) (lf 138001461477438) (lf 16175177933) (lf 16175177933))) (node (node (lf 81000833945388945089052676) (lf 1117009264881107028) (lf 7305793452179133595690) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 7527172400960118521908) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 1117015860944126048) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147479) (lf 7453115184498247565320) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190542357) (lf 918828887084204056) (lf 8781560015069509140550) (lf 46731190542357)) (node (lf 12550824099) (lf 8043735281518988918842) (lf 12550824099) (lf 12550824099)) (node (lf 48934106603545) (lf 1103472078591655956) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293467) (lf 6272559594774731063308) (lf 3293467) (lf 3293467))) (node (node (lf 6375596059) (lf 1080987063388209176) (lf 6375596059) (lf 6375596059)) (node (lf 12819325103) (lf 8265096218100487585864) (lf 12819325103) (lf 12819325103)) (node (lf 123709958062240) (lf 1103489671583268896) (lf 123709958062240) (lf 123709958062240)) (node (lf 125353386082328) (lf 7453250299084138692628) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 2483101701) (lf 954868683447631936) (lf 8191327234213792120864) (lf 2483101701)) (node (lf 1892519) (lf 864785693569187884) (lf 1892519) (lf 1892519)) (node (lf 1035941177416278150) (lf 9150611997831264501844) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132507192058031) (lf 1130512370872401982) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 385041) (lf 1035947770391609434) (lf 8781541988576371720240) (lf 385041)) (node (lf 7449468967) (lf 954862082821095476) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 137997836304392) (lf 14966972619) (lf 14966972619)) (node (lf 136905573990584) (lf 909801896485797896) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1237015) (lf 954865381221548056) (lf 1071978764487688286) (lf 1237015)) (node (lf 12819308723) (lf 9150566947541339553850) (lf 12819308723) (lf 12819308723)) (node (lf 66526426767385) (lf 16442884116) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260715) (lf 6272613637970259607564) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293657) (lf 8043555121041219354652) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115624206496) (lf 8855419050058031251528) (lf 106115624206496) (lf 106115624206496)) (node (lf 57181383442468) (lf 1130507971080994852) (lf 57181383442468) (lf 57181383442468)) (node (lf 85771235803164) (lf 7969903248337021779988) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 13221798021) (lf 981894678989979720) (lf 118758262374436) (lf 13221798021)) (node (lf 101166882275464) (lf 8043735273822407524396) (lf 101166882275464) (lf 101166882275464)) (node (lf 119310502125705) (lf 1080987063388209238) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175186096) (lf 16443293766) (lf 16175186096) (lf 16175186096))) (node (node (lf 1695903) (lf 1035953267949748324) (lf 972886383511928902) (lf 1695903)) (node (lf 62126769446957) (lf 8412697181293080428596) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569923) (lf 1103500665089097736) (lf 14698569923) (lf 14698569923)) (node (lf 3219847) (lf 8781415865796572561416) (lf 3219847) (lf 3219847))) (node (node (lf 396334361072549908) (lf 1008916274136809496) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 1515701) (lf 954868679890862144) (lf 1515701) (lf 1515701)) (node (lf 50033282596890) (lf 134702523662358) (lf 50033282596890) (lf 50033282596890)) (node (lf 3342663) (lf 1071957875780075532) (lf 3342663) (lf 3342663))) (node (node (lf 1008911880453079184) (lf 8043645193033766928412) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161633475) (lf 8486457149184428113996) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 1103490771497566246) (lf 61029808136231) (lf 61029808136231)) (node (lf 981879286095626284) (lf 972878684648833046) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 13490004101) (lf 1035940073810214988) (lf 7453376409769309945894) (lf 13490004101)) (node (lf 837764100167843978) (lf 9150593961442522431532) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99740291233317385788735498) (lf 9150593986731289870426) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023635) (lf 16846094424) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 131948912394247) (lf 122058139566174) (lf 1204243)) (node (lf 12953460881) (lf 9150666023434607001652) (lf 12953460881) (lf 12953460881)) (node (lf 9002984002601856041108) (lf 1103478675124649996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162383) (lf 7453376393276635529224) (lf 3162383) (lf 3162383))) (node (node (lf 17594132414484) (lf 1117009263874179096) (lf 17594132414484) (lf 17594132414484)) (node (lf 32438948806682) (lf 8486529200181396406336) (lf 32438948806682) (lf 32438948806682)) (node (lf 123710025195679) (lf 138000118136858) (lf 123710025195679) (lf 123710025195679)) (node (lf 94567328481304) (lf 9932324884) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 1351717) (lf 9150539909450900865052) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 1008918473831350348) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755017) (lf 1130512369530224682) (lf 66527500755017) (lf 66527500755017)) (node (lf 981883684142137396) (lf 855771894291628058) (lf 981883684142137396) (lf 981883684142137396))))) (node (node (node (node (lf 1335431) (lf 981886982677020730) (lf 7010528447911373914144) (lf 1335431)) (node (lf 125905692565637) (lf 1116978477548781596) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687883331) (lf 8486484175180238897236) (lf 56630687883331) (lf 56630687883331)) (node (lf 15906480301) (lf 134703731900490) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479126669) (lf 123154631229526) (lf 8781541985277836836906) (lf 112710479126669)) (node (lf 1062946280693907596) (lf 8265042163909842763828) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 112713499443340) (lf 9150621013826612281444) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712130791) (lf 7453151213295266594824) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339626131) (lf 1035922479140667416) (lf 8191327255104513048646) (lf 99516339626131)) (node (lf 3557179428) (lf 9150539925943575281722) (lf 3557179428) (lf 3557179428)) (node (lf 66526426882121) (lf 1130496974890811412) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277089) (lf 81373255860236) (lf 3277089) (lf 3277089))) (node (node (lf 12819112095) (lf 1080989262411497496) (lf 12819112095) (lf 12819112095)) (node (lf 35738356162593) (lf 9150539933640156676168) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 16442982432) (lf 7181475939) (lf 7181475939)) (node (lf 9329000472) (lf 855785094202769428) (lf 9329000472) (lf 9329000472)))) (node (node (node (lf 4630618117) (lf 1035933476740448320) (lf 7305676355290286866468) (lf 4630618117)) (node (lf 11208532105) (lf 8043681230626878980140) (lf 11208532105) (lf 11208532105)) (node (lf 57729259987013) (lf 1080980466318524500) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957436039342) (lf 1130525565012131902) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1187979) (lf 1117012562409111559) (lf 130853695766576) (lf 1187979)) (node (lf 12819243183) (lf 8486457135990288580660) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 1103473177297993736) (lf 16040845519) (lf 16040845519)) (node (lf 2007277) (lf 87970057289736) (lf 2007277) (lf 2007277))) (node (node (lf 10671546515) (lf 1035930175722176536) (lf 10671546515) (lf 10671546515)) (node (lf 12416508055) (lf 1035930175990972474) (lf 12416508055) (lf 12416508055)) (node (lf 136904298930377) (lf 134700107366420) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244337) (lf 8191075021639542636556) (lf 3244337) (lf 3244337))) (node (node (lf 87046201075363972919787536) (lf 9150359765465805717532) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4765294659) (lf 8486529204579442917448) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 1130514568150859812) (lf 130307497435301) (lf 130307497435301)) (node (lf 1035913685531148316) (lf 909809593067192342) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 319495) (lf 1035937874518523976) (lf 7231889380094826070054) (lf 319495)) (node (lf 58826892337187) (lf 954857686116761644) (lf 58826892337187) (lf 58826892337187)) (node (lf 110514207752328) (lf 1080989262411497558) (lf 110514207752328) (lf 110514207752328)) (node (lf 974899) (lf 1130525565549002822) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 1080989262411497483) (lf 13557497930) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 8412724202890844700724) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972369429) (lf 137997836943368) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293443) (lf 12349145096) (lf 3293443) (lf 3293443))) (node (node (lf 50031738724379) (lf 1080973869248479256) (lf 50031738724379) (lf 50031738724379)) (node (lf 2039993) (lf 981890277923536960) (lf 2039993) (lf 2039993)) (node (lf 137453652033738) (lf 1130511268676403222) (lf 137453652033738) (lf 137453652033738)) (node (lf 3293515) (lf 8191327223218675843084) (lf 3293515) (lf 3293515))) (node (node (lf 2885984291) (lf 7822320292945868685340) (lf 2885984291) (lf 2885984291)) (node (lf 46734412128323) (lf 981896874993303628) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407143297191) (lf 16845684774) (lf 131407143297191) (lf 131407143297191)) (node (lf 94565113888779) (lf 107762206408726) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 106507) (lf 1080976070084001868) (lf 8191327237512327004198) (lf 106507)) (node (lf 26941055131661) (lf 1035922479409578028) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416439491) (lf 1035947768177016922) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056371) (lf 16443621486) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 136348770959466) (lf 111063425695806) (lf 1812127763)) (node (lf 1466419) (lf 9150449853951027707962) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1130512367516958732) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293455) (lf 8781541966586139164680) (lf 3293455) (lf 3293455))) (node (node (lf 88521223348365) (lf 126450683002904) (lf 88521223348365) (lf 88521223348365)) (node (lf 137451705688234) (lf 8855473088855513284672) (lf 137451705688234) (lf 137451705688234)) (node (lf 1008928926708908190) (lf 138002265882650) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 105562444922904) (lf 828750302298767380) (lf 105562444922904) (lf 105562444922904))) (node (node (lf 10773132750418740527108) (lf 1080949679992782876) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377215173) (lf 1026932872340865100) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642313) (lf 1130525563669954602) (lf 66528037642313) (lf 66528037642313)) (node (lf 1026919680415924276) (lf 1071950177184858138) (lf 1026919680415924276) (lf 1026919680415924276)))))) (node (node (node (node (node (lf 286739) (lf 1080962874132037643) (lf 122058139484186) (lf 286739)) (node (lf 99517413499043) (lf 9150566931048665137180) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311429) (lf 9150621000632472748108) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 1130512369932877872) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1400971) (lf 981901276059746388) (lf 909828291207708714) (lf 1400971)) (node (lf 24741830492172) (lf 9150666019036560490540) (lf 24741830492172) (lf 24741830492172)) (node (lf 981897982089117834) (lf 9150666044325327929434) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040053) (lf 138003608305758) (lf 2040053) (lf 2040053))) (node (node (lf 14161191059) (lf 918820090991050776) (lf 891820485338775620) (lf 14161191059)) (node (lf 1482931) (lf 8412616119798322495546) (lf 1482931) (lf 1482931)) (node (lf 4353854988144777773126) (lf 134699570495500) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3227927) (lf 122054918258696) (lf 3227927) (lf 3227927))) (node (node (lf 87971467526284) (lf 1026940568519524376) (lf 87971467526284) (lf 87971467526284)) (node (lf 4362592287) (lf 918844280918343752) (lf 4362592287) (lf 4362592287)) (node (lf 53332622901280) (lf 1130493677161185312) (lf 53332622901280) (lf 53332622901280)) (node (lf 116557561364504) (lf 8781370836397368541204) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 1335443) (lf 1080966174479351866) (lf 101165808025632) (lf 1335443)) (node (lf 10847144907794593103878) (lf 8412526040109193527340) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768159698950) (lf 8486511196778003169364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211047) (lf 138003206307928) (lf 7584211047) (lf 7584211047))) (node (node (lf 112711552966797) (lf 131950724382806) (lf 1071950177185366058) (lf 112711552966797)) (node (lf 3288719399) (lf 9150485879449511854132) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 1117019159479009382) (lf 5302214727) (lf 5302214727)) (node (lf 66528373178456) (lf 828744803935240200) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 117110136348821) (lf 98961818288152) (lf 14496366680) (lf 117110136348821)) (node (lf 99517816152213) (lf 102261695627322) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332377) (lf 1130507970007253012) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211559) (lf 738667307118837772) (lf 3211559) (lf 3211559))) (node (node (lf 999903581619609750) (lf 131948912394264) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4362469408) (lf 109958277021768) (lf 4362469408) (lf 4362469408)) (node (lf 15504007363) (lf 1130534359092019232) (lf 15504007363) (lf 15504007363)) (node (lf 136348770959384) (lf 999900282278887444) (lf 136348770959384) (lf 136348770959384)))) (node (node (node (lf 11074084997) (lf 1116998270033264704) (lf 972878685588357156) (lf 11074084997)) (node (lf 11879620745) (lf 8043699245025388494892) (lf 11879620745) (lf 11879620745)) (node (lf 57730333745221) (lf 1035947767908483158) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584202856) (lf 16845930564) (lf 7584202856) (lf 7584202856))) (node (node (lf 1302667) (lf 123154362876000) (lf 104465953521726) (lf 1302667)) (node (lf 16040452263) (lf 1008905279020646452) (lf 16040452263) (lf 16040452263)) (node (lf 5704933443) (lf 138001058430984) (lf 5704933443) (lf 5704933443)) (node (lf 7449862207) (lf 6272640657369000624136) (lf 7449862207) (lf 7449862207))) (node (node (lf 18143619768329) (lf 105558888153112) (lf 18143619768329) (lf 18143619768329)) (node (lf 855785096216887446) (lf 9150666026733141884986) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1117015867454554312) (lf 1130491477466808342) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3309887) (lf 8781415867995595816972) (lf 3309887) (lf 3309887))) (node (node (lf 106113677893777) (lf 810733701947621404) (lf 106113677893777) (lf 106113677893777)) (node (lf 13356277955) (lf 8855473093253559795784) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820014244) (lf 137999715991588) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 1116978478823964700) (lf 828753600967917590) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1630343) (lf 1117002667811340360) (lf 12349390886) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 94565114232876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033081294923) (lf 131948912394326) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023669) (lf 16443326538) (lf 2023669) (lf 2023669))) (node (node (lf 3288604689) (lf 126450951569419) (lf 14497022040) (lf 3288604689)) (node (lf 132503030849709) (lf 1026919678201331764) (lf 132503030849709) (lf 132503030849709)) (node (lf 48384216432660) (lf 137998104739852) (lf 48384216432660) (lf 48384216432660)) (node (lf 3227913) (lf 7305766411889671651336) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897477251082) (lf 116554004594712) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 8486484164185122619456) (lf 1531963) (lf 1531963)) (node (lf 6510338139) (lf 1130525562327777302) (lf 6510338139) (lf 6510338139)) (node (lf 3244399) (lf 8191029990041315360788) (lf 3244399) (lf 3244399))) (node (node (lf 11476967587) (lf 918820093004709916) (lf 11476967587) (lf 11476967587)) (node (lf 55530505150469) (lf 1080976068271849548) (lf 55530505150469) (lf 55530505150469)) (node (lf 1108016365720617126) (lf 1103512761730449446) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 837768496066019380) (lf 7969903249436533407766) (lf 837768496066019380) (lf 837768496066019380))))) (node (node (node (node (lf 1106053) (lf 1116991672963498036) (lf 111057654333466) (lf 1106053)) (node (lf 11611185285) (lf 1026906484061798428) (lf 11611185285) (lf 11611185285)) (node (lf 8412634141899923931268) (lf 1008922871206690900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 60480320782378) (lf 1130525564072607792) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 42333143932933) (lf 1026937272601968724) (lf 1071957877793341482) (lf 42333143932933)) (node (lf 95119232770189) (lf 8043645206227906461748) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167988748) (lf 8855473106447699329120) (lf 5167988748) (lf 5167988748)) (node (lf 2023543) (lf 6051162634893771505672) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 85769020735512) (lf 13154189380) (lf 1220629)) (node (lf 1532083) (lf 8043699252721969889338) (lf 1532083) (lf 1532083)) (node (lf 53332287348821) (lf 137998641610772) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195163) (lf 999873891047030792) (lf 3195163) (lf 3195163))) (node (node (lf 6375612447) (lf 1117012562409111576) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405471) (lf 8855355999663247949896) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101313240) (lf 134702523744288) (lf 15101313240) (lf 15101313240)) (node (lf 123154362794008) (lf 7453223277486374420500) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 1089541) (lf 1116994971498381370) (lf 108862389141536) (lf 1089541)) (node (lf 1368227) (lf 8043618180232095678508) (lf 1368227) (lf 1368227)) (node (lf 927851487757353094) (lf 8486529211176512684116) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7449960495) (lf 134706147819630) (lf 7449960495) (lf 7449960495))) (node (node (lf 7527046286980976582794) (lf 136348770959446) (lf 7453340386469849055280) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 918833287144243252) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1103463281693196296) (lf 7449731143) (lf 7449731143)) (node (lf 136905708437720) (lf 7969669054559328321544) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 954862087519248530) (lf 98963160465432) (lf 999917871512141912) (lf 954862087519248530)) (node (lf 9002839869819446395028) (lf 8486484160886587736122) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769417) (lf 1130512368053829652) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162411) (lf 909804095509053452) (lf 3162411) (lf 3162411))) (node (node (lf 53328528777241) (lf 7527046286976412385308) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288670369) (lf 8412697192288196706376) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139264549) (lf 1103478676735262756) (lf 57731139264549) (lf 57731139264549)) (node (lf 900805696709787676) (lf 108861583835156) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 13221601413) (lf 954873081494143048) (lf 7453340379872779288612) (lf 13221601413)) (node (lf 101166882275492) (lf 8855355984270085161004) (lf 101166882275492) (lf 101166882275492)) (node (lf 468422744657674308) (lf 1026943867054456918) (lf 468422744657674308) (lf 468422744657674308)) (node (lf 16175186156) (lf 134703328591940) (lf 16175186156) (lf 16175186156))) (node (node (lf 1433735) (lf 1117015860944044043) (lf 107764488405060) (lf 1433735)) (node (lf 62125695688749) (lf 1080962874132316212) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698586323) (lf 1130514566271811592) (lf 14698586323) (lf 14698586323)) (node (lf 7382745150) (lf 828755799051681800) (lf 7382745150) (lf 7382745150))) (node (node (lf 48930482233365) (lf 1116998268757737496) (lf 48930482233365) (lf 48930482233365)) (node (lf 1107989974287171734) (lf 9150485886046581620800) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 51683154083914) (lf 1130494776001740822) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227975) (lf 972878683977744396) (lf 3227975) (lf 3227975))) (node (node (lf 864779649745649808) (lf 8043618171436002656284) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13624729795) (lf 9150666034429723279432) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 138001058676774) (lf 57731273252903) (lf 57731273252903)) (node (lf 900814492802809900) (lf 8781442895090918227990) (lf 900814492802809900) (lf 900814492802809900)))) (node (node (node (lf 9740205138888510980100) (lf 981896878281670732) (lf 1071957877524906022) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 8855419034664868462636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99739700883462732043010058) (lf 8486511200076538052698) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 138002266128458) (lf 2007219) (lf 2007219))) (node (node (lf 10805715081) (lf 1080990363735162982) (lf 999917876880851032) (lf 10805715081)) (node (lf 16174686381) (lf 9150620987438333214772) (lf 16174686381) (lf 16174686381)) (node (lf 119311307415701) (lf 1130494775330652172) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195149) (lf 107761266884616) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236557) (lf 1035944469373550616) (lf 18143888236557) (lf 18143888236557)) (node (lf 32439015923739) (lf 8412724209487914467392) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376054863) (lf 137999446966298) (lf 6376054863) (lf 6376054863)) (node (lf 3187075) (lf 101165002080276) (lf 3187075) (lf 3187075))) (node (node (lf 12013887651) (lf 8486457122796149047324) (lf 12013887651) (lf 12013887651)) (node (lf 125907571876035) (lf 9150566957436944203852) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498697) (lf 138001058709546) (lf 57731273498697) (lf 57731273498697)) (node (lf 954862086109429812) (lf 738678302235164698) (lf 954862086109429812) (lf 954862086109429812))))) (node (node (node (node (lf 1597573) (lf 918836587893719098) (lf 7453223284083444187168) (lf 1597573)) (node (lf 15369281669) (lf 8855473069064303984668) (lf 15369281669) (lf 15369281669)) (node (lf 1630279) (lf 1080980466318360660) (lf 1630279) (lf 1630279)) (node (lf 16175177901) (lf 134703329247300) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000834017446539126980612) (lf 1117009265149542484) (lf 7969876238833885413418) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 7822320306140008218676) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 9150666047623862812768) (lf 130305886871693) (lf 130305886871693)) (node (lf 974951) (lf 76974940848136) (lf 974951) (lf 974951))) (node (node (lf 46732801155093) (lf 954857684640038936) (lf 118760544075846) (lf 46732801155093)) (node (lf 12550824083) (lf 8265096210403906191418) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 1130493676355878932) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178785) (lf 828743704692031500) (lf 3178785) (lf 3178785))) (node (node (lf 4228112407) (lf 1117015860944044056) (lf 4228112407) (lf 4228112407)) (node (lf 12819325087) (lf 8412670170690432434248) (lf 12819325087) (lf 12819325087)) (node (lf 15101264032) (lf 1130511269347491872) (lf 15101264032) (lf 15101264032)) (node (lf 125353654517784) (lf 8781415872393642328084) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 4630585349) (lf 105562176667712) (lf 999887085186564128) (lf 4630585349)) (node (lf 15503515811) (lf 9150449846254446313516) (lf 15503515811) (lf 15503515811)) (node (lf 1035941177349128326) (lf 1035944469642133588) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957436235982) (lf 1130514569895690302) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 647185) (lf 119853881704455) (lf 111062486171696) (lf 647185)) (node (lf 7449600047) (lf 8043735278220454035508) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 1103469878763061256) (lf 16040714443) (lf 16040714443)) (node (lf 2056411) (lf 9127018504) (lf 2056411) (lf 2056411))) (node (node (lf 10256524826167014998022) (lf 102260353220632) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819308711) (lf 9150593969139103825978) (lf 12819308711) (lf 12819308711)) (node (lf 123709622493385) (lf 16845537300) (lf 123709622493385) (lf 123709622493385)) (node (lf 3309867) (lf 828750301761896460) (lf 3309867) (lf 3309867))) (node (node (lf 87045020344130017658339344) (lf 8412490002516081475612) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 869299194036617376) (lf 9150566955237920948296) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 55531914428452) (lf 1103489671851704356) (lf 55531914428452) (lf 55531914428452)) (node (lf 981870490002604060) (lf 9932963860) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 7231862348606289805445) (lf 981894679258415176) (lf 122056797306916) (lf 7231862348606289805445)) (node (lf 101166882259080) (lf 8265096202707324796972) (lf 101166882259080) (lf 101166882259080)) (node (lf 119310502109321) (lf 1117015860944044118) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175169712) (lf 16845946950) (lf 16175169712) (lf 16175169712))) (node (node (lf 1695919) (lf 125351439925259) (lf 999907981276201030) (lf 1695919)) (node (lf 62125695672337) (lf 981883681927544884) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 1130522262853320712) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 8781442887394336833544) (lf 3227907) (lf 3227907))) (node (node (lf 396334361072533512) (lf 1026930672914726936) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 16711622837) (lf 8043735284817523802176) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066955) (lf 138001058545686) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195211) (lf 7453340366678639755276) (lf 3195211) (lf 3195211))) (node (node (lf 1008911880453062800) (lf 8412580074508629049372) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15235375299) (lf 954875278302806092) (lf 15235375299) (lf 15235375299)) (node (lf 4353927054535982596166) (lf 1130512369261789222) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 1008900883859898412) (lf 999900282413105174) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 13490069641) (lf 112157300195339) (lf 108862791794726) (lf 13490069641)) (node (lf 837765199679471754) (lf 8486529189186280128556) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113813212455107) (lf 1026940568922259546) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023603) (lf 16846143582) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 131950724382826) (lf 1071978769453793374) (lf 1543675923)) (node (lf 16174817457) (lf 8043645209526441345082) (lf 16174817457) (lf 16174817457)) (node (lf 1098995421161226388) (lf 1130500272888872972) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211535) (lf 108860778528776) (lf 3211535) (lf 3211535))) (node (node (lf 17594132414476) (lf 119852807929880) (lf 17594132414476) (lf 17594132414476)) (node (lf 105015911276715) (lf 1026926275271098432) (lf 105015911276715) (lf 105015911276715)) (node (lf 123160269373646) (lf 138000520839194) (lf 123160269373646) (lf 123160269373646)) (node (lf 98965375057944) (lf 1071938082556821524) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 55528894275619) (lf 1008892084881113116) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747322053) (lf 8855446073854818779212) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642341) (lf 1103492970789290026) (lf 66528037642341) (lf 66528037642341)) (node (lf 1008905281637974068) (lf 909815090625380378) (lf 1008905281637974068) (lf 1008905281637974068))))) (node (node (node (node (lf 1597575) (lf 1026922978950807610) (lf 7453250305681208459296) (lf 1597575)) (node (lf 125906229436549) (lf 9150666010240467468316) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687948871) (lf 981901274113589332) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080994217999302828) (lf 138002266783818) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 112711552868493) (lf 125353386082390) (lf 111062083518506) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 8412616116499787612212) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129756131049612) (lf 1080989262411546724) (lf 129756131049612) (lf 129756131049612)) (node (lf 2040055) (lf 81372987424776) (lf 2040055) (lf 2040055))) (node (node (lf 117108525670547) (lf 94565113888792) (lf 972886378143219782) (lf 117108525670547)) (node (lf 3557179412) (lf 981886979388653626) (lf 3557179412) (lf 3557179412)) (node (lf 48934106505241) (lf 1103478675661520916) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293473) (lf 8781316788803793485836) (lf 3293473) (lf 3293473))) (node (node (lf 14966595743) (lf 1117018059967332376) (lf 14966595743) (lf 14966595743)) (node (lf 4362584112) (lf 981894675970048072) (lf 4362584112) (lf 4362584112)) (node (lf 7181492323) (lf 16845635616) (lf 7181492323) (lf 7181492323)) (node (lf 131950455947288) (lf 891813891221798932) (lf 131950455947288) (lf 131950455947288)))) (node (node (node (lf 4630683653) (lf 105562445267008) (lf 7453250307880231714852) (lf 4630683653)) (node (lf 12416589991) (lf 8855337969871575646252) (lf 12416589991) (lf 12416589991)) (node (lf 40136939708425) (lf 1117009263874359380) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080995317645164718) (lf 1130534361105285182) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187975) (lf 1117012563415990362) (lf 8191327243009885143088) (lf 1187975)) (node (lf 16040468655) (lf 954862084163272756) (lf 16040468655) (lf 16040468655)) (node (lf 1071978770998051014) (lf 1130494775062216712) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16779215084) (lf 7969714090555602108424) (lf 16779215084) (lf 16779215084))) (node (node (lf 86871553228934) (lf 102261695397912) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819259559) (lf 8855473085556978401338) (lf 12819259559) (lf 12819259559)) (node (lf 123159866671304) (lf 137998642249748) (lf 123159866671304) (lf 123159866671304)) (node (lf 3309873) (lf 7453223273088327909388) (lf 3309873) (lf 3309873))) (node (node (lf 87046201075363972785569808) (lf 7379508363183486566428) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 5033730115) (lf 1026930673317609544) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820260036) (lf 16443015204) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 85771235967004) (lf 828750302432985110) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 581639) (lf 1035937874786959432) (lf 7453250308979743342630) (lf 581639)) (node (lf 58827831877675) (lf 9150539918246993887276) (lf 58827831877675) (lf 58827831877675)) (node (lf 972888033719779464) (lf 1117018059967332438) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 811091) (lf 134703462809670) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 1080989264223535204) (lf 972888582535184458) (lf 2214731789)) (node (lf 91882494649641645491191824) (lf 1008905279691817012) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48933972254741) (lf 1130534357481406472) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 972878683709308936) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 1117002666804314136) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526453) (lf 1008911876090413120) (lf 12953526453) (lf 12953526453)) (node (lf 1126021967331868874) (lf 1130512368188047382) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3318163) (lf 999876090070286348) (lf 3318163) (lf 3318163))) (node (node (lf 2886000675) (lf 8412616103305648078876) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 1008918473160179788) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720846534) (lf 1130522264866586662) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 94567328989228) (lf 7453376400973216923670) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 221195) (lf 1117004866834595916) (lf 828759099868315690) (lf 221195)) (node (lf 24741897609229) (lf 8855473077860397006892) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 8855473103149164445786) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 16846274670) (lf 1859795) (lf 1859795))) (node (node (lf 3422773267) (lf 1117024658043895920) (lf 118760007204926) (lf 3422773267)) (node (lf 3959857203) (lf 7822320309438543102010) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1130514566540247052) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 111059801817096) (lf 3326223) (lf 3326223))) (node (node (lf 87971467526284) (lf 7114244120) (lf 87971467526284) (lf 87971467526284)) (node (lf 137451504287914) (lf 9150620994035402981440) (lf 137451504287914) (lf 137451504287914)) (node (lf 123160269275294) (lf 2056218) (lf 123160269275294) (lf 123160269275294)) (node (lf 109960223064088) (lf 7010483405318030360596) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 10773348923200854310916) (lf 1116978477548617756) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111478853765) (lf 8855464088253328293964) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282196222757368004680) (lf 134701583761450) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 1035926879670681652) (lf 909823886718533658) (lf 1035926879670681652) (lf 1035926879670681652)))))))
set_option maxRecDepth 524288 in
private def p38141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16e450a83e1014e300a93ecdd9199e49940729188a4f748dc33886790bd239fc35d865314f949e69129271246e19c433c85e91c1a39fc35d865314fa09f46814a7d94fa189453f5271a46e49e46fd86b9010e0b0c1399271244949e605980630d7237ec04382c304e609dc912801501d201e2931c0e105020b72922c085008602a250bc6b90c4a2cf23aac6b90d6e31fc59f815d142d1d4e0318079008601140c240b38166489490187531bf51d2e01886df00de089c371800b0da21d2c2114753834202cc21c92371cfe383493180e11a0502ce21c92370342383473f80b324f248fc93146ff895612bc729415f8db2057c93b46e18eaa02ec37086fe8dbf1c9439686d10dbe1b8c3a99244a4f348dc9388dfaa4ef1be405d5271810a1ae41618273051e0ce4126526d81761bd437c86d10db21b8c3a79245a48a01ba059d237034239fc70680b324da49c293ac0bb08461be4939c76d0e9d499e0d086b907320e6c17087390da21bd439280bb0456499a938c0850d720ce41278def05860a3c139526f8672093a936c43924c549ae396875f0ea5498e04092690556498c6ee92650e521b6437c8e571afe39dc2578195017549a602e805f1bad498e1559262a4cf057c6b952638d6e377472b9265095e49a2059c0e9010a10e491b81a11cfe383415586b7016602dc93192671bba395c93292698e5a1b7c3a984230782488473452678342018c6fd8ddd1cae0b0c06c84b5045639a439683c10dbe1d4c21152638166010c04282ab0d72499c93492631bf63774161822703b209da934c0850d7237f4161827306720a3c1275267a4ce0ce4714526781660aac93192650672373a932c1df044d498e07380b701661cb436f875324c60ce470d52638872108c21283bd09f6367c72391631ce949860be81cea4bf097c59f525d8cfa19c41a6525b8d6e12ac2578e092326381a92cc0d9004204fa92bc103027d495630383c10a9611d2929c6b70b012a0e3228e7a94ff29fc3158a82a4a3464c72e524f80d6000409b42df85be02ea926c6ef0ee21cea925c76d0e0d2df65c0862b16f94926383876d0df1491e0a380fd0df645e409b42df8dfa0b7c39fc6df0e7d49160028422a487181c6b0524180fe02046ba523f81ca334a91ecd750322354a91dc08502fa47b291cc76f0e09345e042816b02da02a40258d16a423016c90851f180b600d4071814700d602ec8f886e2a46f0cdc711523581ce367a919c3371bdd36e63b48712997736e465d843f1b7548c615e86b905da0e62917c2a700ba47fe8ff80baa4134824392522d832204da915c2db230e0892914c76f0e49489e3b8870ea44b1aec35c829d0542021c161922383ce09da910c4b50b01487e3b7874aa43b1c3c90dc7710ded48660ce86b9057a0eb41cc52178e261da43ad52158e2e06e28ffd1ff0df9479635c91e4a3df47bc0b780851a11484e35c819d07560e62908c0fd01761bd437b86f90da21b5436c87170e1e1c1c0dc81650ac604e2907c7090ed21caa906c13700d6482e38292098ede1b8a903c7190e031dc438052058d321b2a901c6b923f3021c8fc520181ae16028b8c08922e147fe11286df0e5947f62ce860aa3f71cb405d86df0df947e61618272a3ef077c11251f585b647ce05d873923e31dbc37a51ef82d605b40b78d411a1247b602580a8a3d71adc25684a923d339948c98e70a3cf13bc09851e5818603c41dc8398a3c708d42f051e18ada29a28efc6970d95477610a9190a3b712e42c051d98d221aa28ebc6910d95475635c82c90c82474e06a8398a3a31aec8e7c2f70cad473634583f709e11abe343853b0d5d472e0d78586a393027425151c78d2617d435351c582ba05d28e1c6910d9946f634691bca383130c27151bf8d3e1ac6343835b0d6146f6183832ca37706941cc91b981ae15fa359c69f0d6546de34386b0a36b06d42c351b3836a0e828d8c4cb0aa146be0d983a08d671a1c1b286b2a35b1a1c35751ab8396165a8d4c6b906f60df418a8270a34f009c01485aaa34b02740e48182a34719e433586bea3430b0c137519f858209c28cec6190806126a8cdc68909e1466626184e0a32f004c014840c83d307a40f3837ea32b0dec1bf808703ce0b0c1385193811212cc1e78486a3231a341af832aa31f040c095518da31a463c2f585f7180d463e60585ed180946366008bff0be22fea8c5cf051e12110477b518985ba461e39291858ede1ce21bfc6b906fd460e25c81a30af1460606280d503a145fe033842ea2fb01840778078a2f71d448bcc7690e1145de184832aa2eb032c068802c83d707a40f58684a2e7019c259842ea2e312d4243516f81de45b60cd81cea2d7193c32b82bf22d312f406c5167820e13627dccfb91ece13fc7d851658ace16228b1c0ef00c2115c03c41d7820604b20e9c1d70182074a35ac53d0d69458634386b4a2bf0afc31f515d999e152c66c457b8d1a08542e345778af603542bb515b843e082c01651598cf6455e33686bea2ab11ac2a7515383da09ba8a8c46b0c1d453e33d866d229b187435f514b88d615528a4c695228f14843555145a28a30ac2898c54a28b14642928c16a2871344269802ca2831aac32e831ca27f0b54326513d8ac644ee265854e96932d2428c851d16992d265a4852f16bd44e65b28b730a2e2d3a89bc2d50505) (ReplayFast.packedGroup 6 0x37f236cc6b90db1329616482a700ba077c91784a50c8218f42e4864323124992602cb7b05921ae40c486d896f70b340594a7fa50e35140c58d4691cf239c93f8cf294fb1adc6fc91931be908b60ef85d5045923b63b6872891cf0a0413e8dac8ea71c6c3a5c76d0dcd1b5635b8ccf2326332a368c05d24f10b5e6ec91931bad04ee02d80bb249204ea059d2371bba02cc91b867d0ce20d3402e86d505ae02cc73f8e0d055648dc35d86790ce21b4412486510bc21d2c6b08ccf1cde19142e689a3028e366c90982c31bf21d4c93e474b849207d435c86b72326360c3a58a7d041a2a0c59f8aed0ecf0bfc18e474b8d6e464c6c188e7247e0aac3a58645142e097c700474b80ba23b44d187530c5a33046fa8d531c024a240a184451b1634743a5819d24260eac67980c324c11b4636a82d70166383491b8e7f0d7619e433886510bc21b446de8dc711ce19142e6829b1b5a1d4c53e46d18cf219a435d85c104a21d9c36888e7053629fc32286231c0209ec53e4a7f811229fc13d82811bea33cc70085d501d2010c64d80ad0b6212546f948e781121ae435b82c304ee00ac24380d50db30d641cc46d183b6017415586bb0ba239bc36c822714fa1914392829b0da20b0c39c88b705ba039c6cd476780c21adc8c98e6f0db219142e68a7f193648942d880e90086390c22980788db309e413d92031bf11b560598e7f1c1a48dc36a8d6b1a9d1b5691b8e0d05ae19c473f86b70cf21d9c8c985e90daa1aec3288c048dab48dc33886790d6e39fc70682d71bca02cc36c805b0ece464c2f480810556077c8fb87270daa1cc413186bb0ca24a3c94182d51cc2175465247678d7619e43388dd90ca217849418e6e8db339fc35c926f0db237e46ec8087058609dc45b839903b2366c0c481a501ce39ac6be84b100fe48ba36cc05b1cfe0aac35b86790ce2464c2f4925d0586372c6fa84af0baa2dec473822b247a1ca436c86f90ece02ec16c8630a4bb1adc8c980890d720e6406a81a5090e00ac13b925d1b9549be35c86b71ac2354c04482c304ee0e6401580d5090d379605992371bc949766fa8dfd0baa140c6304de586b249726d2c6b72326395a602c6b71bb237948c986451bae172c65245d381ce039465c42d79c1a48dc73f926f2502301430385d301ce0b5c1d58da485af174c9378c0503be39fc303805d0106383415586bb23ee1c9c36a873104c60b4c16b86511701174e73f8c050c0e4a14940926f0956020c70682ab246e4a2c0c68191251a36941d586bb0cf219c432885e1251e0b542e98ca4a51f2dec3138b7ca51b077c02e82630e621b5439391f69b4b1aec33c86710ca217849418da4a517077c917528980ba063405d86f90db21ca437a86d10dc6051c03580031c0217341134c05980a480c6fd4c05a50249bc02e8e7f0956020c0598e0d05561aec13c8c05053609247008cc10c8a039491e91f2980b4894042928524de39fc25580830166383491b86bb0d721adc33c8671058609dc45b81d9250e48bc0738d6f0ca217846d286450b9a31fc3aa8ca508d6029c6025287831a06446b75285a4de39fc25580830166383491b86b9250a354c04382c304ee22dc0ec8d4701ce35140c5922ea50b181c6b5c6bb0cf219c432885e11ad64a0e32285cd19494a0691b80b324b949fe13d8ceca2fb01148be526fa46e49bc6e75279806601aa937ce7f246e38341c0926f1b120eac35d86790ce219442f08de50c8a0e845be526f9cfe48dc70680b324de372c3038d4f00b612ac04182ab0d76039c0c686511bca19148f9827b1b52092465f8147134d49be6a7805b0956020c15586b9010e0b0c13982791ae6064445b8d8901ce47cc3228de4916f19f43389213069902ce91b88b7016517466ec85d51ca502ce05992370ba249bc93c8dd88ddf1dc437751f3a3e60b7293cd2371cfe1adc8c98dd70b963792937ce7f0166174435b85cd24de464c737526f9cfe360e2ea85cd1cc1174605992371cfe17446b985d38b9a360a2e8ce7f1bf6068405992370702174c303926f1bc2057c6eb85d10d99174e73f80b30702174c93c86cca4f7395c0af8e76a4f302cc73f8dfb0c0e49be35d86b70a96189c3288c829933013405440b3a46e02cc45b8dfa91eb02ec37c86d90e5208aa45bc6b9010e0b0c1398277040249ba059c1a10166057c73f8e0d055648dc45b8c990c0e499c6b988f51bc1499e040805d03be4994131872724bf1dc439848f59cfe48dc0598c990c0e1adc33c86710a96178463e48b78102057c35b9193055623d432282d7116e35f46ec8e6b032a017493284b123f522de35b86071cee499c02e925f116d499e2558e770102499c36c872924ca3792938c1cb0771499e37c80bb032a35fa47ac15f0556326425586070c621d9c36c872911ea378402e926491eb1aec32886b711ea320c932925f8a9635ca64cc6b71807464c734415f8972494a059ce7f1c1a48dc35d86790ce217a493880b302be19443a9415f85561adc50b82d704be31f404092691bba395c6bf9265095e057c39447538d72497c65240b39afe1aec938825924f60a6c0fa821124f20204059923724d219c433c85e91cfe38343298c031cd22a0c04282ab0d721adc3aa8ca518fe2cfc04d8753014e18b491f848301ae499a601c6b90d6e181c5e28b3d18fa329464c815d0c8a)) (q (ReplayFast.packedGroup 6 0x39942538e709cc338f40d18d589b031bd405d4d4f805e035406982350c8128b61ce836d145922de95b82a91be100be6ee8e611cee360406a80d3116e19042e4802f0336062406380590d6e1ae49608d6f01c6353c96282770056076424391fb010635f2962d2411aea077c8fd52c1805e066c6cf807f1b02035406988b70c8217240c480c700b21adc33c86710d72038c2f2841723264b040ec81df04ee29f425488f4a58347ec95dc4a91cd1493e35b84a9095a38dc8c98e349b03035406988b70c7a00bc0d080c70d72493c15982a7055a37c46c08e04a49f035406988b70c7a00bc0d080c70d72374415782a91b9637346c0c2ef04e522de01781a1116e339e67382b5056e3742673cde9056638fa45bce7f257600bc0d08e610d6e339c6f08e3d1b0222dc6fe836d249e12ac2579251a4a239aa927c8b71bfa077c6c0807f0312035406380590d6e02ec37b86f90ee21db4398874f04ce181c7359193090e39741dd83c90baa39369278e4c916f360403f818901aa034c06680c700b21adc35c8277005607640f384871b8639ac01a84ab23f602ec2e485d50dea39743b788b699cf4aec01781a12582339c3638dd099cf4b140d086c719cd4b16258818923ff016403f91fea58300bc0d086c71af522de37188b6a54b1b0495252b98d6e1ae495c8d92a57f181c59852bb805e066c95a52b99b360db4303854b166147ee8fd8226805f00bc6b252a587860f143324e618346069473052898d6e12ac25792a4a30b067c0d28d92805f04d433e8671005e0d4245bc431087201ba017c02f026a034c45b8d9e9b630e041a84d7384f20982385c0590e1535c61b6838899df03f403f82d702c5339e06980c70d7207640ef918480e3016403842d78d6e1c3c3b88719045306e42c18576805f051c07181350312016495d82291ae601fc93f87050e121dbc3b486e30df60b5c05d802f1b521c2e01a806a805f038c06080c700b201ac017803119de0a4c0548dcd051e339a16bc67d0ce20b5c95c4229828e038c0c492c31b6235dc1148d7125124afc6ba4229828e038c0c480d501a601640ed920d0e160ad43af8d850e5a08a26d8c189258636c40a380e300b249fc382876f0dc64b0467b803100d54b0e0a380e3054e4832960c059028e062493f87090ed21cac382876f0dc6038c06a80d32582483403582b5000600d496182298452172432052c39c064a246e452c1828e062407192bf855a483295ec6411c254aee6ee81a9030636c602c814703124aec93f87050ede1b8c38487690e56051c071818901aa034c02c920d00d60a9c15682b5000600d46d88229252e17243208e02a577051c071818901a6483415382ad1aee4a5c6ba52b99bc206941a845dd8c82177472b52b7855e0a9470252b581c6367a959c0d501a6129c2558e5d1d124ac62ee8640a55f181c73552ad80b200dc225806c85af1adc16b52ab856e380a65dc0d5018e016403486b71b7a464c2438dbb07760f242818cbb08414aa66e4823b1c61493e21f8422a41b0164385875f0e5a0894003800324191c2e02c86e90e16493a953c4b123d54a966cd91931b311d163b48744a54712a405d522381fa0644040836d02c649fc9258710a437003405d921b0da51cde3af87369b631ae46d88ded010e488a950c10325394a7e15f8640a5374a6c6c2528983ce4a2294ec063034604fa94dc36d1c054a662438e08a52b064c03f9294a52f021435c828d04e54a561c481630e8e1d7c38a52938dee02ea90ec36d017648740b15291857e193a946cded06da3812945c08724754a2635c8087051609d2943c753036d4a161d7834a9c8719e43388e42a5070db40b152818e961bc293fc0fd026d49f61b68260a4f3132c2b18550a4df0af41cc526581020982930c383073d497615c8276a4771ae491d524980b2038c0c681b7026e492c38d523d8ed21cd264cc7370ebe1bca149c08501da0a4c64c523b83da0b0413b52358e6e00343af86dca45f359c3638d6ca3db131429684e2a3cb18842f051e18dfa02ea8eac2ff063d47462438e36a3131aec689518584ee37c2397c72f230a0b6a8aec2ff06e939be1ac83b09cc319f433883509c8717842f284bb0c79385611c83489c031a642b486cc9bcb385411d823f1b6a09ec7024dc79b4a38da6d6ce37095638fa6c4c23b06a135ae6a383b89a9f12b42548da51af9351e075923a9a8b030407791e48e7b457465a46d9a3c229c2111d20304461b6416680b3059219f433886bb0d720d340d0839907361cf425d8d138cae18f239ed24119ce49a439e80db016e03846fd8d13019612dc25e923f1bba340c6bf8e771cd2395c8fb8043015a0f042a5872d09121d7c3ae846e9a2719e43388d0f8bca1902673c2a5054e372a39ed26905b61cf43b6872919ce47dc6e74ce7a4d2372c6fa822b0b9e380236cc2cd01660b2436c823523a218e236cc23523a9088e90182cd044602cc164921306721b6406a8189034a190431e92410c8608d435b86790ce2353c6e58d891bc2179402d82a501ce464c8f984a91bb10b5e25684a905ad33860749244994b030406391ec980b30146528ce102da339a652c17302de343a602cd131ade05c46744223980a2dec1649213240648d416482a70446017433c86710db203540d286410c7a190c2f29241082e32948f98a7d0952) (q (ReplayFast.packedGroup 6 0x32ec13c8ca519f638b424f4cbb805e4a2c920826104ca07746e48dc30c0e32ea68bc0d3005e0b7c1e2928b1afe19a411c80c10d76022c14f8d17038a193c17d4d17805e0f1494592411aee06246c2803123d6345c21c84431cea391c277853e9a2f00bc94592411aee062402c83c51b0a02ec37a876f0dc601ba676cdc71c0519a6017928b248235dc0c48059078a361405d86f90eda1c1c3348c059c9a380a334c669005e4a2c9208d77031201641e28d8501761bdc3b887310e1e0b7c1b68163000e098413c8cec8cd300bc94592411aee062402c83c51b0a02ec37b87710e621c3c06080c702d619a468b8c051a3a0db48f58169000e03e41308d2b04f2013c0544d1d9b1605b468e4d178cd205ac017928b248235dc0c48059078a361405d86f70ee21cc438782df0182031c92d836d1a2e05a46c380072492098413c80a91a05496e0179247a51637ea334c6690b26068c92d8d9f02da491c686525b8cd2164c0d1802f251649041e28d851aee062402c80bb0dee1dc4398815d05be345c6c3816b1b2e367c923c02f251649046bb818900b20f146c29247017519a635b85770cd1365e6a98ce31a9632946b9c1dd1ae504e602c81470271361e0b78d8b1b0e077413f82608cd30b7c1e28d1702d60e040d38d9702da05bc3348d410d8e34ea334c2df005e19a433e8103249204ac11f832aa4a3035406080c70d6e120c0558cff0a963412924c02f25160f146c28d7724820624029804b23d633ea6cbc02f25160f146c283811aee49040c480d5018e1adc6d38d8b1b4247ac95c8d971c5b0f242434d17847200ba676cced088a08fc7164ced805e4a2c9208d77031201641e28d8501761bdc3b8870f0dea1dbc37182df018208e40378001006200d40b18d871a2e33b28f5c0591af545ee6b38d3b1a0a03f40b8816288eb181c23a4e11805e4a2c6ba818900b23842726cd8b1aea062402c86c71bfa38460d192c11aa5361615792aa9af702ec6bcc6f50ede1b8c02c8037087e01ba6bbc3c5095e39fa677c14719dd0f1620b82df005e4a2c0c480d5018e01a433486b70cf21aec35c83c5095a129c73b8dfb1afe39ec734819f034a068c2228483090e367c71d8d6507920db40a3845d0b7e391c2518cef160e05ac2d882931b810f161e28e7a9adf067c73b43c581aa0624017928b2482034c32085c9078a11146fd82af07850f1601783c51af60cdc6bc43c59cf60f1471d802f066e06746c84d4fa30a38f40ce8da0878b0f140d28e3a878b00bc1e28e3d066e38a21e2c44501aa034c32085c9031238ec0d08d4f01fa0f126a7c1a9005e069c212c3371aad0f1602c814708490b7e01782df078a48dc70244258a0604e48bd8424878b0b7c06a80d30d760f1492d8d131c250f16017928b05be37b41578d7706da49040c480d501a6016435b86b901761bdc3b88731078a381c8c98e092562384c3038b3103c7099c361854d03c511b6157836d0012002c0b4846d04cd0f16017928b24820b7c6f682af0312016405d86f90eda1d3c06a80c70d6e384422283c508460eec1e09298878b035406985c90b964af216fc0d501a61aec68982de8787016493642df85be00bc94592410312016491b88b707860f14017928b246e22dc16f92410312016435c8d851ca202ec6a786f91ade362c1da876d06da2be43a786071c99394625592489a9f067c16f802f246e4a2c45b83c51b0a49040c4805901761bd43b787390d8e37f4714823b1a9e370a6c2c02f251649040c480591b4e380c0cf8e8923d602ec37a876f0e724aa46a7c27b05b50f16017928b246e22dc16f92410312035406380590d6e0f146a78d851b4e4a6c0cd819f1ada3a2407e91eb01761bdc37c87710eda1c3c3a781690a9639c48c984871cca0eec1e48503084210fc7284d4f80b200bc16f9237251622dc1e292410312353c9288607249202ec37c876d0e9e393692480d5018e016435b86c70c5639340cf8d9b2326121c6cc83bb0792108c21f8d969c9b035406380590d6e39ac8c984871cba0eec1e48e4ca4931adc94484b12491353e9208d7f1a9e49466c5924f833e371e3638dfc9a9f062435b836d0d861b1c6a78dc70e621dc437b80bb25124926257819f24a147468c98e6a9b8f1aec35c826505aa19445a14d4f8d6e1ae459884ab0a9a02ec37b87710e62099c0f1c1e303c219921e2d28b248206241e1d1851b2635ec71f8df11c7a066c9278d59017603f437b87710e1e1d5c5c086070a9611d41e18169078a1b041b786649703062492786b71c6e464c71a813b8a0604ea314c02f251637c492080d5018e016435b803503ba003413183bb0c0e474216fc02f246e0b7c1ce8e3a85bf353c01780d501a618f491b81a9076a0b7c5c0928b116e39fc017928b2482062402c862923e92e0671d82d501aa034c31e802f25161ae45c08af9253608d49474b8181aa034c31e802f25161894701827b25510b7e0d4802f01aa034c6a7863d246e0ed494586b70d720b7c6e38b6b15f62e0412f8e031aea37c4363816102ba37f40d18d531bcb051c9244dc7a5160e746f28df085bf00bc94580d501a6353c31e9237116e06a41da818900b2371c92086b905be2bec5c0862d253638fa6e3c39d1c7e4b1425584af1b8d4b16017928b2482062402c91f29a9f1aec6a78650a583051c93f46ff8dfe) (ReplayFast.packedGroup 6 0x56416f802f251649040c480d501a6016435b80b9033a067c2108a7d078a33ec05d86f70ee21cc4212815b2326069c31486c71cd518a61b681e38c0e078a114cd670a9635820d3ce890a9618a20adc23f1c3502e60ac802f0312035406986b7034e06940d180b914fa08a4602826523264ac46d6836d05ae33bc0ad42d79ada12ac6b04265834606940ac802f251649040c48d991abe09940a382d6980b4a2c6fa92b10cd129f653e82af056238d49588e3e94fb4a2c6f88df525623612114c0b9034e068c0d28159005e4a2c920818901aa034c02c86b701761bdc3b8870f0e6209948c992b114fa08a40b1800701fa099c9218d6c8453069c05c8a7d0dea1dbc38b81a50ac2062435b836d0452364a53ec6f90eda1c1c017928b1c22362a132cd5f1bea38d407e92828173069c0d18265084a02e40adce511b4d02e6017928b02b219a405c815b02ba05ac16f924101aa033402c816d02de39fc2558da51ac234cc67f8e53028e0a4c6528dbd04f200d40ee82610e661db436b86e7001a01b41dd8439085d19a653e84ab1c0509960d381a3034a00bc945866904ca1c266c2870884cb069c0d281a30cd205740b5815905be00bc94592410312030406380590d6e02ec37b86f90ee21db438787310eae1c1c3a88b81232630146d391851b3611b4303847104ca12240488279015e33a2602c15d02d6068c16f802f251649040c4805902da05bc9608d0d19c60a4c6cb4b8182d636640b6816f1a5e33f41498ca51ae636ea3a8c02f251649040c4805901761be43b68707180a37c2334c16b02b20b7c017928b2482062406a80d3256236646af8df51c6a05bc1578cfd052647c46dd41a782b200bc9459241031201641e28cfb0cd2069c73f82b101761be43b687070ea2359c9608da08ea31d44017928b02b20f1433481a71cfe0ac467d924103121adc2a58cbb2326366c5c08d6099770564017928b248206246cc8d5f1703051c9084751805e4a2c920815919f6062402c83c50cd2069c73f82b101761bdc3b887310d6e05ac0ae8751170239723a8c15d02d600bc945924105be056467d818900b20f1433481a71cfe0ac405d86f90eda1c1c3a786f70ee21cc435b854b0ea2464c6cd8d6102da05bc6998cff0526329413c8cba8ea3056c0c48d991abe15b409c41a7805e069c19b815901aa034c9588e1a8cd300bc0ac8cfb25160f14920818900b21adc0d0842106da0abc05d87510dee1dc43878731084a058c00382670cd239747449193255d19a60ac866899f7035406986b70bba4a9c72e92b323a11d460b5802f251605641e281a108420abc1b692410312016435b80bb0dee1dc439884250ea239747448b819b42464c0b6816f1cd634ec6828607194a09e41324751884219a62a586c70c531adc8f4442582b200bc06a80d30bb9108635b8e351c7a464c2a58e36878b29f42a58dfc82b305646bf41618c0e38da0acc6b702c2056435c842116620f1420b86790ce239fc31585df165d10860b081591a2e19a40c48425084206948c28cef1ab110860b08d171aee0f14017928b2482062402c8e7f0c5202ec158842101fa354a314c1611a3910960b08d171aee0f140ad8629034a108467d41619a2e19a41e2802f25161adc0d4819d1a9e37c471f8b811ab2140c71b86070a9631220acc1591a2e19a46bb83c5005e4a2c920818900b2058421280bb0ea21adc6848e7e884b345c334802f251649040c486f70ee21c3c0b280fd084a35620b0c1591a2e19a46bb83c5005e4a2c920818900b2058469580bb08421d460d287099be20ac471f4421805e4a2c0c480d5018e016435b8e7f0562362c6a98dfd0a06152c09c8df90e12121c3b483bb07921d44210843f1be534ae33481890d6e1bd43b787171a3a15840d29185045339840a382289a3b1be43b687071a2e00bc0c48059034e0cdc6c892c11a2e035406386b71ace152c6b084871af20f246ae4d178cd235dc1e2802f251649040c48059026a06847308df11c7e0ac405d86f70ee21d5c5c092551c6d2e06017928b248235dc0c480590cd20f1471f8df1056202ec06a80c70d6e121c6bc83c91c65056633483c5005e4a2c92086b702ba056468b81a9033606746a78d591be238fc28182b11892181c5c04d178c5206941e286291cfe0684017928b0d6e33ec684c2b11aa637f4281862f189133ee31481a1005e0cdc6bb928b2482062402c80bb0df21db43838d911aae04e42818e288c5305ac3348d77078a0b7c017928b2482062402c8df11c7e364c158816d02de02ec6938cf90dee0a4c65287711b6a09e436987310c5119a66bb83c505be00bc9459241031201646c280bb0dee1dc438787311afe19a40cd819f1a1233ec68b816319da001c07c80fd04c2343413c82391a8e352c13f8ce29a2f00bc945929b06da493a684d2411a1205a407e922e9a134a6c1b68dc699f705ac017928b248235dc0c48059078a361405d8d7f0cd2067c0cd86f90eda1d3c37b87710e621c3c16f815d19da33ec68b82391a12347413c8261197607746a54d1d81aa030406386b70d7602a40578017009e121c24d4d09a2f61b1c6844d17811605c48bd86c71a8133ee0c4802f2516490416f8d77078a361402c80bb1afe19a40cd819f19da47ac37c876d0e9e1bdc3b8873101aa031c35b86bb0472345c9248d9724a2)))) (q (q (ReplayFast.packedGroup 6 0xeee1dd83c1167e39a253fc18b14fe0d046c94b43a43238ea59fc6b7090f022424340b7816e00bc25e8e3b0166001406b86b9016e38ec584c3990752388a50bc7210c4e2d0a390c6b9142e2cfa05bc02f000a02dc2b0927a856f12e472b40b7805e0adc07180dd1a0602140728e0d085e0db406d800500d21adc33c86710d72105c05b857d194a09943908e7f0bd2120c6cf8ddd092a16342ea8b8108b62c22652c0650576036205bc02f096a02da390c41704ca11ce7348e7f0c0e11ca217cd03085e37ea132c6790ce21c8205bc2b701ba039405b802f00b218b47348e0d1a060f042178dfb03c61dc43a68c0504ca108a602c4451cf5078e39881e288e7105c33c86710d7211cc6ee4b3d81121adc25a848707922cf25c0c443087e392a59ec2af00b237747238037087e01bc53ec6e30ede1c948fb42b78d6e00bc0029221056d0f0e04486b7090e0f2400f84830d760aec1e180d8856f00bc00286b7056e12942c04755873a2be2004c05900110ade15b82af00fe064c02c80bb0dee1dc439887551cd2078e1b682af00fe078a516c2c71a251c8615f8d0e8dff1adc2c0862d897a39fa15bc02f056e1adc0029220856f00bc002862d0dfe491c15b45d1800a494a15bc755005e37ec2e8802f032601fc15b86f5800a1adc8ed8dd6856f0adc02c80bb000a1adc90080870d7209dc0ec86f90eda1ca415b80590449174615b807f0326016405d86f90eda1ca420b86f51bb2174411546f580fe016405d80050d6e0f045169201010e1bdc3b886d30dea1dbc39086e300fe016435c827304ee09e400a802703b2079c6d48035001a07f403780f90632110c21f8d1b1bbe479c6e94a2d810e016400286b70d7217542c080d704ee07648fd4755805e18b473f46ff82be1bfa3a8c2a905663732334c6bb058a344a316c6b7000a1812314c6b70c0b12f42c0402f805e39da239c5e90baa2cf2217c2b9252d1096133800702c505860b086451d0d1086302866482c3021c15b80bb0df21db439486b923e609e413a81d9044900be0178161078a48dc71d42658b9639ea0b0c42502c2038c0728e3b1c1a48646cf4161805e4a9c03f819504ca39fc158805901761be43b687290d6e05848c98e57056201641168ddc878703b4251415982b2121a132c42504ca4a2c91b8df084cb00bc2128e7f02c20224953819500fe1adc6fd83c301ae0a8c16182b9090e10846e88e050792175407282651c650f0e6fd802f1cfe058400286b9085e0f0c67382ab056a0e646e683a91b9d0f0e35b80890d7209dc0158485091209cc13c8671232619e42f492a7032a01fc02c86bb01761bd43b786ed0786340c94b80a70ca611b43aa8d831bb911b63128627142e057450a442f81ca03746fd8e0d252e340a212c02f078b1b1c73f43c38062025a1b7c6c71ce10b7e3a58732805f00bc73b42d785c2461c8fb402f805e0afc15180d70192152c0ca807f00b21adc7349193090e0f247068e571c8e03942568d7a84cb10fc1e141a78d76195a017c0050d6e1aec0b08089096e120c243801f005d062613e8a2c805f03641e4802f094505862a58e6882b703d409f4159803e0362017c0ed2311002632085c923f500166bf802f01aa034c35b86b9001206740cf80051b4a05642ee925b02b638f47358e8906da4afa0add25b02b200146d28009033a1adc35c815b1662062436381608313034c06a802f000a177473f415b80120674239925a82b300146d28e690012152c6b740058012067c0cd819d005e4a2c6b28dfb000a1adc35c8e3b1cee02e61b68503163d0016017928b1bf600240ce8e3b06da00240cd800501aa35940cf841701ba031c03486b70d7239dc6818e7b0a96140c2228e691602120c24a845c80134ad4002cd7f02b200bc9459241031203540698059017200140cd819d033e29f467d80bb0dee1dc438787310eae069c95886b7034e464c0ad800908da03f40b4836d06de38f471b92a508e900266b680091c7d069e6af8df51c6a002607e836d02d1001605c8159005e4a2c920818901aa034c02c86b70d7200140d281a314fa10940d382652326002416f870f0ee21bdc05d82d71b5a0db45988cef0c5a369a16fc16502ce03f41b68d588013034c06a802f02b200220d3c425000a069405c81590d6e1ae41e281a705be464c6d6836d166218b473f42df9b4a1bfa0d3c3c5084a034c06a802f02b200140d28a7d034602e416f928b2482062406080590d6e02ec37b87710e1e1cc43ab81a7085e464c23680fd02d211ce1b68e3a88db35646b0846d08e910be71a836d17010f1621280d301aa00bc0ac80050013069453e928b0cd21d42002c02f2516001421280d301aa056453e8e7f056248ca002c425005e0b7c0ac8cfb01724a2c920818900b202ec0048337034239fc23983c51b221adc8c9802f251649040c4805901761bdc3b887570dea1dbc37180b91aae051c00284751c3d001606a80cd00b20eec002842f087201b2239c1591c350f16017928b1bdd002637b87710eae1cc4387924103121adc1e2816702ca00240ad836d1c6a38fc8c984751c6d0f160c480c1018e1adc0b5815b034e0f1471a8d93232605b40b78e371a4e33e4303804b08e6122405543c58d6e1ae41b68b811662464c36392ae834f369c71f91ef06da09e40b4800704c1056e6768df08173) (q (ReplayFast.packedGroup 6 0x98625d86790ce21aec32b83ba81ff069c35c82c5010e09cc13c82e10ea2064c03f80ff1bb238246cd805d073a039c09d91f481ff0b840d382c501fe03548c440ff8d76021c16286b904e609dc0f382a103b2007413c8751032601fc002813b01fe12f406c80e904c2330a07fc751032601fc706826101d2036425d92691bba01fc0c987510e121be43b687290d7603fc1134261800a32fc65c85d300ba0e748fa41a784c2035406981a70c7918a60d18350834f0b840d3426184c239a2304c6fb0175062635d86b9053a060c304836d0c521bdc2a58da10312341237bc6b70d722bdc517839d04fa33a2314c6b70d72363467b8e0f02de152c4e746098d6e37b46798d8b1bfa05bc1ce854b13a9177600286b70d7233046618cb90e7a0db42ee42619bba0b8416b82610c5237ec1b68e770dee010c04280ef0d76152c3028249053602b424d91630b1e182237bc6b70d761ae414e8dfb06da1bdc7068e7704fa152c51746f78d760a7435b86b919ee34142a58a2f11ce0924302c67d0ce20d22130c2e105ae1d4435b86fd0c0a08a6074805d032601fc6fd836d03be1c2437b87710e1e1cc41308279248a1c1c0b5816702c603f411447099c1a367c73b80e725451c1e0748061248a495c0c046fd85c20ed435b86bb093e060c30286bb053a1adc35c85931bf60db473b854b139e2c3c5968af7145e02440d98ce88deb066c1a846c380ba488a334c00519be1b1c66c462d80ba23d2210c4cb22a90b8617082d686d70dac2a686c3084110be17480d887870bac06c43bb8bca18e2170c67d0ce2092c1a442d7800a334a15bce430c71099625e8264805f38246f686071c2500262b48c46800b00146bf4007a43e1b8a002c00701ca3834002800701c61d3a002c005005e001c07280dd00121adc33c86710d72383471d8e7f085e0db43638b311cee181c3158e69165e464c25a82b70bd1002600380dd01ca036c01780050d6e1ae47068e3b1a0610bc15f836d010a206c06c8009047e388a004c4bb07761adc33c86710d72377467d85e5165d001e00482e1000e02ca05bc05905ad001e004800705c2129405b42e185c20f0a2eec39d15ed0b861708007000a1adc71d85dd1cae464c73484a924f517760048007094a0f1425384ad1cd22cf473b42e185c20f0e00386b71cfe12bc2558c031cad0b8600380091bf604ee2528668800f002400380b3000e1c1c00483c3054a0b8403f8ddd06820f146b283bb19fa03f40c8813a85c31c1c1e182a5000a001c35c82c907320e6c03f805923ee1cb4392875f0ede1bf439c80bb05c206543218cfd0c790f0e00382c90e0e001435c8399073601646fd80872476480c13b8ddd04f20764153922a800f38ec2ee8007001200bc1b686b90d6e2cc435d8653078639fa2eed2470bb9001e3ab807f00b21c1c00485dd251622dc05d86f70ee21cc438792471c760024017807f0d6e1ae41b6881d02d2059c00380f902d6098413c827d04f634dc6818dc1078a014406280a88bbb38ec2ee8709145a37a437a862c945b1d5c03f80590e12339c004802f0d76194c73f88f50b92189c15d45dd8e12002401786710cf2105c2f486b70d7637743298e7f0baa177463f47098eae01fc02c80090e124adc05d86f90eda1ca48fb8ddc8eaf064c71d47098d7237746fd8e3b0566021c1628277032607648ff470780123832316c6c71bc117763128c7c88eb384c3638e0e878b1aec51643c38c4a2cca15dc6b7190618ac63f40ff8b92195c31c4009800a002415d80ff094a0f0c2ee8e7f09560ada1e1c4a5094e0ade1e18e6881ff002407f8193168629fa07fc00905764a2c03f805901fe0adc90c834108ea177473f83c51bf511d603f80591bf611d41e2c2b101761be43b6870700b2367c9608d64856f03fc00482bb251600bc15b85dd1c760f1467742b7856e0eec23a8e3b0d8e32ea23ace7f077712ec72b40ff801248dc07f8e3b180a01fc004928b057603fc1e280590c8237ec2e48e3b077639ec157844524e903fe004928b00fe016407f8cfd0e1202ec37b87710eae0024017807f248e39dc25a862d08ea39a267ec4bd1ced03fe004928b005e016407f83c51c7503fe03f86b70d7212dc7348e3b01fe37ea677d28b005e001435b858119771adc35c8e5d1bfa3a248c9836d257e39aa602c0050d6e160473b4b1f87d6117223ac3c108e91b162b48c488c131adc35c8b2d0ad22c7a07fc36d055e2cc405d86090d8a1bdc3b8870f01fe05a25b3c193032a38f2584c2f70c79002600486b9057a0014584474f800a0af435c8399075248646c845d1855a47da004ce3b000a1adc00484a50b021adc2e892a71d1212bc25591d11975174625286b704ca464c95d8e76801300242e8802f0d6e19e433886b90196035c25c84bd096a18b415b8ddd1cd217a42ea8c7d165e181c1c186251bf62d9c63f82f104e500260c9807f0e9e30140028265057e18f40338cef1bba37ec15981df00111d3e3a78c05878a39da07fc10101fe19923a7c19300fe016425b84bb1cd2377472b83c1056602ec37c876d0e9e33ec602842299f7173c73d474d8e9a1dc43ab4cf9810e0ae406c44838112120a677c6b9010e09cc179c2f301b133b66f086c71bd1338e1d781ce997739743638e6497030dbc73540b78d760b24689402f805e1adc00280b70b01) (ReplayFast.packedGroup 6 0xdb480649cda15e3ffc84088f5855e239e1b681df116f099c411c733069f23b41124347868e19dc1a74771a4d6108a383c2a50e0d02de15380b68dbf017c36f476f831a47c21b5c2af06d51db6040927c8ed71ae48ca4769969244e2116c18d0459098606b82608ecb06349614763855a499a39ec0050e791ad634386b480df0164037406b80b201aa036c05900d9058e03f8162844b0174112409780fa025a131c08104c5059603f816482d301fc0b4442380be108a049c07d012511c60418470884f017c213416780fe059a115c05d045504de02d813688df020c237409580fa025204cc07d0131099e04082668daf1db436b475f8eda1d8a391c76d0e451c0e3b687028e931dbc6c047418e921d9236ec75f0ed50c163b483048da71dc436943058e820c12006c6dd00191b6e36d800c8daf1b5c00646d38da6003237fc0e300b21bfa1c4c36d03260abc1c445d180ba174240dc0fd00b648b23abc69d0d5d1d56043919e8ea3021c8d0447f811211fa058c085016102b604280ac8b831a242e0432f8d1a0cba198c68d066112060448480890b02242424277810e09da137c08704dd09c6043827084e7021c139474f810e454a13ac08704e90dee35c837a89e71a2c27945598d6e15622adc6b70ab5157635b855c8863019c218407980c201e2055c085015502a604280a8815f0214057413f80c604fa2dfc6890b7d171e34485c68b871a242e145c58d12171227cc68b09f113d634584f489e31a2c27844f78d1613da196c68d06590cce346833286571a34195437d8d720df21bcc6b906f1157e35b855e8867019c219443580ce10d20afc46502bd078e04381e28dab001436a47478d3a46b23a1c68d22ed1cee1e791728e7301248b14731800a3362397c00519ad1cb60028cce8e5300146654725800a330a390c00519811c760028cbe8e2b001465c4713800a32ca387c00519591c360028cb48e13001466e46fb82fa1bea383c72f04c51b4607382a700ba053453e86d08e0b186435f46ffa50e01aa37ec0e50da11bee07580850156453405446f98c3a0a6a113c05d0e66089c39846f781ea040c1b586f58dea05bc0b68f1a8deb3cec0b88f808dcf092479f42db8552039c1ce82da86d702040c9836d06d6058a212c0810e3a1c643b487710e6a1c3c2124669a09e092486146298c3a126a302c5cf1fbd17760c9805d24fd04e607e819101ca1b8c373876f0eda1c1438d8139227a06e223ac19f0b1a074221bc067086d11ce0cf858086d70dac133446d833e15fa1ddd1810afd0dae91e871285771d7c3a34265856601740c98d7123ee1ca43b68742832f065c906415f805e0af433e86710d720dac1a681a10732057c176920282bf0eec35c802f057a19c433e836b069a06841cc92190cf211d40c184731afe17740af82650bd239fc17b86b7057618140ae846d1435181635c8a168bbb35fc35c82bd03420e6415e86b70cf219c417b8247056e178473f85dd0a960aee15d862718f917766f08dfd1a0a370c74382ad04fe17349334475805e19c433e834d243211d401781a1246111d601781a10e0d11ce01786710cfa0dac1a681a124321adc33c86bb030611cc0af82650bd239fc6bf86071b96362c6798df502de1754501846b093e2792239cd7f005e1ae415e86710cfa0dac1a681a1073219e423982f7056e178473f8625057511ce2a58e7687770dac0b0436f8ede1c321b5c24b05ad0b761218350844f1db43b887230e521cec0ff8227059717ac16e422d81ee050409b42298052104a0f1c6b924b905860028cc6805f00bc16b82431c4503fe0cd80d8817700ac209402f9afe38ec6ee82e101fe00bc05d86bb0ca639bc0cf8e7f1c1a078c33c86710bc2057c6c1816083c719e433885e115062df20d3c54d0cc9056e25c85e8817703fc5c080bb005e03fc170815b08ea1b1c6f086790ce21aec32885e11d0e19142e68b7d02c30e0c390415b8ea2064c03f80050cfa19c466f8de91d12018402e854b0c0a09241a88dc9033645bc0ed816b044a1cb43af871502b6059205dc2e11cdd00be07f867d0ce200bc05d836f0c5239aa05dc02f0cfa19c431482e101fe058405d847482c30b841da80ff1bf60db40b081a71b4e4ae46d041a7873a11d20b0c6b70d722bdc57c854b0c0e3a22017c2e101fe1d440c9807f0d6e00bc6ec8e091b360e7407381a706de39ac2c084a502c1069e7048d9b073a39c41da86bb0d7237e41b68af90c4a194c57d402f85c200bc70680bb1b3e1d446ee80e7073a064c03f86b70dfe12ac2c0816180ba021c35c80d704e609e48fa40bb85c203fc3348161017633b20b0cda70d8e368205dc0bb01ce1b1c255805d032601fc0b040bb81ce01743a8819300fe3a2495380bb0c0a1be43b68729049208940ed8dc883130174113402f85c20ed407f82cb005e06240d3806103c6021407480d9097237ec1b6822883c70b8407f83b5005e060c0f181890d6e16041b684b9045311cc72b41e38d6e1ae47018d8b19e60e740b789d5139a0dac4ec41a7800a1ae466f8cc11972181c1b6875483130b8407f83b5031217743a8822919d900be3a886b70d7200bc6e68ded251a384c4118b310d8e078c70787710e4e057c1168e0681ff0b8435d86b9034e021c162827304ee00740f382a101fe03ac1dd80ff0cfa19c437a43bb81b2))) (q (ReplayFast.packedGroup 6 0x41e405a903303be273c6a340dba0f2036c86e833910363f9206dc03d0202038c819803d016a036c83c800503be43f47d9836d01f2099c1b5873302d6492c2ee8fe504c64372080c005020241e400281fd20f200f405a80050aca077c17245658496430c0ef80b5116d0a563a28388807b001401e82950aca421c7fd83391f9a091481f8035142d159601e9087007a41e414a80050aca4242334c0f304c515961598245207e076c5be870a884b0c1c1954295807a0014769824b210d00f683c8005007a2d2414a42e180c6068406c42958e164374122905084c7066c671403da0f2001401e810103fb06e440d8eab06723b6a0dcc24b21b9059e3798398807b001401e80f11dfd00f6002803d02033ad41259002807b41e415681df010201740028263052a28bc0fe803d1dd23aec1b6836b084a099c08081b90e6a497c6dc929314fe059a01ec2ad007a091c125904483fb022c15681df02d605bc37a8ebb205601141b682670e66492c39185dd1f821bdc123812b202e0c6401d827f03f90a5615681df052a0b84172c8b71dd10b86156803d11ea19a214ac2ad03be05ac1708ee906da099c399873524961d142ee874b22da3aaa131d079055a077c040805d000a0a541318a2f05ca3ba474a8ebb06da1b0c042842504ce3aac0dc873524be018c2c18db92526059c25285490aca3c040d1918301b23bd415f84af1e050b9683c800505c323d45414263852a41e415681df04c63ba474a836d06d61b0c13380f91d561cd474e819b0e8a05f43a581ce84c741e415681df04c622dc7ab4263852a41e4002824b05ca0b8413142e5800a092c14a907905ca0b860be90c303be0dac07c8fa0852b00141709079104629f46668e95139a0a5435f4a7d94fa092c7a54a838496430a53ec1df055a05ac67089cf84f2273a49fc2ed19c1208e411816b20f20ab40ef808100ba098c7748e9506da064c04282670e66497c92592930bba129475580ff80c603fa131d079055a077c040805d000a01841318f5706da064c133873324be492c94985dd094a3c840cd80d906fa1de2131c2ad03be338413c82630e66492c176916f0496430c2ee8fd2904700144118ee906da0df449f48239eb205ac4114a2f8326062c81549cd82d633840548ebb009605b474e42e5800a0b9448fc0d3039d208e1718ce085cb0b941d78f4b19c23b6a3a5c39b07111cb630a86be8df706740e746f3861e0dfa373c617053d1b461c780d88833069411342df806205bc37f42cb897210da113c2c922d1026625c843480e31d4c0dc4005a1ba001485b403d84fe29f2002c071139a41e4153800501ce00f47fd8f2f03be09f413187330e960ce47de80991d6a00c40a3806a8133039c7fd81df054e3cbc13e826304923fe401d8227201d00f601e809906721d947e6413985fe0dc204cc2a703be3d640188138807b039c01e8f451da605bc1248099007640fa04cc2a70492428481f81db0502024c37886f30e4623b439f81ff0596062201ec2df1dfe10640b7803d01ce09f40ef82a704c61cdc379848d0131106641186e685bf077c07382a702723a5437381df054e09ec13182271eb504e6073816f04fa28ba002c005213d01c685b8cad0e5a2734038905f1bee3b4c09c8f9506723f3437d8765203d04e60198ffb01ca0ce47e68143142d01c6806891f000a41e4656872d139a2c3c19c8cbb0da20ce420c827905be012c06d8e6720a23f941948a8302d6027409c806b00e200dc21c86bf221216f411087638056103a20cc18b01ce077c02e82a50102098c3b1873324be17243a5929300e2129420c8439086a444a368c6d11f65247e0029079195a1cb44e68b0f01ce0ce448f8e6d1fd2051c16f9053197201ac01b86bf052e442a48fc339123e32ee0a38fe4923f0b7c82880e719724ab4733891f221132e60ef82a516f932d634386be995b42dc656909e99671d2490a4cad80d22c3a602c02704412d0e08e820300592c3e83c8b0f1dfd1c1e1e38436800b00145a19079139a03940ef808107021c1c7ac46fd9e960ce440d8f20800b40cc5a19079139a001437e90dc980707ac1104b8180de2d2690485d08dfb03ac0ce83ab039e05f419c8fb302863f92002c6fd0009247e14b86be800b00140ef82a51c3a1bec5c08fa085bf0394152827b05bd1bf6075819d03be0a941d581cf02fa2d245be80eb123e073c0be80050dfa34c435f4b4983be0a945a4827b1f1e2e0637e8b7d8dc648a41124b4981ca077c15282df04c63e3c399874b0df92d0e77f90791686093c587c1df054a2c3c4e74b4384924372383c27d0e0d2cf61fb849a9047077c152827b10452cce013813e965f009c084832d04412cb61fc8619234616fa40dc5d1241e206a587c27b04924142411c26303be0a944114afb8e9601aa57cc18b02da00cc37f4af7878e104209cc0fd028e062c371836f02720592541c04b026604ac0588027233a088216fc1dd006a098c16f806a94ff15942a74a7d80760774517c0931932098a383c3a10e0d28b61e683cb0d090a5e0268297093202b248fc297145a247c16a894c945b013414b80ad0c2a269a50bc06b2416206a501c1fd0e461cca45bc36d116d2796081813e939f098c39988ed0ba1273683c89cd139e427a4eac35903a91bee02586fa939f41e487e81df054e1744393925f04ce) (q (ReplayFast.packedGroup 6 0x36f409850458886449a81fc43f221d3ede033911a8bcf11147db45e38bce19cc2f15033819a02fc0ea502b8cc6197428350218d221b2280fc61d014e128a80bc01f001e1854309840e8e9b1d34237500f8706470a003c0d1003e001a806c1f90b71002e06680bf03aa3f02003c6150901000e0058003000d400e1ae91b69fff184c2df4ffb8b3616ca7e0c06300c23f027fcc1a90b0d3fd634c86cc9fd3186c35f4fe7822e139a7efc06700c601847858eb109fe3bea7eec63d0bcd3f4e34b86270d913f4676f81491d4d3f067de8fc11d36018c0308fcd82823a9a7e0c0631f7a018475c4fbd9f7a051c0a68f609f7b3df40a18fbe9d83051c8124ea380c601847588ec102823a8a7c0cee11fae050c7d34f7f86ba04ca7bdcf590f293dc6033806300c23f4476c814720413db63cc877f08361e227b1c06500c60c1c1a64f5b8c36171a7acc06700ca3d5e2d085e48dbf1b7c0c44f4b84ee3d06187837a9e7f0ad40c44f2d808603a403c4f2381aa03140ea475d818a030c32046dd879211fa318c0f902e20592238c4710c621b743ae41698a9605a2790c3d70d093c660e685929e2b11942ad4f1386b20eca781c4650c153ba67748f03121a045c4f64f03822604644b64ee99256271408a8aba9db7018c92c4ebb812205ea75ac6b90d7d3a762fb91d89d2b0f8c743c59d0b6539fe1f085fb0b6539ee2fb8e778b6a39c632c86a89cdb06746b84e6b9cae197c3054e699cfe0b2431c4e678d221a9a732c1830302012c0564e618b4216fa681c5c10b7e01546814cf799ee0c7a72ec62523f9395e2b3854e9ca7188c728c59f0c15393630e80a70539392e1f78401005908a600982289c8f013c058421b810a021c30d821b053d390e042808705da38fe10682989c7b04546ee4e3b85023d0271bc0890ab538ce791848b1fb90b7e0c582de9c5b1a748db4e238782486a70ec78d0ac61e4a70dc52d0f39384e30986be9c2307e43b34e0f8c421b2a706c6151be938260878dee9c0f14dc2784e05a2922282701c211053137f6042808705e237226fdc0851be137e608781849bef3de40b78f1288d3119c234921a9beb0224042849e9be716742da4dc7810e371c6f9816f02e23dea6f9cdc7010a021c78a816d1e6937c60e581829bdf149465d4ded88d6182a6f4c5271b7537860448dcc9bbf377c6f0877702321e1a6f0c11502261fc26efc7730f56045c3d94ddd898614542714dd984be11ac81f4dd78b3a097c6e9c46b0c21374608b84e29b9f02140c14dcd899e15726e5c4cb2295372630b829c9b8f02140438f291fe205cc7b646c38062129c3614dc385da0a726dac20d053d36b66da8dad1efe05c479c4db59b6a3fd26e0c0851fe63cac0b98f6e9b7b1a3435f437385fe0dca435c8710a4a21aa6ddc4c509c536d67b881731e5936b60b6816f1e3136a67d2900502e23d3a6d3c04f0159369631591de9b43097c1b84d9f83de07c43424d9b8d0a07c41bf4d9981020a948f04d9781e6364e0ce80d89b2303cc0cf80d8886b12ec21a428b85720a2c0f3826e9b1b011c03c4d8b8bf617dc5e34bc18be217d42f68bc09b0f189c5e74d858b3a16da6c1cd7106fd360616a839e9af709ec9324d7980a204c26bbc19101fa058a6b9d281012535c604382c301b135be02a802c9adb077413f92649acf169c6b2c6a10d09358606280c30c79357e25785cb084510c625984309abb02442494d598c1a355e1c08d5384b20de26a7c6590d91352e1c5837c9a83029c0c34d3b8986143c2714d378b3616d2699c2ed077134c6106832a82671a7c8db412f8266004c0974d2f8c4a1b2a695c69f2359349e1ed84e09a3b19fc2df4d1b899e473268bc365076246dc1c0868f0d95344e2b984809a1f133c2784431879e10c2686c36322c1105630986568817102c00b84149a1319e435f4d05809e1254681c3c9081933f62b3858699f7133c2794cf78cc216ca677c30906fd33b626784f699d3029c0c24ce7880613da671c2f70ca1337e1fe84f899bb1a4453e4cd981e6163c0cf916a99af19fc2e085bf00aa0f2c2064cd388061712667c50d0b1d333628984e2999718943074cc783960eca661c2fd063d154e2b3855299831a443554cbf85ee0ee265dc4e30cb61aaa65cc1b50b1532b609284f696fb16942d1802c85e7133c2af42e785ce0bca587c6950d552a0e2c98a7f8392070c06c4a7d8a1a1aaa517c1a90b25285e0938330939f0b5414249cd823205e247ac5130d55239e10a832a916f14dc1fe84f090470e041d0481b810601f4247474b8106020438547458d1e1aaa39ac2ed07611c2e2ce86108dfb13142aa46f7878e11448bf46ed8906121c1e484a28d870f0422280078846001c037422d8072016c06f86c3045a48e437646c382e6024a2eec0430155159630e84a083731a140f5802d0b460882002c005213d040634586be807b199c35f4005a01a00140809079037200f21e8c1a1027d07f601a806e837306e40fe81a107a107f60fe89e507a332ec81942e58a9216020fecfb3029a40ca002d00d000a41e40fe81b884cf16ac342426384c6050c0a88fe684c73d8c0a58fb483fb0af41d6819d02cd06e647a90fc820300140dc8efe81b70f4c1e88684816b0204157921c807b427c806803d0202037405a907901b6239c37e8f5681b7036c01e810101c6) (ReplayFast.packedGroup 6 0x395a934c2ef0ca9499e2b68c50a4bf497c64a52658232283a92fc56719092a0e1618a82a4bb130c666525b8a4a139a92cc3830d95495e06981d4a4ab146458752538836175a928c3831651493e3129020a4970e0c59d524983ce1712923c3831c01491617682a0a487402c5e552418a7a163a6f7c1191bdd48f60f385c0a477156433692398d6e1afa919ce9d186148b69169233246f144c58752338e1648c66658ca2a45f31a462d8e9d18cd48b63858ccb18b948ae291850f174d0fee1fd84a2a447046427152219c022b3290fc21d0b8948767ce8fab0d8e3e9a90bc5f71ccd485627384e10232130c4fd52138cc20c7a908ca1f02323102907c62723bd483620384a2a41707d4191520182320c7a8ffc5990c2147ee2878c68a3ef046419151f18d261aaa8f7c2110b8d47ae3858ccb186547a610882a0a3cf06bc4a5484d80d62132160c2c50ca107b60f682c104ed478608c81b31f05474629185250a1e2eaa8e3c51912cd468e22885e2a3430bbc32b519f95761c2c55f519589c6462e331831ea3130b1431e51878c2219842ce8375151146162918525154d12ae2928527126511c625584709687084c5a140b5832602d2597c103165d44462f686f0816f039405b4227810a089a827c0f9209d025e01d80968da701743694f7b888a3dea850d111214139ae3128e6a82d306540b44d8b8bda362a6cbc2bd1b2d460e30a865695f3053457c476d855e1db28bdc19b027d45de2f58d368e27033403080670e521adc06887130b021cc28b9c30906f11d3e160874ea2db39ec88b80aca2d30134110516383ce09c416282b90ca944e62418481099e0f2427b51198496195288bc015002e444e13880d70901000e2ea8002a21f120c24083d50ab144262ac868306fd438e03f808122b939ee06180c504e200ac24048dd80fa020c03f8f2e91af12f416280d89037167c30846f789721bda3fdc1f91cf51d2e3fd881b0e9521ee087832290ef14dc2c748738396164a3a5c08301021d2c309861910ee332c43d474b8e9621cc30a88dd11ae020c0408cca8e9744243a5861d21c54426040807d220f07e414350fb861e0d223eec1171bb91d2e3a587dca1c71d2c43b48018d321b223fdd0e3100e184c400874b0ff5438e041808119962002861c69d0d6142de29d84f10cea46b2801c69d200542ce34085e4a0f31a0c1a646df86120dea001c0030dbd41de87190f90c0e4232829c3e51b091e1e3d387870a261e2a822c6a1086540be2b68420a02f17e42f985fd1939402e313862517893fae8c58fe1a08a41e27b6cc3b07ca301a79fc5eb0bf217dc5e449b197862f045de422780c203a4113422583b60acc11245dd81d217724d7c9af136e0f944d84f07899e1562779c685145a1d562d4802c8c7307b43aa46378c6e035c31c4ebd809e02a2452c07f01fa064490d47238a2a146c2908c2c8de31a4c35446ad8baa3cfa282c46f242e0592035c06300c214140358eac83ff1bc439181fe80d701ac2828063088a3faa282c06b0d5a10fc2228505221d1ab62828ef28bcf13142704505a22e430c03585e70a0a1ab40a184391efe414c0308f6d202e3af42a2858d114a3c1a7b6c43922121afc03091070e291ab67bf91170a1a1ab2282c5e7028201ac21c806700ca1e247b685030a0a178c31086c88e4f1c9c0c44d99a4ca1cdc6cc41979efe1e8a035c06721a601ac88990b680d7179c85b819700d51b960ed82a70dca0d3c37846e58502024a0cbc6e500ce01947f08143032e0eac819858d20ee42cc88c82a701ca066490641979fc2019c0329077216643ec15380e5032d3f8603380631fc11c0616a83a68dcb1c0437291388e030ebc21c80670e023906881844b22351c0606780bf003e003c80b82fb0c3a186c20746e58872019c8848e5f08963902035c06b00ce40ba038c18d0dfd01ae80590b70bce018c0338fe1031a03dc0a680e3006610e488b806b00e21b942c187010236136c29f500b8bce019c0b6900aa2a70634071807095f72bec38d46d38102077c36950b780c2019c77b504f807205c408d4fb78cfe13da74fc4031a3a13da2f3ce9f0bce3bce03380611dee01847db8f7b1de53ede21e90528e7b15842c947138ac203440318061003e1adc3898b3f0a061cf444c4071828e01c40354e9fa09e112c74f8fb6812f0a0404b504f9d3e179c03391029f5f184c7304e9f888a10fc88785e7a186445c21c801f0036003c2f384ef216e104409883290b8219e482745e79f5e179c0308e9e9f5f019c7d7806700c21ca488b8439209d452e31385d6a18701848a590c31db9452e03390d2a273019c03087290d7d441e06880cf003e2cfc909802e914b140c45285fd115542868509105089a441a850c4492141444621f84450886444288bc06700c2445c89c91131ded44e622084431e11445e89c9117222544e603380612315447e0fc8322a22f1114893511380ce41e2885c28123e53be630b86be9de33be4778843d1e19442600f800f0d161a24208504f89de413c85bc4ef216d43f600d800f0d1a1a2c0984e979dfe122c74b50c3888a43aa85bc01f001e104430c840ca08b111482250af9df24414850c44b223d427e32e831ea0f3445c226911a9ef710f477746ad8f461aac8e386ad0d1e1e642fd8f7aa0a7018478450518b421702827c01b001e))))) (q (q (q (ReplayFast.packedGroup 6 0x26dc08c8def23fe29ea047c74b0c2e11944d68a21011e280c4dc408f87ca185c1b384650232124404783e523fa1c2c317862b0fb2414c27281f71ada131c264923486b70c3c6a5838b0d3e0d6c31c83489443185430b92e9149526b63098617140629da158c2f70ca9001e15891570c2a0c3c003861726aa44241bd84b71cf60e5c6b842b1955a455c30b86151ca2455c30b846506ce184c30a89ad144e0ac451053578ad21b22728caaf22112ab68ab86150c261194556846522ae4d5c2328e50a6af1854309862b155b2ab49838ae4a6ab185496a8c78a6a7147435553518b2632229a7c2f90cad4d363108654a4a7167c3159252a69715a460a5349874e0a240b9832294b729649748a5aa68f0bdc1d85345984a17ec5ca475f8ebe49da9a1c51915694a469488656a53f193c94f86569cdb4b9c23c91090ab219fc341876b06f617141618495080e09c40c1809d003a39b29a0c5bf0b8e1a043b5533f861e4cf6350834ca5e3138c273866307b64bc4190533b8a2614a45d053398b424cde35092f2a66b2b8c7008ad0920b045c48253338d061a642b4933186f64cbe1c086cca65b3dfc509532b85ee460a994ccdd0b1d455e35c9156a52f4a5c8844ccd85f2195204ec09d19994c9e0fc91f6a64b3254991cd3b18d14c8631c90faa63f0e041bc528786460c7c331865d09ca16c43544def823237bc6678cba9bdf04646f7928719754c767bf8af2a63706a41d343c385f20f0a98cc513158d4c5e29e91aca6270f6c3558bd323b2111c5cd4bd38d221aac2868458972f2f4c048849126260f6c35586a90a1a111c22c8b9697a72f4c5ea91fd262b188463c531383f24c468fe8289261f1884986c2cd0ca94c2e54b86550bc6090422e529383f20f949498a1d0b6e197c2cd84e1142a4c262868746a52716dc32f929309c14b8e984930725c63302984c9e303f2447c66084df1b094c1e1f2870b092209fc82953058a1a4702790c3d51e4129365268a7907ca13942618a66a60741442f182390ca92fee60091ff17f52fc698081191bde0c8c0fc8bf0a603333c3554a038b3e18ac30542b18e160f948fe82b10922414c048808f03ba280c6b652ff88ca4bf697691fc955f2abc88b916d1999455e8ab8558a5f712dc06c52f9861e0e2c1bd52f78d4243ea160c2c104e1444e0488286955f009c0149112945328a45738aaf07ca4bd60488490a5e708d42f252f183ea171a977c11925c14bb6310864ea5d715a48e152e98c5647f28ffc7470a1a46527c3c4b70c9d3dde8ff85c49e3f3ddc7c3816f1e3d4b9e26b8558a5cb0e2c73752e38a2627e2970d18b09c94b7e2868d2aa5bb130c1f284e0a5b7149466052d98d720c3c6b352d78ad2161a96ac3cf09661202969c4b70c814b46108829a8dfb1bf41bf866f1d694b3e1648652a59b0bc432b52cb9352147c5e652c9836606b44c852c780f20942962c68b1d694b0e2b6854ea58306cc8f552bf8d3215b436652bd8ace470a8f3d1e713ad4aee25b8654a57315a462245b98bf216e295bc40519594ad61ac8346a567073c2c952b18a3a314a957c06b10cd20c603588309423101425146fda4761bf40538a11255e06146bc81310542005415c8276a55f009c014827701ae121a544c10f23a9284637e923b151228427a5c5130a4a313a508cf4b1422029c12c84650c2219840c2926d821e0c7a916c10f09c53d2e35c8f4b24da4abc9168c30a55f3a7461e526d8d7248b493652ad93164aae34892a58a5a1aaa936ca111e964a94955926d1d3a266a955d26d134d4a967a58c771d3a320a598c01f16613d2e35c92a51e964a9e65a8c3e9e9709a413586b9014e4a9c65a8b8303063d2c954c1a907414a9e26286b908ca32d44398e5719294a9665a8c84a5470b341d3529b8a32304294bc2590e154a1e2898c4ea4db045c8f64a89a4761bf4544926ca47b198c18e51a185de0a828cfcaf5250e2b8a666c131030931e611a85e2967300a400b813094231ae49168a10966303442434b1b87ae121a56bc1d50305284612c8465233e119412c8a11098a029c0c2810f09ca2b561ed901e951312dc24383c9203d284656b870b15a91bf691d8ccd04b2119491e8a89163646843858ccb1866284437e8b389637096423291a10e16332c63c4a89999a2a242328b31163627c426292970a9d2c6e12c846525362c6c262854f0ada2c9a94dc15d22b92cc691d8ccd15122cc45028c1f253304648ea523d8c9e12dc1629298951348ec6668a8923432a2c13b80d7090e461e1eb91a085830ae41604a8b83e248f2544c25908ca467c545870b230e2a2456a815d13892a2e5458ad7138e1bf60ae86fca53309dc0158486a52f15b44fd528f8a26314a7a5c3811e9548be1c086ca999b48bc666526587f23982919c62723ad48be35c922d8d121afa8f5c5630b0d46861e485be999b49f48d0923b04b21194666922d23d5333694b929924664a3c74e926518ee1314666922ea5332bcc74e8ae6a52f2bc461e8c83143632ac2628ccd18cd4a4e28989faa51f3214262854f0ada31a2919d233187d4a369358c84a51349ac64152879cd62b6a941c3f923dd49ee2d0927aa503153c2b68c52a4ff06cc0bd51e985da47a293ec6871d6949ee34e85de9437286c08c8c3c978f18943158bc6a4eb159c2b48c0ca4db0bbc329526b898a) (ReplayFast.packedGroup 6 0x1a64364862718fa1a7459891cb14092cc634586b9256e047c96c8b31011200b40f59056a3171434851c5670b092f2e52c846509a2121c06b80c51796320c6428a6d189215a41ad82fb16d20b5485d4bcb8982395a046c08d0806154e1e48484811b464c2328bbf1796120c24280d7094a12dc015808d1906321493d86c4899b1a5c3139356811b09c48c5913d011a49ec63080b58ace3f4a046ca8511f230242b38e570aa6123c851865b099a023404880b50d99462e72b84cb18cd2f2e5df86191796320c73086c598fa1a5c31386c50d912f2e5e584f7021e11948c58e569797186468e4bbf88ca2e9e6388c5315cf132c961495b92b617dc2fe8bbe92b7327c2fd8bca8ff71fec5e983c9090a2b9c4ad8cc095cf2f4c1e4848507ee101424384b71662464c0449143174e4bdc57386aa97a7464c6608bd3174d4b1634085a526251fee52c8c93258a29cc3fd8c88a6cb1a543545363809602a29b0c403262318642df52c5a6221864962462f83f218ba9afc5670d99256e28685330a5e47344ad52b1a5622ee2487ca1d13f64524487535d8c2e3ad29adcba70d554d662a284f0974f14642978ba6a6ab07e466152b98ace4ae29a8c6a10b521a129a2c04b265b03b405453298ada159c62b52f78cfe4bda98dc30f262528460518a10a6270dfc1bd82c304e14c4624283c907aa4922986c66319854c2e34892ed9a3a4bb297bc675046e17a2976ca7d09e14b8e12c8610a49313c427b850d021e427a52cd24925c6120c25b926914b14ba60d983a694b34b8c242802b0906035c52c52e3800e4ab6345929b8c2a3ad294bc4a319c21172661c321198616da949c4cf09e233ec1e48053081d4a062d282050b81427e84f86aaa4fb169410485c0a4933c1c0034f8787b6361273fd30d074d330e1ed810f09ed2e66187839506f11bf65018c90898f043c661408f80a213da003c007011e39fc30a80071f0e131c5cc8c310dfa2afc61f800714ba07e48c98691063a198498985b68dfb1bf473fc007090a39fc91ac613230d39fe2638b99000e12141eb83d5186239fc5fd8c3e9cff2e642638007090a0f248c991d917a617ec5cd4b999cfe2e6400386151f0f3e1c5fe8486a3ff184c3274e7f800e2e642428bfd87aa0f5c5fdc6870d720c3c34f868494b7296c1384b99800e023c5cc4bf197f6309a5eac613230e12125cccbf1000e131c5cc8bd508ca120c25b91fd0c5630ec9aa864e9733001c2638bf117322f5630a92fe973316748c984650906121425b83c9140631e45ea8bd31cfe2e625f8cbf1098e4ca461a4bf1898e001c5f8846517fa308c6168defa27a30625fecdef08ca464c5fe859d0c2247f412c862123fe33048ec850d268a19542f1824108c147fe2b391c31e970e041be4def983625a6660853312d12ff68888c270d221aac5fdc51918252fc62638c35184a1a4494d86aa97d70b3498d4b978996306237ec6170df92b9e349869518c12b7630a864e955b1314541c4c31899023e309808e94f333046504a7797ea49ac5f544c7800e131c30a84850906185c06b802b14b309c437944c7a4fa001c2638a5914ee13149948af30b1e14346e889a894ef4ab46424a59898e001c52c4a5b8b4a492252cc465145213149359280949b4bb43644a29990a4b6c638462f8ace415a263d27d0c5e131c00385931f0e2cc404484870dda005c0758eb5015219bc1bf8a8306f5131e003808f098d289e12c837e944318ac4dcc6970d911b062b68c4e89bb08d497b44c7800e119451084dd098a289c4dc859d23fa1c2c12c854f0d82131c3324a27898a1a44513859d250e28a46604a279e96330226ed19308ca13744dc91fd0c4218ac63c8c8089bb1a44513859d250e330426e8a298cca137c18d8d84944f4b6c6364a219442289c9358ae2944f1314348926b15ba16743088665144709642634a2195a64b6c56d4a0f83f245024f7c1171975278e536926b14e518be00386fd0c5d271e63b926b19112706909860a9373322c9358c7a936f07e46f949ad81d602a2483c6670cd6177a3ecd29125a518be7c38482898f0bf41bf408fa30e3e1c2434007800e455c30a86130c2e3944047862f17ae27c452e8091186207e426382868c5f455c30b86151ca2001c317861313da11948fe87d90c5627ba3ecc61313da11944d691fc8c5f18bc0479157000e184c23287d9136e07e448386151efe2f6a4dbc6130c2e11948fe8a5b135b18849aa47d99efe30d2317c08f000e455c30a86130c2e18bc3ec490781224c42317c62f25aa119434886a90bda2e5a3ecc6170c26185431792d508ca47f498a8a5a8c5f4b542328a590d22280c5cb408fa2ae185c30a8e51000e288c55489c10122184c55d8abf0c2a2aa496a846523fa18843158491157a0f6c1f0930a800f455c30a86130c2e11947288007011e283c4e389bb2526279a047c6150c26185c0478a290232447c08c8a4c811f2ff45738a79012204640bd8c5b035234ec9a8400788ca023c317930722ae184c30b86151ca21f64003808f265a119497147d98c5e023c3a5c09108ca123a317c08f000e455c30b86151ca218bc309861513c607e41918117120d18be003808f22ae18543099327023211945018bfb0d222fc2264c11907ca4b82047c08f08ca4a5a263c2592211023e8ab86170c2a3944003808f0c26)) (q (ReplayFast.packedGroup 6 0xf6c2498be50b1521b620483fd07ea100c34486b917de2fb4436886f171218945ee85690a2e44ac892863709d2168434e8bf517712e3e2b3865b08d6428c32c83fd08062e3c28b840317cd2e1e4f883fd00122e1c5d98c491ab315a428b8584970f0f6c2b38b87092616245f2c08b0352060a5c3c3fd08062e342c2851717c92d764f883fd080600245ae8b8724aa33042978b9e9737167c3158d5923bd2e1e32d846b198214642978b8696bb1a449ad49f1a0ae2e6c00489f12316472c3128b5d1a2f15a44004b5da39618946268a610c960b3416a8d1716b9472e6428c490ad23f4c2c2930918f9462e7a58c4a93e31ae47d789f1190232145d3c59f0c562e9c6d25057a0ae002232cc6250d921b3c32c8ba787022e9a82bc5670b1216140d4850d030213c40878683063e0dec32e932e9e97299c7004df98d121ae47094b9b80122e6c6fc8f4b20ae18948108569198243862998976a0af49546254f4b93163bce2998cc09cdb4384866848b1ea137e62b391c3070237e2728c6a1046a16842f04df9a4921a0c1bd4d538a1a13e2514c4c10cc628a2647c56916b932362358a029913184c9a04bf38d2a4d4a4f8c613196900265f989f1001231cc3128c4318ef1a645fbd22f1e8127c65fb840317e6002463b840313e12fde5f9800918622fdc63bc625186e2f7c61ec56d100130de312846b22a229dc05a4bf797ee11ac5738c54986318649a049fb88d6332c12c89fb06f127c65fb846b13e12ff62b6902097e72fcc6384bf5862e1a125f9cc5317af1a642b68bbf94ce1b3237ec10f2415002635c8613196a002463a86fd07fa2eb45df8bd718dd2e9e3068b8b861e354a37ec6b90c2632d49858c74801300248ce8ba70d72184c65a86fd08d62fe45cd83fd17162efc5eb8bf2977f17d48ec4b9b8d22184c97646fd8d72184c65a8b9b17ae1bf25cdcb9b07b62f5c5018bbe97af0c3c309876b20a12f4e2f285e1097645fa5dfc48d17e52e6e3098b9a974f1ae43098cb5192a33045cd83fd25612e6e68e92488013022400484b50afa282e06981a52351002618c8008811b1864932400994160024046465b8ace395c32f865b0c221b3453bc2591e950026783830f0d121ae423286bf0c32120c24280d700560f541eb827125b21a141bc868f0702280c36685670011282e52c8a0b011929762b686c8945349b427b4a1ba58a4d82505c4651e0e27c42328f4113f70e0405a49f18d1231cc5018c8f0b421ae418786a10d0a315426092c293cf022c14246c58c32100c73040b58c4a182c32c86ca811b296404680b50d8a279c4f892db1efe2f4a4f8ca7314164c9c64449e7987a29744f88c3103f2279c1ad8e9d187d279e5ac89e385aa4d2204ec08909664b5404e80d8938f0c8414387fb811637e2362c08d0ff6279c4f189fb07aa156452c80b5011a119463b86c5138e0f9453b49e3811a278c97384790ab21a0c1bd9313002a007404e83971b05278e2328a59011a1fec4f38a1b13c649ac5148b9b06b62da25cdd26b05aa0e9c0da898a8d8b02d4046846513c6464c23289c703f216dc3628599266d286e63b85592666319a4f3ce6d0ab24ccc60a49bb870238023fdca59016a023464487fb192a26ec5fe89fa937729cc0fc8465174e324c4dd9177191926ee34e910908f2156431c91890cfe178205acbbf016a0f6c0468a5908ca2e6c5fa8bd7143611944f3811924b626ea5faca7314164bd45fa4b9b977e02d41ed808d0c320fe461b8a59173648ac1ed921497371ae461e8b9b254e14bc2fe8e66986f30a49778a0a977f02d41e4808d13f62d4634486191d6927ee728848493b30b5497441b983ea170a05acbbf011a296423280b503722f5c50d92db137711944dd89fb06b627624fdc9fb146b143c50ac5690b0926ee96a84651376046469d8a151469299e1c08f40946b28d47798b50942b06cc0bd8a6701222f924ecca851de630224ddc9bb13b2287416a864b0c42189c93d8a149437286c5ebca5d17ae3bcc4f8462f8a1e4b5a0dcca59011a2efc05a8619037218bc35c8cb5143a04649914bd3943a04649924a1b943634ec633462f8c3230f47308c3726963f4a0dcc619037214945e986191cce4bc42f8862f0232499450a4bd394364bc20dccbd3187902d605a8bbf011a02242328c2914e6282c0dc8bf51de7024424741b98c324b9c7798c950c32231c34486b9061e1a7c25185bf0b8e013433f81b89de7046494792f09cdb119460f913d18292f2e2d085c2977f023405a8aafa2122abc30c8e6c816b29640468bbf17963bcc24184b72326119463b80b5251a49ec36240b5987e49ec05a4ef3977e18642328e6118ee1b1605a926b0d8902d660f80b5186d31de9448c3c97a718648ec8cc10be218bc2929265186d2f2e5e98bbe97731ae401683151de50236783808c93cf12344f34b319a960e2c9904a6d8ad2472a502c28106451fee6498e9d191118be2fe85f10b7e16845e2408d94b211943fd808d140a1214015801704422e9c3178a6d18ee31240fc856920ad18be72b84cb18b618bc5334a05940a0fdc1ed8a590ff602342328b311772320c5368c770b722eca5dcce570cbe132c62d8a6703f216da598c3db192629cc6448bb90b7307e42dc4a0594b21fec0468bbf179613dc278850d2316320c6428a6d18ee07e4624898b0ad2) (q (ReplayFast.packedGroup 6 0x21fa935ca5b0ace39ac235926b25d14c8e26291551815296e0048a5aa6170c2498542cf861221541675321896a120a985c36311cd4c2610a85c2a5ef0c2430c8a8aa5db0e0436f52e996a6161c0da8964a58b0b54325528f86ae1d0a946c56d22a946e6091821f0661445e0989264949b1a642b48a4ca17b0c6464450a3970e308282bd26517f7013c0c24a95862a0024962830f152a2fea6f7ce4b0b7d32267bf8314986f036c2f24b8f8c462b8616a8648955f00540138b8e880310042e14a9589ae4c4c00a8b8e94b70c3c34f931300562a524b4c6270c91196630c9341080e37d482b45ff822e0c7a18ac00916a207a432c831515862b8c2558a5a862b17fc00481e916a20c5432c875f0ac22abc4b48aaf0a4a161a55fca0b1cca2ade062857e955f2afc9278ac08bff00242ff8659a5f21962555c6250d9125a60d48e09030122f694786aa8cb322f44b4865894b7162c2c281a90ac2060c884916d0ab525a65a8800903d20c543af856114b62e0c5c286250d9e0e044b44a5b8012296c5058561061e0dfc1bd838105862aac2c2850f18d215fc5348625018a12f416a82fb21792aae7008c6a94b730fc52f8b5b18820b54312864a8cb322f40048b5103d20c5464b8c950ebe158432c43158c260c543af8a5b0d06157491a8aa9896a120252dc37f06f60b0c52d48bd83d22d44004875f0ac222f24b4ca0b06fa021c8dc91a8917b470c1c0837d06f61a0c17e855d222e4ba218ad2c50c263ffc545840107de1a0c18a831722ea12042ae475f955e156a0f4c1e90ebe2b6c0048ab7246e2b123afc00903d21d7c5618b5115662b8c2628af3191245523afcb5103d200243af88bd12d21494187800916a207a49468969970e2aa245ed2db157d1d7e00485ff957248dc563456b95be1fdc55587f9186e2b84167c61315164d0418a83171c9507a65a8840d03d225a463a800918460b3c2878c4c859f29c46428439118222f42d686b9061e2e6c6408d65098213841ed8faf190e18942c585850c96191c0c7856b01ce0b3c3af85fe92d325a46f790a3098a4bb4935c50f17d211ac93552ed97f24ca48aa50a3a3f632526f7d2ed12d12f7e8518c9492d300246168c3f17b611ac6f741e983d22f7c96d8968a58708f422f4969801225a45ef4c438a5a27ba5efc009183648dc62141e996a210340f492c317bd4bb6187928ca5870c3c292928c97bf0c3c9618bdf08d60dfc12c86110cc24bb2978c61320a14bb6989801525d30c7c96cc10f24c92f7e660851317bd4b0e9478cc0a563184c2e341e983d20c3c953c6910ace4cc2613c38106f5222e0da83a683d300245e88009185211ac446888b186e280c6158c270c263ebc828840107de07a2946c4c509c6043c944d313002a4992206cb51081949ee08b895e881b002418792c50ed64c4c00a802b081a170a932c181030a03ac05652498c262a2a52dca5b04e2483600a802b0819474602482509acb1a242d08d64a33f085c2e35057a58a18642df85c107e607a60f49056972b2e545ae51858a4a4cea890c619014648325cac5270a562eea5c7c13124912a7661f8da51875148e54e8aa715c6148c5614a9d953a46142978a96953b2a742948ab896bb265c4af852312e9286e19b8a1a9417031c5054af188f2126a551c06b0efd006600c9214952b009c26c8b5c9437019431c8e1306f1216600e81f304da0362424c84923a2462c4ba87231831212642c933b1091218693d905690b3303c616851d17292156011931290932eec2888c56841704fc1a340099efe286c551840907fa0fd420180090612049c64983310416415c035884910c2216442a846b227a2142004ca1b08060ff435c8aa317ba0fd424283db00122e3c2a2919f2242449c54a8af3156611ac56d4a95952a2bc25c7cad3155627c456f4aa3899e3c1c2ae84b5171d2a5655185fd15292a2e9898a8b06fd467e8cf852f0a2e2b428cfcaa70a322a625f2cadb0a322b12578cacf15622b645f28af0a16f167c311860c9913158c5684a1b9772286a618c4b50afd286e6188a1b19120c24093832d09ee324c198836109a2134c10f915b017e40cc9154c899862286c0048c89233e42dc93289230a362a62932c5310a2e249a8cfc009143632242c28a9b8ad2159c5624a95952a2a645f28a9a99132b4c5638aab205e2b7a618c00924ca049c6448c31233e24a4660527b819e09c2494d27b12521484563527b8a661464493526589f2151427b84d309a219fc6498c31191200242e1926522b649b6030806708b9499666e919ea4b72b3c8a48930a4932fd41bd819d03012a862fe8aa095472bc42fe8aa2a33f2bcc56d8ab308d6467a915c0ad030d48561bd837d010e384a905c9210a3629a28e5c98f0a3631328c5c5330a3214bc4a9512b817a031c0ea8dcea0af384c989495592aa148429a8ba092ab255428e89789c270c5418b802c992702140c24bf58302061407581d497db32ac16a8a8497cb11ac89e4b71842e170a539cc9314e636045b843d987b200b25eec6891c2500260048bb9899e3784783855d096a282c2bf4b8f88062e261e48480801315dc0044b8788d6196a5aec6890d720c542d2868493e311ac246486d88d639aa004c9f100122d745c38df9171e0ff44368b890ad21a6428b86c90c4a2ed25c4c3fd173e14c44bb486d90da) (ReplayFast.packedGroup 6 0x14846274007800e18040048a5b1efe322c62785211321296e003860100123dfc6608c8a8c03001c7bf80090c02328452d851918b5296e0048f7f000e180453c48c78b3e183232dc51914b518064638bb90c02001c0049255188a159c32d8b871982493c2328be10a5e317459e8ba294b714cc4bd4601861e001c30043e99aae0e7a0d3c0f92529001e1878007034e0fa45dc8c711b36314a0d3d0bd000e069c53191491235069e85e81a707d2296c66047558b4e1d5259ec615167942f67bf800707d22ee463a80071efe4ca462b837b1cf71a649974d9b984e4afa494c1f91b350fa649483e9000e42f2494ccc107d1069e88b81a7125239ea8b6d351005936c6265856d0a121b3409a8db0a22f21fc0d380071cf642f66a78c0f0a4225aa73dccc1034d30361f884f6834f001c7bf8ae3000e3dfc1f481270662233464488552179001e0d392a7000d2f9629985191231296e28681f9064636144e3c10f22d917a63128e7a813b0d649a34007800e2ee40d390e11981001e0d3869117ca001c35585190a4a3032003c1a7222e322452d837b26260dfc33a867f07020e541cb8015003a096431c8007198214642928a52800f07e434889c70d9a19842b085690b6a1b2c2ad85ed0bee1884003809d0bd2318a5f2c1a7222e3dfc8fd8be5198147ee0d3911706fe09641bd83812386158491091e59e2a1c2a8eec1f9185546a62b0858698570c8c18e810f0cc22b5c27b476183f230ac33241a78ec23dfc88b81a70ace0dfc12c91a8a37307e4260865f261946a61bd8381257e1b34534865d138d45b61ed84f8834f2bcc568859d034e44f23b0c3e91efe0dec5dc8760a22f21fc463c3e925b6231a43fc12710fd438628c90e0a17b084c10190a3228613dc27983ed0a89428e1018213005910ae35082350b4e10ac2f248c787d232e466043e9861e0fa4300cf7f0012322c1bd83811c02317a1f4c30f25f23dfc4638a75217a2b8c0fc8c95214605ac5b98df320a62e6c6c283e307d2289c30048c7a5f23dfc4639117150a29c42ce865b034e29a288bc30f222d1d861c08e01189918060fc9107226e0a0c30080e1012a1bbc3b051179efe42f4463837f04b20dec1c08e01189a159c366865d138e4cd2463c8c70d06296a463d0bd118d443e30a849aa1f7185425150bd86120b3e3b582cea1473dfc61f830f06fe4c4c5cd82590c7207c461d898b0d4247927fcd155180139ee2fb8e6b9be6192413d898a9b330a946cc4e09a5fe126a6cdcd8509be0c8a6a7c52d0a2625e265cc533238d323e1c092be95b32b648fe4c89804e4c4a0acc08902b130ae2608cc2985315843664c1f80a230125efc50f25b92f666a7860c834f1a647009279034e0e0417e837a97a311ac9834ac58ac62b121abc69f06ae46da5acc527022e465256fc11706452b6623282d50512022c6c283db0939222e16a888a95af0f6c2db4ac58a36161a55fc5670ad2312a55bc69915552abe312898a938f07e44e349778ace15a44bb4a958ace323a547c615196929ce35c8d9b2625296e2ac855d141630c2512d23d0aa1262e2ce860c92c315847fc81e8918f2abc98948bd896e3c84243486183f20c7226cc6b926260dfc01384d88fef195c123845c8fdf036c21b44d9805613646cf465987b63ffa2b5c015004e445a18ac3df221907a60c08183003f012c098400983d2007c85e80090ad61fbc18a41e98ad642f40f4801f0fee0c5632c83148ad74bdc00f83090ed61d0c1bf86df0ad621845058abf110f2adc0ea48618ab6443c8b68e7b01aa2b5a0f4c1e919110c5618a8a948ebf30c42ae431580121d7c18a8a0b0afe032c06b80c5096a46a4732855d075619d48db41e98dbe0e040f4888710c23804534486190c2221c18492490ed60cc408786df070207a41cf82d51a7631aa430d2f7003e07a4184876b0dbe0dfc3a183810ad62184443c3090ed64a3a430ce0116c907a6351831506121dac0f4456b871e0eac73280c51cf610362bf855a86b714c45ce42cf86aa1d0a0f4ce090661007e5a8835b0d4607a41849249003e0d6c35181e9059e31c463986250d220c243658b9b070231bc350823506aa43ea167c01f00120d6c34882cf117a30a2167c01f06b61a8c0f4830900120b3c5e889fb18550b3e00f800906b61a8c0f482cf0d220c24355852d13f62582167c691228a1aaa00fcb5106b61a8c0f48009003e0c241678c1f0a4a10348ee8b68881b32e44c542cf8612159c96d91dd16b216240da8970803f00241ad86a303d20c248dc8855081a15ac167801d003e21848b98381257a4b6c443456b80120d6c35181e90ad6231c184862525b6295496291dd16ad231e96d8c208ad700242b5835a90ff0d54196456ba5b6159c92790a317b10d6e20690bd0ad621fc56f8c95118e0b3c1ad8a730702296c8b9487f8ad63dfc0048c3f190a47ec5ef456ba17a15ac43f8ad3261631d243fc56b081a21fc0f48a71117e28941678c86944b0c2431292c523ba2db243fd0bd261621fc56c8613149a2b1243fc62506b628949628a8e8ad72d4443f840d0ad607a45fc88cd059e0c244fd8c968ad7103485e930b0ad5296e31c869f06ae43ea43fc87f14b607a418491dc94b70d6c43fcb51081a002452d81e910fe2f6c44a846b1cd60b3c620487f94b607a42b3840d098a49ac99182cf22aa)))) (q (q (ReplayFast.packedGroup 6 0x3041cc4af3951a097c5794b4d823a00b2186c30b061a00b258ac3111629215603280cf10a92c56189802c952b2a545a64b138d921b3c34b8b4107062dfa4c2d27513090d6e5ca8b5d06b630b2580c34916020d32581c02f24320602580c1a107311bb65a2862b168117a62f486ec95b3450c016811f09e528fe053849e947b1a0c1a44a3b960615b4580437187060dc24c2cc0f0ada306a4bbc977130a15b44bc4a1b83460d1a505cb130ada2c52082c105020e1a124fdcf230305256e1898348928b07540bf49198706483a42ac063019a0e641a346d18136060a1c6c38d0da11bb63768b5a8bd3251428989450a5a251a2b5c1d90a1a15ac8d580068ad707642868007061e21542b586150b2e163c0e481c3262600748b5456b83b214340038a1b069e15ac2f4895b23b117a60ec850d0ad6286c003834f1a564b2c634456b83b2143450d8007069e282c2b585e9123227ec51f49198a3a24624fdca3b147a15b4927456b83b21434505830f0ad634ac5f045e98bd247642fd8ba90a4225722b5c00703b2143450d834f0ad627ec5e78c6b0a3e26aa2b5c00703b2143450d834f14160c3c4fd8ad90ad6189461e8baa94ab0e046974a1b83b21434505830f143627ec4b88a549437076450d8b9714a52fb625c8460943707642868a0b061e286c96f8be195b2366c5344a1b83b227ec50d497192e2144c296897e94170c3c5054b97972e144c29685e913012e5e2f48c1716ab14844b9494596aa14844a24a1b8a1a0c3c5058a550a1a0c3c5058ad914360c3c5dc86ed05aa309c1cf4a1b988228cc60c4a0b86fe4c4c505826d172d27ee96f81d88a57286c4fd852b0a2a2eaa5dccc411356145463546ed96ca14544a74477893e1bb423b917096af14a45ab49198a6a24625b5c02113cd294e52985130a5a2462529ca530a42245a4b8cc150a4225c25abc53512cd282e0038a0b038616521a7cd1b069d286e60c89750a3e2e724fdc95f0a22260a43fca5f14d2145449041d9969633040ec47118bda17dc576434f87ee473427c84d10b2e163c0be917109390b3e12c8bec83b30c3c167868b03b24a6c0f88b6b10fe3dfc52a8c4517c21dac82a41d9861e2ee416781d903e22954167830f03b207c45dc887f16d627ec5f0834f1f0e13e21a7c87f1772076418782cf03e227ec5f0887a83e3001c2679313005630720ecc1d9000e2dac2cb41d9859e2ee45b581f1061e322400381c3027e07247ea830f02d60d9c1bd931306fe40141ca81d90c7235dc17d90690e2242ac153834e83e3001c0e181c9061e314c42a81f109e613e433a867f09a210141fb837b143601e41ca82fb0b1e476c2f28b5683e3001c0e181c9061e1a2c35c817d0ed60dec989837f03e20cec6cf84ed093a12d42c74c53800e3c1c1bd931306fe46945058573003a35c24fdcaf515b627ec5594bb99a562dae167868b17724a6c1879289059e2dac5dc4c498d2e3192622cad115b615b45688adb08422aca5b5c4eb061e2154003868b253614e429b837b26260dfc5398397072a00740158259208a307452a8485188a2dac7324c458b1a29fc25f8c218c42262a60ecf071a2615725f6c4650c212ee61878bb897c307e45348d9b14e12ee635c8007059e1a2c35f861f0a6e2ee25dac22f06992d5e5da833704a207d45ab4bb9800e1dac989837f234a0054136863905f64b1a5dacc85191e31a25d9c3c70865056625b8158976309546c6824e96af2d5c6f98bcf170f17bc6544b6b94de164a5b4c6991b6121fe43f82ce96af3cfc6f9487f861221fa5a5c007151f072c1c58f1294f30d7c65f42cf99820b3a535d0a3065529861f28b86859f0c3c16749e7802204c46494859950e07e457a456b8bf2189473541f190aa0dec989837f066e07c442c438f8ac2163a167c38f26260b3c2b5438f871e279a52acc691b3632124f3d2f914aa31a45c18d9b190a29845f68a85000e4c4c1bf826d04b22e5c0e189e70305295635c8a550c2a36f45308a6b0d7218546de8a8f14b62d2c53c8c189697366c547c08b14e22b6c0fc837f04b20a1a53cc61509c20f6c7044a618c2a001c530801d2625295652a8a7915b2296c5478d9b18d52a3e3128c3d14d22a3c5b24ad9989a321c34c86250d960e041bc825913152a3e56c84e10b6239aa53cc37b06fe0b0c26c4a559832310434c8a55184615b45554a6b8c2a127c52c84b50dd929868ab837b06fe46942b985751ae12956003837b06fe09641618b970aea4792519c62518791ac634e931689b30e5c5cb438f871e1a7c2a4868709b10e3e35c8007151e28cc0e5838f0d621a3c34e8b4b14aa2ecc6248c8318fa17e420d859b2295295652a8a6118fe29e45da4a6194c229ac51e85eb1d292d2e29e859694c318943008e6b0bf20d9435a8bb094ab298452a4a6f818a1602530cc210c02430c60e438f86f60e341c78b9694671ae40038a8f16ae1a7c7a08381072a0e5c5cb8a3314c2312434c84c30d9a13842b083e324822eca530cb4b14c229bc3129204860b0c1436d4b4b9b02312c34c84c30d9a13842b083e324822ed2519cb6b16d228cc3128e6b0bf246b429e8b4a96af1ae45478f4107020e541cb8b97184229546c08b56972f21540039313234a007406c84790ae6156a5c3c3e3172129e61f185ef1d0d296e2628b968c0317ac3118e6a8013) (q (ReplayFast.packedGroup 6 0x38c0db875300d9364634786c90baa1a8447848998f1e15a42b388989b133dfc1ac878f01a2033c0668d8911fe15fc44d86a111e218fc31390f69b13019403082f704a934161fe8ffe913715a4455478f8f1e226a669c6a106aa3d8a622c06500c62336340867306991e3e7bf88cd0f1e148434a8f7f0d562332613c98b03ea096414d4b7181560a8258dc6a11ec52c063098af187fa39822b2c0a70ac928ee30d91ee940b18646694227834a089a04bc0e1012d27ee30d927c8ee3040c8bd46e581ba1b92234c08308d11ab62ea87710d59251650283a6909b178c2f085a78b4e45fa409c21120a11dfe0228078846708cc2f0476f8b7e4a04725452984d20df2291c2ff0a0b044c18f44a1898a04542714471857e3642203c31306221a847ac85a10856392c5b88b1486b73e9476f81431fa902e606980d50c7902de3448613016e085468440b78c2607cc05b80a70422468205bc1f30c261a2475a91cf0c9e188405c835b080602da1adc831255e01ac409869124b102e630992910c9e3ebc969849a816f184c0f980b71c1a195c17c85430b1e165c0e1916a816f07cc2038613250247948e780b708062f542e385bf0cfe1a0433984f7023e059c0168063019a033c1cc80b882cf021404484a0816f07cc8e784070a8e02dc00d806100c602fc066813103aa2134957806b230a1dfa05bc1f323ca473c2038613250202dc2e385bf0cfe1a0433985a302ce0cec01692e715e215fc0d191bb01710cee044855c82cf184c0f980b723ca473c0b3849a855f428477841678c2616fc58d8eed01ae41fa05bc1f323ca473c203861325020fcc4a280b70cfe16842dd816725ce157468284790afe067c0c1416784ea19cc340867f128a10cc0b38577109203d42a3848902d60abc86a90ef21be401425683c10a96065428242af855e0ce42bb88490a8e127c7968feb224a21242a38a3b21fd0abe2bb88490a8e1224321810d021e0abc5ae833700f20944175839901aa190419d90a520fa0ab4238433b90922c0463f42af8a8e0d44118823f048615dc424849f0caa3fac0be864121fe129451d9059214a3fb4785903501020abc3b741679a0a27ec58d40b7a3ca02dc0f986132502101c8e783f3128a135c2ae847925ce3a5430985c10afe46ec069813d0c82462a05bc6130b8207d48f2835b03e60fcc74a8613250207cc20391cf07e6251405b8103027a2fd205bc1f307e610cc8f28613250209d42e08407239e25140108689162a02dc33a867b0172059c1228239172d059e967816701aa190432840b99b120d2a05bc5770c2617042a38689016e2d746c6872f0d0a0d0c19d906921e23f5487790d51dbe173c2818445174902de30985c10a8e184c94082750aee448c77680b9049208ec32191fb0a461d7406981d5016d02e680290891faa43bc86a90c521be152c05c45238c26448c2bb85470c8608ec12491fb0c823c8c05bcfeb188a28ec61380b686b7148c1ad87670a5147ee309918b8caa448e122918a928b00b457f8085017a031c4a2511d847a0d3231ac2eb0c6a1952238d0a5223a44c4897907d2246173c1e08470880f184c203919ea39f184c8e751e583e61a2494d4019810e031c0648167003107ce309868903e646b61088d099a1217028d2c5a11d2b1a8411a8bd281d303a40564bd58b460fd42df4b03839632fa580ccbb13091b0e06e86c283e7184c32b8df905722c042d28205045e0c440f94b0185f2184c6fc82f705d641fc6d38b0108120fd43448b03023e45d474a8bd4a32f07d43b34bd58d7e060c90c802e9607184c34486bf0d6e2f54581507f8b8e16fc11c824520fd462e1a382390b821a04339834aa2af1694102822f03e5214e290853510a5340e4b3853517252c0630986570c26340c2df86730d02171c6fc82f705d608e41228b009a07184c681865698931a4462445db8bb61a128a5c1cb030d445e2b08590a203150c2cb4d03a32e184c34486bf0cf22bfc6818b02a17b06941cc50b18d421792855c67d069141fe3408673160141ce061925695ff014c098421f843e2bfa82ac3071acd411612f8282a073412c7a9827f21193f369058a749f7b3ef475c8fcd1d351c3e903811a84471c94111870ea05b100c2514fdb87ea134427b4fc384f604e27c1c08706fd3d9630985c09c7741fc71d90388a5f02242974f4f834a0dea789c11d03093bb691a8ebfa576121a750c67517a50ae615c82729d2b48d42404e09857209ba6d8d0471e9e0a048554b1780aa16fa111d203044609f439041e783ce09d2582c25f22b91dfe689877e8a5f0f2401645298a5e2c142948b168a5f14942974d139a263e0c75081471ec935de17882a09a27344c757814d1f85344e0a081431d7d323e161827699132bcc5154b3f967e00ba641c3d508fd0f461a683d1069131fe9948c4d0ad231d263ec67f0ab929be0608a6e98931a6462441a7855e0db40d34c718592190262dc3830741314e23d849a988b41cc8588eed205a1d947ed40b79e16429485f80b720f9309e81a9101073a42fa60ec4d715071564554855c94b7296c5418c2298370e0c5884affa2b60c3457f42e185c20d3260ac6a1162a1a1257fc11d06592a5659b8569165511c6303847094772a541c18a3a92ab462c4aa452f8a5e2bfa5f0cb5b07062c725cbc34d172b042c3424b5d8186) (ReplayFast.packedGroup 6 0x32942f04cb98cc20c722d9c38123bd076e0ed8cb909be3f4408b90750d1225ec73885b2a0eb1a1c4c14fd18d0e1a34568868d1a0714b449341db8d161a3455a81db0d0e1a2c68185331831340e345896683b71a2c0ed8c0e8de30bbc8c141db83b61a1c3458d031831076e345896703b632e4344866b0cce1a1c34586bd028a053c0a88c1918223bac52986f1182638ac6b48da319b607240cd824b0486092414d90b10bc210b41628eda8de31a2c3438c1919721bc20edc68b0d1a3f4483a852d13d6044c55a418983b60a9c0c450758d0e1a3483a507b804a10da83acad10d0e1a2c60c811913fd4166344868b15ed415634486870d1630e2827c5f1133940d649981f9133d40ce292852d132540c64fa81171395406e087868b0d1a324c6ef4c39986a31042f58c3a985f1a243458c390be217dc6174c398d121a2c61985ed1871336650c85eb143d32e6343868b0d1a32e4568901b18310bae175823104a932e665c852d0d1233644bd85f71301336665c852d0a4a1434343868b12f21e1c3c48cd899731434344868b1822221444185f7182e336465c8c0e99b31af466c447188e2193a66cc65719b2165a80dc11713053fce296897a9fa31a2c3468927121204644b34f598d420d4279bc35f268d3cae1b28734917f0b3445f43d587aa155c2434eff8d162e5e1a4834d03422e5c09f4eeb83f239da75bc26b06fd1d8e00a87629d5b012c0584afb8b4218642df83f3011a3a5251ec2110c360a82517c2111027186c2e047c3880613c2238c4bd08e11d262098537081d1c7e180831e81d31a2c91c4043808603a238dc05309e11c66312860c8e07186c40942a3897a046a0ffc70303fe0a8a38bc6190b8d10961aa84248e0705cc15146ef98ca269428a8c3a85670acc11546dd8cea28f2001c4af00051b4e06e806e88cf0d6411a824e87130f842d9433da4a22d8a15dc2bb20ea172c83d42bb8b9e173488a42a39e6e05b479541ff82e23fca0ddc8e50fca07e4407415380760a040ff809682370b2431e40f79fa2054c0a38fd4807306a401c84ef0b2d037e013812a812b367c13740399fbe046c0a780df0da63d64045914b0072136c2c1839b01ee2bec7ba8a2f1d5a4a7497c80271d6e062c0dd87190e3e1c5c91386ef0576059404a80930a92122413c86dd1dba01f419c833d1dfe3bac233838905461d2466087c285470a8c159826f1d8d06fe77d854b1de9046e06f86d31eb23f7c01c84db0b060e6c07b8afb035206fc38d87030236413c07a8593253a3a9257dc5830736037c7ef80391eb2053457d81be9fbf0d647d146dd896a1b720decafb03793f16207802902553ee61b091609eeb14e43594f6788ca157a7acc1a90b2e13bc0b9816f1ee933e604889208e1f004c3874ce3819637842c04bf586b20ee2369c35917e9050615686d281ef03dc0a0470f8052103a0a0c18d028205cc01c870f03792fd65fa80f103520ee25fac1a9009201e422b859694a32fd40cd8180949f01148c74a4b808a04c2524c4b3079e10da523c3d70aba15642e18a4587922aa2393c61319c51b4e369872694873cb41264a398ae6163a1c6c38d22e633e41d849159efe1f4652887d1198102ee02a80bb04411f465228f7f0fa229423e9c05504411f462908914865f0cbc1ab8a50865f0c1c1aa87d114960cbc48a47d186aa0c1c3e887d30d4208d41a4834d0342239c52485f70bf6293c51c842b1486084c59790a2948746443a1824f05d60e62197c5ed0bea17c45248a39149e0854309832f0b82171c08783fd14860f5c8f68a4694af049c8de43d78cfe15642ae83d71551245e52b891b0a4a245a785ca5f14ea149c4904a578a6614b452b487f94a621fa751c68d20a939861ac82350d4242c42f084bb0c7a0afc1c883b09b23450c2784d8984b204e2613c393076d2da610a89ba93ab0d4c8de49bb86a6109245fc59d184e16d244dc0550a5d22661df80410db5059607c818b02c920ae032806104a51d4e110825089ff0394037431b863619920dbc10f19d9065e27f8cdd1eb206dc415819701a203342bf8d890f1e018c7bf889b117e1d4c44c83591fad2266030814306b23b823a9c9bb00ca018c3a983ab11320d424ddc0631d4626ec7c281471ecd26ee0a1814d1f8922fe3c780cd017e018c0ea88431d4606d47c281431f8920ae27f801b001e04c4087850d01a203342bf8d891efe202c41580651e0e0c3c5b488be91330c3c415d1d510551d4e032806313760d1a27fc4ff1982398427fc78f09fe3d6428d819689ff13fc06880cd0afe3d643c7806700c615a47bf8fdf1fda3ee40a187a289ff006c00781310f1e3dfc27f88ab0ea6330227fcd9111323bc406880cd0afe3f7c7bf878f017e018c27f87a30a363fb40a389d5206913fe03380631fae43bc27f90d69de349543c74d9181a203342bf8f069b133dfc6c48e611b1222ac3c7851b0f4536266c88d890e8a3c2c06880cd0afe3dfc778878f00ce406c81881b50f45406e6c490329b2336243a28f0b01a203342bf8f7f1de21e3c05f80651b221e8c0ea81b5203536463a28f0b1efe36427accf7f11553c2e3a2878f0d3e226a778cf7f10853b067eb8ec11dc11ab625781db0d593986730878e9ddb057493c4d898f1e3bb46c4489fa222227a776c7451cc314643a9c5330f1106de7bf880a80db))) (q (ReplayFast.packedGroup 6 0xd5c41788f30fca0a8c47285eb120623f412f84ad065607d411c918311021abc40d42a380b2096e1aa830711cd06fe02c81bf06c638b20dfc059037e01a4677882f06aa0c1c11a8d3104aa094c3f282cd03ea411447e4059837e01a406580c91efe0164423825b054608d43a98b090bc50a8e0df8f7f04b61f940438059108e352c417835900d2004401188f305460bdc12b82210e4e23f431083c18b3e0972151cf7f11e6096c3f2808700b2211c6a5882f120623f4142c59f0c46097612f860c84b706fc7bf8059108e0d64034808505da37f451e82551206239411a85eb11e501667bf880f010a021c02c825b0c620bbc6fa882e84b70e6c7bf880f004a004412d86a1046a3d5c0dd8767003220ba12dc1bf1efe1f9402c8643010e23cc1e085ad04b623f416682a3105e097c142825d088a426a1e0cf7f0022008c47281bb044223f47bf87e5010e0a8c417825f207a172c4c542a3810e3a3212ec0310c061b4c3a086ea84b7105402cc39b037e3dfc02c80690196032405e8089010a021c48182a30fca0bec16a875311e623f431d8623217242d484190011e92108c25383c104be096c12e80dd006222944178fcf06820df23a9c01100461a8411a8f570ea50a8e7bf89030736380c47285eb11e608d435082a30196032406380bd1c460e047614e239efe18c46fb882e9c07380c3a64df7901e0214043839f0ece0b340fa82989beb465c14c4dc9810a021c6e44c7d888a3902610cdf71ed5225e7998fef02e23de23adc4a71c451a7630c8df4837f3dfc0df4427903a097c45c42bb84be20742358816837f06fc15d874d11fa1f9434e8631084d1a7644b8847037e0aec3a687e5184223cc47e80cb01920214043869d0c76240c31182d521063d2476b827f047a410a34ec1bf05761d343f288fd1842184c63e882f04be1a743ad823b1de91a76042808704861a7263ec0cb010e0df46388650912f06fc15d874d0fca23f404392f906b220bc12f8ecf037e0aec3a687e511fa4be4417825f184223cc06580c9010a021c44b823d082a18ec481862321063d1c1409040912f06fc15d874d0fca23f497c8427905e097c20a8c2111e623f406580c9010e18ec4818623084e427215dcc210196032404382bb237e4be417b82ed11fa23cc417863b12061f9412f86231daa427412084278b9e418215dcc21037e021c7bf88fd11e6380c30982ef0fca0aec2e0868106fe20bc12f84270482092c63e4427819603240438ed10b96190476a42bb837e3dfc6108e0305de1f9447988fd019602240438239048e225c12f882f06fa31c415d862b084e173c77e4e8d86fa0e046d24e03819202f4042808705f6186c108829e98fb416c2e7908498434ce40df48979da2173c763475b810a021c748875b1d1e09ec749475b84fa09fc7624759848617923a6c085010e380a211d0630b9e42d2151c677216506fe7bf88e5037e240c2f588f30d42108a0dfc1bf0196032404388fd05461d341be882f07061d641aa83071a621f9412f875b046a23cc320862b21251d6e063802104151d66043837d105e004401187590442091c86f4759810a021c37380870fca06ec12f903a8e9b0e6c06480c70e9318c41cc46afa0a611ac8a58896854723f406580c90022021c011884725f20bdc6fe882f0fca097c15181bb0442119c47986410c564102151c84725f220bc6fe87e504be06fc47289bb047a4cac44082a311e630842f1469d847a38ea2d9cedb069912b647285eb12060a8c440846f8c2a308432742a388de45cc151446f8112021c84c85cf20bd0a8e24488e5004a0044043889708260f9484a85cf20b906fe151846f0c6206fc2e584ad0bd63dfc481869d06b216cc9a3469d905e211c1c191de8c63021c37944ad9efe2392237cf7f11e5109e76386071d950a8e35082a3084708d406580c91fb90a8e2118ee7054606fc7bf8089118623f445785031e0211ac7068880884702242ae86750cfe4bca151cecd0b9206fc06580c7011202140128011084e11bc7468eab1dce15246f0857f0aba19d433f85df08463aa420887490545108e1e084a7087a122c3a6842288df3b3406580c7011216041a08c7d2161109e21380c7004204fa213c5c9037e0224042802500223a947468eb11d56152c256819507821a7423787590eb649cc6dc8427084618c427d8439087a3a647578ea909de104234eceb101123aac752854b0d3a38dc461469d8d3a022475580851d1a0094008848909163aa420786af08253bd60438ece9d9b032c06480c7017a1a847664ed9810e0df2766c2350bca1a04761cedb06a133be0438cee9d671f8447b825f104d3a467488ec305023b320dfcef520063b640df8eb306763b9e06580c70b013ace33a867f0d06179419b8eb3010e3b447738379222906fe7598089037d44561b6882e9deb44547bf80891dea23942f785eb10d2240c47e845d011202148c2918b8c2a127a8c2c02500222204209917388d6452e6f088c28e9300940088e0d08c21d2422e41bf8ab606fc461511591e60d7476c50ff85de437e30b86569f6f100c7db8a04a1ab13542ae50a1893e119472e507f88f215cc2af507d8c36102490f50758b4a08245024fd18bf2191a088c30302220c7a738c0ef1b192ba6343868b0a852b9635e86568e231c4457285f115d103960728e0a994b) (q (ReplayFast.packedGroup 6 0x200c517846b0f920e8c0e5812b0f561f9c0488ddf1e350e8e3f482d50745001606380bd0e82073c002810f192500160f98005063e0bfc31885788e9b016445d85f71165001602c81f30e820ac40d480050e9a1df4419887d0be221d42d08a2f0e0224523bec05908d620fc47b85f111d20e9c2d082d5145e1f7a3a6c059107222ec2f888b50b4228bc38087d4800b1d343a0805903e60224043877d11ee00142f8823511d11df602c81f30efa427c400c521114d1df602c81f3017a06a40648089010e17c43be83a7107a168451782fb0f9a420412f863110211df632289c08e9b07cc3a082b103521df43d0878d0f061e74235831f074e1984322860a8e83162c0e587410e9a004401082b7025607cc02c8ddf0fce1fe42fe878102261eba3fcc7a102261f023f3c53719bd1d360088021056e162c0e5812b0562022404383591ede3e4c7d0874d075a0df47ce836d103a205c23588248e9b021478b80891f42021c7c98f990e9a09f43ef87d508d624523a0c01100420adc2c581cb025607cc3a087a10f82044c7ef47418b16072c15881a900b217dc3cb87bb1166044c18f91c505fa3e0c40f458b835201643a087e70bee1e5c2c588c48fcf07cc02c87a11de6232a3a0c0c7017a07543a080850f27186c8f447418562016406380bd03a20adc0d487410fce1e4c8a4889c8fcf1f9c8b2878c8fcf004429992d9213d1d063fc87770b1714cc2c543a3874e1fa20f9c2b70e82200470680c7017a073c0f9863b110a0b3415881a90022021c932810f07460df441a886b0fce1f22435c089010e0e9c41c883b0f9a204441f81f91bb10e8e06380bd0e82073c15b8801002207cc31d88851c1a499408782cd0c620e040d483a307421fa21d1c86b07461f32442c085010e1b9a31dc011004618ea400c1f3056e004401188011b920882400c74103e60adc0d48085010e0a64400810f0c621f9c3e491d50f951f9e43587e918b61f9a435c31f05fe0c8c0fc881e906b1fb48ea88169003383404380850532031c05e8741039e004493247538a6e13ca3a0c2f703e6004401182b71bfa08843a041f3a39e184c06380bd039e383415b82b10352016406581f30cae4a7c1668faf07b60ff41d3877d107220d4375c52d0bcd15f602c883b0bee210215bc2b1018e02f415b81cf1926049c08780590afa1df441c91ed106915f615882b7018e02f40e78c93021e049c2be81a918b515f6677805910321de48f6881c8af3016440f85f7104d0ade4dd801116d207d44ea83530562016406580c7017a00942bc81d1024e0adc2be86eb0c2a104c3a9886b1002222445c905310dd21ae44688c920a621c2400c059011202142b38cc11cda21aa3a9c7971de62312375c9d5018e02f42bc81d1024e2da408782b100b21bac2fb87a11176232c6f48892856f26ec72182b68e9317b42fb88ee8dd71e5c45988c51bd2223a2bcc9d513760d4c0108011039604b43758b690af11bae0638021075a08e41054579817a0ec41c08579176208d437588d91b4a2352375c0590bf617b442f4579818e338c43b42b7819202240428dbd005e0eb4111823d0166195c15b42b1818e02f401080111bc20ac40e7812d13aa031c05e82b1039e02242ae86830cfe19d4336855b08ea008409f8de10d6e01640658085004a004404386eb0d7e37f430e861b08260bb414c83591cc20d3421b823d0af11bae15880c7017a073c044855d0d0619d43368021027e004435b80230d7e1bac30982210e820eb494247418196032432a84670c811bae06380bd0562073c1ac80bd0562031c044855b004204fc2ae86750d0637846ef8475002204b402c834b069a0e0411a86eb1f4a1c9e290852d11091bae3cd92330f410ac66f080210562279a2bccfeb08be2f0442f42b18192031c15881cb004a004400c8399011215743418675004204fc1aa834a80b301647bf85790562230a358cde1010a008400886af830604b22bccf7f0af21f1c6e781a91efe01648b288d08af33dfc47e8f7f0f4e016446881af018e02f40b581d10d5e0214043846b110215e47f886b119de20bc12f87e50c3a36d2358c16b0f4e0084008880f0256044c7b445798f4e23440d780c7017a05ac0e886af0a92032c01080110a9605744178cef101e04ac08985791f091abe0b58089010a00840088ff702ba1bd44178cef025518ee17782208c07158c2c2440d811202141fc849c8563032c063808908190a8e12f898a837f09fc13e8f8a80b301640658025037e45fc3588436837f06fc15187e50c060ac431888471c1a220447e882f04be18ec461846b105e211c06480c70112021c1cc8383212118ee044855b115e15841c18ff48c0706fc3108e0d110223f445786990c0640bc46146038112156c256c5610d910a8e0df8e0d110223f40448dfd05461884256855b115e158440044ad908e021c461846b095a1bcc41744ad870612b2151d269037f06fc30187e50546021c0428dc3120623f4312861b0c3a239444091fd1cc211ac1eb88c28c07021c1518d4b105e23f46fd87c71206032c064808500420044043825f0c4a18f47fe8f4702ba05c44618f971bc204b2151c0c9018e1d2415144ad8c4212b48fe88e4895b086c6fb42a3908e021c1be882f11fa240c1c18d2f0d3222ba0dfc059019641ea02cc05906aa0c1c69881bf19de) (ReplayFast.packedGroup 6 0x15f67d9848b1e3915e64b889a9192a149c61f4427877a357a1d1cf6d19390cbe7458e5f0baa378a15dc63b053d0ade15b85cd0b9e398a15bcde70b963752158c04f20b1086e1e4841083e703c40bfc04900f105e617b825680b3049c6494039846a0952002c059010a00140f982bb056e00e410d81790fea202440186b10be205fc3ff87ab0b42371c517825f0f91086e01c8005043633bc40e86b11b9e27543d684271021086e01c82bb03e6001406580c9010a1fd44018de10d6206046ef87ab0b16371c303863d1e3d00e600280210022152401c821b1b9e04aa01cc039056e0aec0028059010a00840088cef104e20942fe85f1102a208410a808d1796205c0c183fd08d61eb409686e68073152401c817904370014042817f057607cc1d182b082f3096c15b403985760014042803902f2060c3e0417980720adc0f9800500b2021401080110bfa17c4357808502f2060c3d54179824e1ebc3de821502eb0ff45e54039821e0d9c15b82bb00b20084008816b02ba04ac096821b081a15e42f891c502f200e43c180910ee900e6206854902ea06bc01c8b69065d00e610d87db0fae1f342d08039261115e63f08eb30dea21f2206c61908190ade15d80590196032406380bd0e921de467785790afa1d3431885f70f420adc3e0815d0eee043c0ba884106be0c1c35082350b6505d60d681748eef0aec2be874d0ef233bc2bc80590c6217dc15b87c102ba00141aa8dc08c63016470287968afb0aec3bc8cef0af2001402c80851bc21ac40bf877713aa15f43c385f70f7618c43cb4787810a1ac40bf87a10c621f023bcc2bb03e6016440485f70ff91dde02c88930bee223a3a4c0590e92237c2f888d48e931d2402c42bb800a373c15d877903e61ddc02c8de125561fc2318c1ad07361ac46e383670c611de600282bb0d621dce1aa91bc8c631ac406480c7010a04547b4836d073236b2213c00519de1ac46f088190ef204540d683551ef90cbe41f883910661c9c40842bb800a383415d8631065e1ecc677842714f220fc41c88331076375c408442794f21f32197c0051c1a0aec3188cef01121ecc3d48427065e1f7c3ea87750f0e1f2a213c773084e1e6a3b9c08710de205c3c1877302ba06b47f84427810a024421387b10f3a20940d6815d1e49109e04280870f1a109c0d68f348f63024404480851bae11ac3bc81ad1e751ea63db87ad0f761ec43df8dd70f511ece04280870c2e36d23cdc0891166207c3cb88d90f0f05740d6846b1fed1c9e12f86f48c6338340f980050042004431842bb9c1a07cc002802100220aec318c12b05610aee15d86131c1a33bc10d86310e4e1eb43d887bf0f52097c23587870f72184432f8e568f0f021c044821b0f521efc67787ad04be184c05e80110e8201e43d78ed308961232393ccef01121c9c19787df0f9611ac0ae8d7d1b791c9e6778089010a1c9c3b980910f0e20942358cff1b791e1e0ae8d7f1b791dce40b825f10f11c9e67780870dea205c0ae8d751b791bd60448085010e02447a28f2908d60574412463199de021404387b710de1f54048842719e636f215dce0d03e600140108011025a0ac4677821b05761edc3ea84271b8d0aee00281f31c1a0044010812d056233bc044808705761eb43d887bf0f5211ac12f8355210d0aee6778005010a371c37386f50576224443c88250fbe0454048815d1e210aee67782bb08d60cba158c7f50f561fb4401846b0dcd07ce1588319000a01640448021002218c46f081f302d604ac37387270dea18542068b3d0f2e17ec3c0472783e6044c02c82b10c620044010831902d604ac00286e7213e378400280591c1a1bd429987271162232423588708e4f14342cb46f58f1a1e0c235879c8dcf022404286f50b163fdc0b98f2e83e7001402c81f31b9e1dcc29087b483e70ac40028059010a1b9c0f9817f228247c40fa92f10f791b9e1588005010a1b9c0f9817e8dd714dc2cb41f3821e07ca373c059010a021c3dd8a0f22821ea40fa86e68c630c64008802102621e1c002808502fe377c02c87270dd60c7c17f92870c6220623c3c72700b20014158831900220084098808502fe377c3cd87870ee614b43d9479b9c3622423c3c58b1b8e032c06480850c0e3c7c19181f525e21902393c059000a1c9a2c5c089010a1bd47b942b1800a01642c582b10e4f0c640088021026202140bf8ddf213d0ac602c82b10bfa17c42c58727056e378418c8021002204ac3c3909f0fd2044c3ce87810f3602343f3878b0f06387421047e98f5e1efc3de808d0fce1ec43dc846b227a1ed23c3c7b70f1a1df6089909e8e830ff468e8e068e4f162c02c82b10bee00143cb909f010a043c089817f0f75162e02c86a30b161c9c3c346eb8f2e14b4447458b80b20ac42fe85f70632008400882b70256162c3cb85211141162e2868cdf10a61e02206c40302cd0ade0028dce856301643d08801000a07cc042810f02fe1fe20f9d09f00b100160f9800500b21e848a488a6800b0adc0f9800507460ac402c8089010a17dc2fe85f1081a1e5c42d858b111e0fdc24e458b98860162206c40d0f02217c42b85a126220f6c20186eb109d0e8e02c88090bee17f42f887fd0fd602343ff400583e60adc15881a900b2022404280210022162c00288090fea1fb42fb85fd0be21ff43f587ff0b42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33740a548838266220c45581331b3e220c44a91bd021e3772441cd9f1ec61a3c355852d0a42220a6cfc837019a02fc03180611b3e07540e78537024e052a6cfc83702661dec06880cd00c601841908f710a6e1e3c0da8fbf1b3e22ac281857f1d81367e0318061064214343a28f62906f20dc09992af1546018c0308cdd064134ae0938b0989ee1a0c196484380ca018c4118346906f018c0328347070206a41d0877a906314f40cb477b961220c44218691106e34ac290877a9a5720c4355884296133dfc4218ef1106d20c641880610a7a2c225fdc05317f53386784903f2235308630c8e9e968700a400d8773168610920b9c17318412b4e3148ce0912f2d1c2fc8b0c82e7225c0b9816d1e4d2a6e54d8d2b15a5364e0488f1c9907186482845578aae12d46414d8b818e33bc1cc4d7f8a6e13e26bed14309ed35de1f2849282a31c8c0a84d758d6e1a146b7c4d709aa00b26afce331fc9353e2cb819f0b1d28b64d58b47145a2e12287d145192e31ac2878c4096ab144c5aa48d789ae043206ec08711ad000e06e80029a5715b45634cff950e483c5404cf38f72244408c8930837f06fc78e4c5395022a1c2f58a7a87d70fac6294ce392aa2eec28d895e98df195c24f80ed18dd337e1af8b0299271a0c26884d32146285a639c95513062eac2988c5698e319dc34085e098df127c75e849a9863031406a81ce985f157478384b522713096269812a941f134c5074bf18f8619fc5024bc1845e094a5d6c381235d2e7e29384a0812f025c9269262972b0bbc20a4b93810a0a625c3c399057a4b3a5abc02102552cbe3128646962727ec6f74b0980ce11844184b05895e43c2566c201041e00b2075c0eb039d28f651e9031022a044c5614a3d92ea244c08c89328f771eec4d545ff85fe17fa516c1ad18b5283e052812a93e718ac81049e782da316a4e4c211256127060d98c5a8e930e0c1b9467d8cee19bc33e86830e91141e265856d0a0d26c60da8c5a92d711ec86a48e78cfe239a2b5c5ad0ad507662d681d8869f14dc1a748c58cd62312497c61d25051eb630e87ac84474894111491f985e4152369c0310da5245e25b918882cb05b40b24019804a006248ac6171aed02ae0be80aa91ef19c433c86370bca12ec35b9193023600ba477ce350d6e464c01748e9a0422c4a473c4d51d41237e87091ca9077004c597401980220062295c83b0a552366188935091ab2e7c2b48bac91a31cec24f48cb825604bc0298d0e9193038488544498cea41e221fc6130c6610b4981443b889210fc221843b1ddd1126857910308923bda462c6730d0219e43a648bb824a047c3aa48b98c320fe424d4659898219fc32c84e0916b188472848b38a7634aa458c6170201229e43c8006914b189c32348a185ea071c1dc470788c61c1c23043bb833e0eea163c5a11eae177c163889290bf217c98e489d82ba154242fc85f1599224e25e863c912336ec447c10f030122361ac8cc6911316845024885846a4ad243ec383257d21e630e8eb490eb1a247f443898bde166c1c44871822a4972437c4031f5d21ae08a8eba90bf4524497485b8c360bb4968484f83f234da420d08f1eaa09f4856483f907e32a43158caa907f18943138ca6907b0244144483b907614745ab483b907614842968b9290772544289895288e311c432b483981e607520efd0191f8e051c764414183be050241acf7f14d120ce65c85b4904f18ac463482588ca0bca213c05f084d208617a83b8903f014412943d9824a13bc1ec481d80d620669578aa3198214844284817897a31c2038c14700e1204634083130622392c7ff48098f8216ac8d380150255180e28b860290070fe438b480181b645fa3ffc0c3123d1ff61948d788ff303ac05747f58306012c0c0475b81061d6a3f8c3071d4645b23f6c61701d102ae075804b01551d3606d8432895f1d3480b84af0bf617d464d44afa02e12bc65146e18aea1562257c5ad202e2e1a213c427095e1b82373c1230dcd1fae2688e948edf1dbc9408b7d1c96467a3f4c61725991f8618683308fbf170c34083308fb7101427b44018b4210023ebc9bb00a227523eac1ad07411f36863908d06da40223e5c20d08490d4e18389bb06a638541d846e784321b9a3e4c6851eb2042c09f47c18052005c09547b98f72045408b89c88f7327cc0898ac08e471c8c3dc852d0a66303a3dfc08900ca0b1c97d47bda0662fc23ddca1f02262bd23dcc72318ae1c8c2938c188f6f44a432290ba8f6b311c2b48c6e8f672afc639435b89ee15020a8c7b3132e25d4287898282970d6c0a58f6102a23a9a0a5c14b028a3a6a3d9c7b31a9e25aa3d9c525238d1ec617883b08b6701f4152827d23e50c8607b85b282e30bfc0fc8b0504be441c0b883208f5b1adc6de47ab8c4617cc32347a987ee13e23d0c3fd09ea19fc7ff479d8ab215747a78c308f37086409483308f2f187451f478d98fe1b223c3c6810ce60d223c1c2c91b251de6030845715b11dde24a85528eeb1874251474d9362362c79f8bce8dcf0c2419845db806a1b9a2ecc5d90bb51d266cf82768deb12ec21b410982122e52373d20900dd08ae904822a8d6328b46b743d5896a0f52357c4190b1d10fe886843f1e0918ee19591bd00a204b2318c52d0a6630922ead24b16f116ce8118eb902963efa2c5c9171e15) (ReplayFast.packedGroup 6 0x21f45eb893a9afb1a2c35b84cf1afa2364092880a9b2f4aac6cb4dad85ea03642168873083231e26cfc57310e5365e91b897a9b23196c6274d83846e42c25a1c6a1060e00145a18355046a0f426bec68b0d6e133c46c84f707fe0fdc1f68c1d005935d64ce914918b935c61c9813e8cb7196c6604d6f88ae13da17dc235068e1a841a4895b000a10ac3f9813f00ea034c060803904a6215417d44dd87160d6426e481f903e04aa61bc74304261f2c346830f0d7200143508235069a20ec0318755186d354e18389d50f46040c1a64ce38ad24082669cac905fe14144bd47a38f4626ea627cc4f2292264264cc2d524c1086e07b8797203e015410d4c93839a2082639c30906be34c25d0d27b154d235646a85670ada2e82622c0a70305305642e84f294870bb4521924497d719143654bcf8c4a024a5bec03522a52d360d98eba9637133c8ee4b158ece2c32589c8b1000d2c2e4a2817a960f07e4089832295b30f6c0878d52959b2f3c4ae8aa3a2922ea253fc38f11390cc60ae8dca843313dc19884d309a20864103802c94d72e446f68bb6917b1a2c34288bd09d2126a530ce971ddd27be7a690dd091643224a9d2931b99248e2b18588920b081c35648ff954e248c2908a9891e32f0c4ab8521174523ae8ea8aa691b735045f580f691a7094c469824e83e7094c0f9824e91a703c403c40cd819a2c323f5c67f0fd522fe6f98bcc91772f0c455c95722922e8a451c1270ee5227e08a8904885f0bd4217489b839a165a44ac0ed015d000e0018d7c81bb000c06e4883800635d2433c0031add21760018c9290ab000c566485180062c4a421c003117511c600184708787000c1e143d980060f62408c00310211f8600187e08eab000c3aa47f180061fc2358c0030d6120de001889a8f07000c3c146af80061aba418c003182920ae0018b7c885f000c217481d800636421c6c00307191dbe001876e9033000c90a452f800614ba10fc003043d202e0018ad8861b000c18647f380062c523d1c00321451e7e0018e128f33000c6b847958006360a3c7c0031b2d0b9e00182e68f13000c53f4419800610623b6c00322d51c4e001915a81b3000c06c402d800600b2356c00322851a4e77c81d886c748dc4a941158232045449142b5835a0e9a14bc8790ad5077e3468307100104ce232910e821307e441940d185da03da066cb070bee2c2a05fc61d014e0a7a049c8bf0c9101ae23591fc80cf1a0c2ae4065973a29845e14063800629aa030cce318e500ee00191090ab209ac6b7401d815605f4095812f020e473200dc03b04fe07740498c990ed9003e00181231699002e084813e80073dfc030800b000601ac00e90fd0e2602fc35f82970305002e00780670016006c00e813106be20aa00ec00b00061e2417680bf001e01849158061003a01ac0018713030e126435f406180ce2074005800303961504066401d801e1a343c4800b05da0074344822100ca018403183a904a5018e005806500c64ad2035d26d1039019e40e800300ce018403581331a560342099c06b103a002c033806106be034644f845e80d7002c1ac881d07fa1e2400582ed00ca0184007801d0f1e002c001812713a9000e3c4800b00ca018c00d800f000604ac349806b0d263114005806500c64ad41c0878905ee019c8588362819f14843be406b9f820eb41a3400380160d7c3c482f701a2033c0328063256a26ec58d83810c7e01ac099800321f101ae3c4800b05ee23fc90788f08007002c0328063256a0d7c3c489bb075a0e0458d8133001e02fc3c4800b05da02a417b836300c2077c0358f711ea6000c77141df80ca018c03081de80070ad400143bd877a1ab23c7c22104a504ce10a800b05ee1e543c781330f2b17b42fb88ea8f1f002c17b821511b51e2603280610d2609523c2c35904a91d1e30a81008d270d6400543638f461e7c919879886631e3c198435d824e1e3c50b4197824e285c34184f280170d7400581970d2614343a3435d8d261e14005c7890d26002c3ca800b06ba1e8c1b18895022e0d5440543638f121a4c0058363112a1a4c98288aa8f2b0d5444f478f8d0613da3c4c19700d621743498f7f00d6219c3c2c50d23e11dee30d8100832f1e140cb877a86c70d8c418419780161e240cb83630f1e019403387850bc6188468b88aa8f131e14349850d0a7a14dc45588950986334c44a87a31ba2202a3c2ccdd0d251d1e58788a28d271a4c3a3806b019a20623a3c06b0e8e033442e46938d260d761ae800a8d271a4c030806700d61184433477b9efe4aba349c693019a2a8a349c0cd0d2601ac8a388508643049c27c41338be2234a07bc0a70c3a0a82066c06700c21182005c83700ce018400580cd0f0a03dc29b845f0266002c3d18837019a1e141fe879522221e640328063267e215207bc78f001604cc3d1806300ca0d1c1c092eb0f11033600581330f4648dc3c4400b8266019c03180610036003c44180cd09b604c40a58fbd0016163407b880b1156045c7b08f9f0a063e9a07bc06300c2003c00d84db0262052c28689ef22921fca066c883106e04cc3bd806300c2033444a889f01ee210a066c883106e018c0308d9f019a0c8444fc537032d033606680bf00c620dc0ea853700ca112442a84f1267e0ff434886ab0a42227c4514d9f80c6018400d800f0262)) (q (ReplayFast.packedGroup 6 0x1c6c27945e9800a18542cac58f08e2165a19ec05523a1068606686a311be068419e85950c5a330428e88fe8b2b08d4350879085c308d42b090210c42178c25c82e0867b0c640d080cd0d463304286833d0a561a2c3f584f309e21f040298e95081e19e4396433d8a1a08d4002852b0fd613cc278884312210b8611a86a11099068606688df03421a8411a8005067a18d431982e1198214343c7859509fb13f44928521156913f62898d0285c3033411a863311be068431a833d0d421a8c00282e1198214342f4878f0b290b8606688df034243fc11a86330c6a0cf43508005198214343c7859514a60b8427e86a512ce304458389ea8d4b0e0400280cd0d4a14844e881f90ece24d41cb80d91c1e333227ec51311950b8606688df034243fc66086a1067a08d431980050c6a14343c7859514a60b8427e88cb12ce27ac484c113035a2c2a465c52d12fe24a44bd44fd819a1a8446f81a1067a08d431980050c6a14343c785950d22144c29088cb09fa118c7ac916f0b2d232e06686a111be068419e82350c66001431a878f0b2a1a4427e8f590b2e353c334813f230608a227ec30f18e213f449a478f8f12165a2cac8770dd6232c23942e1819a08d431988df034218d421586a1000a165417080390f1e0f0c0d2859285c301d403b87f305c118ce319842d0bc5165606688df034210ac3508235000a0d244ad83470fe604fc03a819b0346094c2ca81f50a1a450246fc2350d4200141ac82f70fd2119c01c804711be26347388a790441237e0238359046a1a842158d53131a08823c8c30706aa252a316ca990bf62b2219ec2350d420c1c1aa8c37069a0cf41a441a1834218b44a38ef316bd18b60d09255229225220d0c1a1066b255466041a18d4600142158cc10d4a05440d0833512f218b41c087910faa27da3c8ce0f125518b64bc862d13ee06b462d8f41164118b67a0892b164213f63109258866b1a8c0a8850d0a660cd41c091af26be24246be88de866b14cc3518151066a24248d783831e8224da19ac5330a1a1a8c7a08d7d126e237c1c1935e8343330435181510d4a14340d086a10a3214844f68381066a0ce44fe890b09fa27e435c868b099e346c1eb868489fb0e04290851912720e8428c85210f2208d42e481ab0362498480786cb055613f4258862d1f9527f621580051afa27e64bb91c293db08d42e489ed121627e47a0893893f30e0c1d083830f2206ac0d89261201e1b2c15584b10c5a41c24f6c42b000a3d046be893912ee403a0d0c6a3046a1a84660850d02a227b41a4834d034204fc081810b09e527b621580050fe6277e03a83ff08c526360138311069235c41a6494b986e0d241a68b5d034249bc5d8433d834218d41cc40cd819a17b42fb833d18c645244d1489b913603624a0c57301b10cf635080cd0bee252c34885fb046a0cf44a08ba9159e26044c692a5182d25068a48940931b0c1c1aa8349069a068409f810302161d4a4a0c33d046a1a8406685f712620c1c1aa877d86920d340d0813f020646f219ec33d019a17dc3be84dd12822ca417f850513011df619e831902d61a844a580cd0bee17ec4a08ba916c6260408981ad0efa14b460b88cb189647144558b288efb17dc3be8980928303342fb85fb13da03342fb894b067a0c640b586a10d2233042868b550a42232c4c689df12820c3c2b684cb046a2ff43668621070231e47ac8417026a142a4efc4cb067a29fc4a549119d2a0f1c858433d929603342fb85fb000a0cf448889fd17d62ea219ec0cd0bee17ec48889fd17522604660852d182e24ac310869117ee17dc19e86ca922303342fb89df229224424efc0cd0bee17ec4ef89eda29225724efc5f7000a10ac587850d16aa14846be892b131a18845fe49c5949211724c3c6830fe6255e1ff8cac929703342fb88e7198124ae11a86a1000a31e42f0867f108613cc22884f691cf239c62a85211329239e2998519130121c68a48c16819b03346ba445f81b6117a17dc121005903362f880cd1b2d033e0e6835905ea0eda066c6a10bfa2d0c00280cf019a27e45d1823506b213742158b231aa6334a066c0cf0d4217f45a18d910d46001411a835909ba21c44ef80cd12ae148c54f83071aa6239c17d8bae91cf1adc4738ea290e30d6411a8871125613746608521130e227449d492b8d4228042b682fb204218846384871800a0d6435082350856354c26e88cb1dd2252c4e2892b10e22aea4e2c9c513a31484289896c938b137465d91d51631252e4f689c5121a17fc4e8489d899615b444e40cf9686033c4fc8b6112f606b462d8b231157208c7a040cf819e17f445542fb8ada39ec1a440cf9686364417d8dad17ae275c54880cf12952f5e17d8b0f0a422f5a6d6c2350d420c1c1aa8c3706920d345ae81a1039e0e6406b85810b250bee3508b431b220bec91b8dad11971adc34585371a3633ec46583d7020936b68a4896c85f708d4350830706aa30dc1a682fb16ba06840e7926f073200e41648c7908aa165a5a1cb431aea17c46cbcc590be245244cc4b439aea36445a18cdd23552fae0e5835907660e4c1c88dad07712d0e6c88d971b6a2d0c8a48b60968736446cb8db50d222d0c7a0838117d60e7a5a1cb43198214845648b2307060bfc1d0814f063d36d62fe800512da255c4bd894b0a6e10ac6be8bd7930e) (q (ReplayFast.packedGroup 6 0x1ef42f6863112711d860938c148e83049c695832d0d570ffc1f6830c8be317d410982030be117d6195833302460c322f8c00f061a0cb22bdc617080647ba289c1271fb6065c27984d30e250dd60ae837489eb187408044c794de164a1e3cc7d1ef63bda1b4cedd088a434a1b1cf2d04ad0cde0898950846f04bc78e40fb8b4200145ea85bf17a608dc07d43358d1216ec3b043158f0e002a182c10502590be6165858e83bf16847ab83c717a5075612b833704a104f617c841481f70fd419a40cd819a04f407d830503be0ff418a84090d2207542f88acb228e24b20f0c3fd0a6e07820efc30501f604f4066825b06c61fac8d283f503bd0d8e1b185f115410d8e55285f515d90c5610a84f4860b03ec066830507fa33740f0c0050af607842784305860a07542fe85f101f6033418a83f5234a23fa18ac30503aa17f42f888ff019a03ec09e82351ca21fac47b8d65098e13da182c1d50be203ec09e80cd060a10244be85f107fa26843128d17132614dc5fe8d0f13110c160ea85fd0be203ec066830507ea46944ac430583aa17f42f88959019a03ec3f581df99ba466a0eac13d060a033407d81df03aa0ff434883150d5614342908d0f18ce2f9c6468c4a862b18643a088e70d550c160ef813d03aa17d455141d5827a077c0ea914918c5077e0ea80fb027a033400281df07fa269c4d189810c56338c4ca82e18a6e381c2bd81e189a2134c32d41df83aa04f44d185f512b9075607d813d019a168420487eb0d223a541fa8a7d233503ee0ea813d019a03ec2f885fd03be096c55e8409152d077e95581e081f7075409e80cd01f6096c56040fb819a096c35180cd027a07540f0852d03be1a445768acf0bea2a94261852d1a4e130c576885f0c5614b43ef80fa83bf1a842d082351ca210247ab88f71d2a150c25d83c703be4c4455283151561078609e82e103c225cc2f8896e83c30b8406681d50a2617c4496894912fa0d5410a8333098648b207dc85f0b3e20144038ab109c6199430684e11b4a00fc1b481e101f60f7418242e183aa04f406686a1046a39442048f5711ee12ec0ef82e1158217f454b42e1819a04f42048363027a033472886a1046a3d5c25d88f703be24c40eac7c90be2075417047ff84be3c5430747dfa62222e42cc8f0285c3252466041d58fbe0c6409e80cd0d121a8c35085a1046a39442048f5711ee358405c8e950a8614ac25d800b002e2ce408d8079256a344c0ea82e10b1d1f7e3ef87c90be225bc2fe813d019a10244a847df8f920d8c34888f50be225f21b1c13d019a0d8c204ce51046a23dc002840708110d8e2fe83628f931f2409e88710a251f266218513827a25cc09e8cc10a2626023e1c3590def0bb4938465b842e081401645d9940615847b344098b421a843448f570bc210b420442c79796165c16385928af7170c33f84f089eb00142e187df0b46169417d443f8c362142060c34704161dc40608e6488131a8405c811b0f910b1e37b82c6866b168420485d8827b0334309833509ea195c327800510224a4409e8691253e12f4980413d85f2184c3b786a125e210fc11a8245027a036227ac4f50d46033405b83350c26195c32791cf05f215ec06a84bd256515ee309929f0c262f548d2413d827a0d3227ac6a30d2214ac3554335819a184c002833525021dbc009891107fa1ab427a811f09ed13d64888335019a184c002876f00264a0435683fd0f8615ec32d8cdd09e91f0e4888335019a001440883fd19ba4ac423182490c2616fc95884630ce6447237ac6f50c9d057e0af8e1e8ef3114c11e8f568ec313a4342465b820604ac02880050b8e1704204882a8bd33b7c7d2814d204511862018d1d0f850e968d3810483432b7430a893518dd03360d0890b0ec2252c3ff865b019a241443b8561000a1bac48e85370bd243fc4ef81a91a9e1a44355893b061e07c42c084b9097a1164230865507da1de488c8241059a009c1058381074924ee62d8b230a4224ea48ecb7513e62dda482c1a10ec224123ffc7610cb6252c066890b03421ffc482c6a3120a17d445d4905977a2fcc62c47618cb6252c06681a10bda25b44518691120a43fc43b85370ac217a448e86ab0a422b2c5328be318c207e43b38b25061e07c462391550cc61d8248ec963125a24744be89a103f21d9c49e830f03e210844c446938d721a4a4b6c5fb0bda252c32d890b0342033434887ff174a451c4ac47ff800a1bac29b8d4f18620f0c37586550ffe19024a5c94b0d221aac4b3c9d11fe630424a4c949182614844b7494b8bda0684348894b1826451c4b7494b8d2217b435589498a5a144c4be47d995ba18543ec8c6e8ec316743b0494794924a5a49ac6211e05196e49a8c4f126a196a49cc9910a4a25b249ac5ed034224942f681a1198224ae299851912f924a61f6880a924b264c660852118a102761c5809c9217033448582f70caa18841c091d692231a8c0a88cc09217027406649058bda17ec4ac88ffa2922e92360c6c118d9237e78384b51b99232e3b88346815b02b40c1484d83820eca38dc71b0699210e3cd89048f231a2c35b84cf0d09176634586ad10610f161e28654872f09ac14d4395872a0e5c06c43c5878a2b942ec471b860e0ce409f810306591a9630a8c6e85f704a417d46338cfe210c27945a78bc6178425c85a68c5b) (ReplayFast.packedGroup 6 0xcb602c81270a610c2e0e380bd16d20abe185840a838f096c05e91ab017a0c842958179038e1df42578954838f4434782844b224d05e60e380bd02f202b41578361065905e67dc81c7017a02dc1a98127032e05e42794353817a02dc0e3852b08161cbc30a8dbc838f071c05e80ad06c234ac157ccdf0a7d02b605e8543015a15120e3c35f038e0bdc4bd84350ca9071e05e835f23563ee4695852b055e29e417b897b05d609540e081c70caa1efc32084bd0ab6235489240bd86be02f20bcc67b09a201543a3840e817b05e405e890d05ea03bc1dc432da36e458433b84ef065902f605e89ba83cb26ac4c08ec0817b0f140bc80bd06c61a344ea87d7060e048414981e509da13bc1a983f1081e3cdc17b83cd04461a141a1825487e32f741fa8709000a1c4a1a9c61501d225b20f2c3c506c6275414990fb02f2048418387d70d1a0fc42788d0f1a1a19d433d867f06a62e5c1c581e5125a200442b87ae87e30f1405e836313aa0a4c87d8179060e1a34286853909d629e479b82f7192625ec0e2858d04463c1c12a86550686188421a87bf0d0a0f1c3c5859907e2033453543f193de0fc2070c19101c10fc67338b90878b0f140bc89d502420fc42de83f50e2636f4002870887e305e41e289d509da04841b180bd00aa21746868203106e15744bd84af0e1236f430f83f10b2e163c8ba847290bb13bc4ea43c582f202f41e284f10cea134433f867b1a1e2c24193812102521a345cb835303ca0e4c8ba885c90af0abc28e8990871b09c413a80c301a6035c1c6471b935617e44cf43c582f202f458483630526085429c83c50e76127430f82d71b790f161e388570e360f1242bc235078b12bc31b886322590bee4c1856d131d0a4e1498d6a817b26ec0bc82fb237e151453c8f3705ee264c8c0819d03a202f4496865509e6190419383c485f705e417d897d237e018410a84af10ae3c344aa8bb31fc10bee01c82390e35018617d806086c70d8c0bc497da37e15124aac0610c6e44cc431cbc72485215e687885705f6449a42bc06111aa15dc89742fb92aa0bea425c2471ce20ee240ac8150b9a173c86d4815a0ca172c83743059ea2412413f908a82f325f4182817914f20d7c8be833282f30c144be835f02f10c164be8305049239c465f430586be20547dc852b0e5e25f43468f3705ee0854109825513aa17d401c8343234e0c1240ad1bf0a851f3e147837e8f5f218c42588150f9e1ebc393885692f3269c4bc89a092fb25f4351852b0a8603344cac35f21e104b601480170259264e06180d303a11c6e18386a106920e4c18386a10e35200606d917510010f1e1e38ce093231e9c28f88ae931b187c996849c9313317c2b68c7a930331ac2b68c86921b363403c812906650da61b490ea8a630fc448642fb85f614c428b898285f7265c28f8c5680c724b427884f307e2048417d806292ff1864080432b957e0caa4bec97d0a1a3ee4295497d86be46fc2a187f112f70c1c3508353072608d438d47b384be297a195cc550ada1eca0ebc32b065a01440eb4979a2ee266a429d0db20de173c87c47f1907e1fc23c5c9ef17191e0635b887485c30ff4170451d90a61e2c28e878092e73edc20684030c323f6c251804d000641d405480c5090e4672075c59712da353c075496f90ee11646a791da8a6b14d428e897a92db11dc2c74963899e257620983c90ab91d566b3875510611d8667d876119d925663a489e723a925461ed8492929703348ec49499f6e100c83a821d00050aee30b8087010a0aec14e4335866a13ca49ec40319d90e5e01582ef10aa185c1cb490d85f60cb244fc695122122668b88a589057049408f882a8a5f407c2978796874b0e9409647b999e61ee44b947f18c6e43ca3adc115113e26fa2f8c5f12592479c5b742fb8d060bea3a0c6b9162500ee71b803a8a0f1a6428346ef80b21d02289c0590a251b960148c1c853f134460641e38d760a840f1829e87b313ac1ec467d80621b922d9c05f0eb5038607085b28c771a343f845f5860e18ea1c6ccef071915964a486ee859f020c44c421f843e17d205fc0bf059e15922f8c9d7121a06d450440ad824e01641af85f101590d8e1af91bd025231cc176867d03da0d8a42ec5810b1d0b8e29a851d12fd09de150829f05c609da33ecd31041a093479680791c7e030c33e44139b9a237c240405380a6104a1b1c20d06c638fa2cac6151c1a16522f8c85d181a17c249dc91d1c0d0f168c081d101de0f1412a49398a6e1bac296858f186211ca464c07d11910ae615c824e8ec30fdc2a2435d80b20d743558a16861b03246c5430b80b21d8217dc30b05f61f6c186477d860e1a841aa82350ef924d6286859702a124c60a8854121e11d663ac845c925b0d7c34184d309a2018a48ec3ff07da0bec356875292230334354490b84220bb412b49058c4a345a056c35f039649c42f882ed05ea005c056452d8a6e343c68d8a391b9a0fb42404401842e1002292cb55182e14b44c044618c32118228cc5250a322ae2292c525268514ce2328cca8a33149498c40098a3214cc004451992f614644c848ff87fa28ea47ac3fd2561239e1fb84a290e3014427c4851825600b41f68002902315742ad86831e9d201e00a820116e1201652c855a8f6b1ed42b392668fbf1d7466647c98c2a0fdc4a38b3c8f7b)))) (q (q (ReplayFast.packedGroup 6 0x1a4661a85271915180605585968be32e145bc860116fd14d651b89db16a61cbc75d451d87fe33b2004c25b0efa0022171c3c32305002666083550d2214340078a57001224e428e8535019a109410182130d5a13c41ed8ffb1d0e0b8c5e240099982033400487a30b3617c42124691819a10940fa86910d4e25c46f989668faf033449847bf88ae13ca35ac6b50c9d1ed61f889768f671a8c10583470f5f068c78346a3a17a156229ac6a30a6a23c23d1c92b12491e360da81ad1419117e22f872f036a28323c5cca1180232746468c7a8ebf12f42c74431979a18ac5e4409988620264179472f929e117c4ed471ba16e30fa389cbcd172211ac5db46019706180451b40bd817a29840a18d5e8a4b14945dc4709935218944d546c1935636044a7438d871a244a35ac7f709764a7a358c049269e01e234ecb3b04be29ea33bca451e0d036e06d91750fdd18ee71b88670ab117f65f491c117b517ee7fd8e87194d17d661f87b3163917c60fa85b4812717ac049457d8186031431f4531a22e1b32259c62518810f8e25983e3186913b66c284e289d72cec6518b7912323272271cc3f18124b7463443e387be0f8c60044b387c20f8c5ed44a1853e157423e913888e726ac90789a488bf06bc0d68b72881f17ac4d543c58d5a24ea1c6c9970366253a1b1c5f106bf322c96b8c5e865b32442b48c64864f1c6c2fe85fb13390c2e4d4898f1286267c4b28dd712410a4e55684e2845317ac5404223992a15a463441c798921e32070c83f21ed018e1e2832a801f02b41af80631926003c581932b05ee32fc9a390df082a1ad40d483810caa18844dd81f501c217d401084190b1e14348de81070ab2475c0e3820d935225944ba9053133d071e10681c70b3a088c82984a113d1088e6118ded17b508365428a1d187e21ac60440e180c60d7c0079347015a0bdc32a88770efa205a007c9d506be018c64980ad1376080c10680e1198e49c40e58dfb001e0e4c1c8824701b210a422e8b1f1b4e060a070d1bf13760c9c10a820d040607d41af806319260a4c1c680e10bea075c010847307020e4c1c880d90446165c2c783ad112612e463c832d06c5088e1af80e10bea00840318c9313760c9c0eb847307220e4c06c8107044641fc1c091bf04064be4106838d0526043c286897b198233fc114849d07b60c2a114c83f0c6e12d42c983ad1081088e1af80e10bea0084056806313760c9c0eb847307220e4c64980d9042a08a411184ea865b103c660422393760854106861f06be0c9c07081d708e625ec31b8223016636f2111c9bb03ea0854070835f00c60c9c0eb8473070202b44bd92f90a1a17d4114802107220e4c64980d9041a0a4c8df82cd048e0eb422e84b308be25e46608cff208a250a070c0631376080c1098215041a02b41af80e10efa022400282231b7a187c1fb832c8447088c01744eb88b212e42c744a189422fba239c3b104720d1a22fc3f113de4632207c5650a4a45dc4b34363881e33fa0ccc199200d0c2e2738c1913ea308c44e8b1c81c302b448e892d1c0d018e4ea89bb041a080c056835f237e018c32182f7197e4d1c6a3838b07260e443a8830b03a20474093854102a204fc8788005019a036432a84a5096e12f42ad8c7f214a3fb48088f5d217e016c070430b80ee00e43ef406380c6049c8df854102a20c2c0668362879f15dc276436386be25ec1a5d1bf0fe10c2e031835f237e049c49842df91960eda111c6370166091c38440639376018c1af832703ae17d4083822307260e048df81510a8225ec29c83631329088e8df81510a820d7c4bd89bb068e08e41db83bb0c6e156487880cd0615018e1af897b13760c9c056868d05be088c1fb91cd00c619d433d867f09a2032c5cb84372585088e09082df1376083410980b1044619c410a868d0af90c2e63f883f2261088e1af897b13760c9c056830b072604fc1a68239047a088c1a580cb0e0d0d2e10180ad0d1a1e8c358845e85bf04841af897b015a1434277853b09d60b7c1e7868f0a6211cc1a545319bc225ac3d1434b8aee1a9c63f863706950f3e1af89bb064e0834056830b072604fc29c834d047a18ec00287a30a620f3c58f463b8aee0d7c7338c7f21e90b7e056853b09d613bc09089bb042a083434682df0ce215f630f86be88e7033463f883f0d910d4e3b883b2869720fc89a42df9376083410980b106be25ec19380ad07361a341858381072604fc29c834d0aee08e411e822306960b7c06681e586a607921a5d1810fde117216fc57707e225dc7af8f0f206e0b7c809430b86161dc41a54363819a11cc1b1453f88ae095229cc75f0ab114c6149849c89db31fc877447b87763c1a239d20f1432269461d84a119010d4e9078352886b0f94620440f907e21021a9cc81134a0d4c64843f19dc6409c0a38fd8878b0f143da85eb25710f163da85eb0d810d8e50f8c41190e26ac5cf8c9686c311ec2ae43538ace3b021a4ca7b0bf22a1a196c49b093a18744c68d6a86170d2411c83b6843f062c386401b82de006a0e3ca1318f6128461a41798832194a05ec57d1f5902b605e835f015a212c19940bd86be02b405e812322fa208403c40ada37e02b47dc80bd038e0c2c1af817907e61a7410f4179817a071c185835f065a46ac030872f137601540bc8411004a00a41e5863b1609) (q (ReplayFast.packedGroup 6 0x31fc897451d824a14723b1c8a105251d0e23286288e5f19fc3418b968e4f1ebc196447199da133c95b811f042600b21e8c6eb08e221da047c2350d42004c03a83ff07a2094c341808e8dc30c4c08186e08e4729042f78a808c072bd42f58aee89572b8c2558ac2872f0e5c01643898c061c8c1c48bab13c22edc44e8b0c8e472fa45fc8b1113d23bb45f7460397923244640860318c91abe42f8aef15e61aba370c23526791ad667d8ced0a8a0ffc1f68457178200b2358c05104411abe315898a804b009499e46a7810e021414e4201845e080412741f383e6094c469804509ed1a8e0878ce88cef07146134671846a1a841db888512b645ea1e2c6ad078917f606980d50c8117ee0438b9280af0284107807507fe049402b45f1804e0c4411783d08bbb24a440e45d9a39a30943d4453587ee47343d48a0f0ee914864e2849a87f7028c1fd41998516094a0cad1c900f106460c881991f7506460c881951fad0f1e1e390f089fb2bfc251403d8ce200f2276c10303d113ae44791d489cf0fdc43b85371c0e35fc2cb83d51a8e1272271c3db06ab14dc1aa446380a2301409544318ec61f4a213c15d0e1910960fc828283db0bb412b824f0762177414c838b03d9104e17b865510ee205c1d843e386b208d4442895b25390f6617b846684b71cd4649880704b50f2677492170f710f1e52989671dd613f21e2c4f30c5a3f14278439780460e5a1e0c791117903ee57880fa858f4bc416343a5823e0f621d1c00918050d8e21e8426803b012c00e4361899e257413a411d805204743f043579c8e1fe475680af19da131a1aacd0f12dd09de0ba82768677035c8e9432d899e14e2186c67f105613da185c62b07810c1e6e686771a1d0bae09281848527072c73242778d4208d40ef8bca84eb083467642678d12342212dc38b191d08560e08c2681670bb405940f181e20a82106c7c1082507ae28d8a6c809f013c7e6412d931e11ac4b2412383d6099a090c12110ed030649e8972809f2f9448d852114c5009608183d080131df4004400f809e09da004c357025a00940918009001e1f2c12d842503ea0834060421390ce0d82106c6150ee60474212830706aa36f4106867107a1048e09180250f961f62106c2392305048e004800f0f96048c21242039d120402094cc490d91048e0fa8215018320fc2f880c118924962060cb41167645dc5a3409998ca2cac1428c6880a71ac4128402586aa04a47bf80991146096c0078009084a07d410682030ee6048c08780250e4609d4029886710d6232c27185d914410096007800906aa1f2c04c825b11461dcc21281f503ce084c01280c10fbe165c2c78771024208f412383470caa0c34357412197da1c1a060c1f509d5009604c868d001e00241aa87cb060e096c4518773021e10940fa820303ce084c08e81230a1a0c2c3ef80250d6a1aec0298293047a091c09080c10caa0b24351429388ba0bac52480db0cea1b8419d89410abd014e1498be1153900963ef81f507b6014c1e5883708ae215c01286e10abe0bac4a0430b81320024451842503ea096c00784ea84eb003c8954213881614ac0328543212e200434e41d784fa290204cc099025b0d54094c743061234c43b540999efe1dcc09486b7060e1a3404c884b084a08540eb40998ee604a433a8a83025a09d40fa867301321dcc09486750aba2a0c1e49309002e00ac524846506761a3c00487cb021e003c1e28d0f0616074c353850d0a6a1e34109836320521b2c366832d0b9634da13ac1290ee619d4541827502590cce554855884eb1dcc09486750aba119434780090f963ab40878099001e096c296841303a61a9c015853504ea1e34109830b202a407479c86cd04fe0cb45018a84861746ec78342138baa0f8c1c186ed23f9082e62486cc83af084c1d240999efe0262090c867061a1b7204cc009013214ac2a1825b08160194090810f025a10cc88284e7183230ec20d8b9c824302641aa87cb0012096c032840b0a8614ac19981f503ce13b434e9096813304a435b800f06aa1f2c18380090d1a02640eb8ead0242373412d895309de212c209868f005611f413a842503ea0c2c1058231047a08e43208655078e12bc45f420b899e1ecc069820b0ab20e04614430b9802284c53d8c5f193a1a745e1809108363d0a0ebc129099e30ba094cf7f001e0d543e58129084a0854004877303ea043c185885d07463ab4183812d03ae12146248431047a091c1a386550702383a218c46313de14342fe430b91fa1e2c2fd84310bde28646038d5d150104a600487cb0e4e1dcc756810f001e04a42128203042a0c2c3d183c50e5d1e8e0048425042a07d447e88568e5f31fc2bb81d30a6a1e343d18f3d0e5e024462488f10d9923f63c58c4908620f846038c0917d223562f792528863312421888d491e3306c5a943e397060e0c5a2406587c6019242ec3db10af20043c544eb90ae13aa1d1c4eb0746217246acbab14ba2eda465cc651876301c5ef8c9090d7317c61a8d3b191510d621a8c0a90bb16dc32f859b09ca30ea42bc80107470e8c8bb8cab1816414c620469d8d3a3282425c4131e423732393c8fd0f8e20bc3f288810e4e230a410c515186920062db8d850b36329a3d1c78d13fe28345628a068e5f29a45388a75241647aa353c94f124225944898b4d132d) (ReplayFast.packedGroup 6 0x6f617b91bf06b211ec0c6c94b01c1015e1ac805704a9056633a872e80af46fc1ac805702a215048734037819a1ed401b41238aee079202bc35907721a2c7378343067e08bc1c98013237e0d6402b832d0246095c3f480510d5a1a1440485dd0a1a3304070c6370aee31fc07041238d62095a02bce6f0d160d0c19f822f00260d64091815900ae1ab4001868507da16aa0acc22f06b20bac12b41238d1646043f782570e0e117427483ed024502f686c90f51fb21f3483b8503164d01ce4bb8a9b022e2612009c359062a0e4c05e8235031a01cc17a80790026005c09f88cd1d2901ce0c6831506b202f41598159046a0e4c8df81bd267a1124880835924e22ec41898073098e1fcc09584a0837b0d6469986a10be204fc009822108cd063618a8359017a1a841598159046a0e4c0c6842f037a23342c9815b897a056a0dec359017a05646998235062a0e4c09f80131076234a0c6c3590071056605e8235062a0acc1ac81cd075a2ec205ec31507160e4c15991bf06b202f469981591e5a2fd417b82f5048e12bc03c90271ea6005400980450ea204fc7d49039045a3f620acc15907160e4c1ac825505ee10bc25784a520da094c771902700ba0a2c071908d0102174415688ed24ee062c804415986b2056412083b882b30d641a0858317ea0e6c17b8239095e409c7718fd907e2412c0718035031a06f205ec31505660d640e683ad17620c541d682b3039a072c8df8359017a3cb4738917d00f201240ac84f90a562c146d890cb1b5243ec48a89ae82b30e2c1d681cb06b2150c2c68ced21d6033425789150e9e1b6434e87230d5e09d40df40bd85660c541c98391039a03641ac91bf03960eb411780bd02b21d7c32a4159960a14ac12b8871041e13d41e240bd862a0d041a1833f045e0eb415981cd03960e4c1c891bf06b2150c2c68ae90e9a1cac3968ef90ff20d8412b83690caa10c4110815921d601440668b91017a257a395c4af04ae43d41b48fd921b207d42818ba31cee2eaa18ac2b3062a165c1598359038a1cac3508235110a256c09f424d849a04fc0138013044121c6582852b04ae08843e98870862b0acc8df8315111e1a841f18592911f0d641db82f7095e0d648754315a37e150c34582b306b2071439586a1046a0c54442472b86b246fc73782f70e55219e41d813e8db3422c71d86d88e5712bc875467183164012159d1bf06b2151403090e6852b0d6411a90690d4217c426e85c90736431433882b305da38243959005052a422201bcee1219a4094760803690bb15dc7de89771dc240948038af91f4d215e28691ab02a117562ea92be909b322c64e8c5f099a328a2dfc857109a381a038c3fd061a16fa000cde5000201c242bc61b0b4a08242e2484d8cfe41f4356484b84b242da12dc61b05da096c42d482b8c360844344885b14864a2c35f48259916317c50981eb133d1d8e20c8a1b0ed91d764da856d13651c6e6638f7f0ec5102617081c7019e22845968292838f1a240e340cf904a46fc97c883f019e31ac4d58af50fba3102067cc49147a04bc38d86cb0702033c0578f1d08121d743b987dd14d202444ff47738ee62482204c4091875209645c861907f2251a3b1c763107e39a44bf47ff9efe3124412883f0d921584323882b18ca2d04653856d0ffe3202415c5f3161a0a145e6482594822a042f988a4903b3dfc31e8403018220fc62486190d92158478c936309451dce4b2812f147a02bc6c989128e372acc5ed89650fba2fa237fcae314ea265c64a92f9166e097c64b862518ae1a6436487dd0c1e158463f8825185910262fa871a880f158c28441c78d42101c11a85a11ca223dc5cb4099838e05442a080990d121a842008407081216842f888830ee5026697c883f0dfe345c04c8a68838f4be40e386a1080e2bc411a85a10d763bfa0e3c83f1892345c36481c714d231a459585610ffd077e35081df1f5d013602689ac83bf08d40ef46ff99522a1c65592f9107e167c12e8b468c7b16847288235216212ec37f82e90c791bfe11a85a11ca242c425d811b076100de01b86fe85d708848b482ea902f27940c040258d4200921a9c353068d1f7e61d811914310c4652f8119137906ee3418311062618b427985dd025505ce0428011010e008c0dd87e5044205cc7c48f6b037e0db41d68f8c84eb3dfc0048a3d0b5a09d43ef8113143227844ff8a1d189223523efc9a512be17bc4db89a88fb326f408989208d5f16b43ec80091efe28ac04e85ad04ea1aba3ecc817082514fe29f8a708ebb24cc4e58e3d15a108a61148a868a7f26f4518889d14d10e8e00591a7027d0e263e0829e83a320740e8427585ee08d401c83a31a8a2ec20e8c2f70b5a4d1c1c982750fd20ee432a88170eba074213ac5ad04ea15dc63f854500c23a041c483a385ee1a2c35087e907b200e43f58047074509d617b8009060e09d43ec87ed0a7e115c11787de903b1df49a3838105ee0cb463f86550c421b3a40bc42b0d4217c411a8009011e1ab401682210dc2094c403cd6f09e520062c38c971fa632420d7ca75124206bc4de47e198fe082a3efc7d304ad1f662a289528f97255c34583a3049d1ece17682f5075a39923d7c221049d1e8e33f8538898f0734263447187ee133c238822f068e0e4c29c478da4e21df46cf842e8efb0e4c42647738aee))) (q (ReplayFast.packedGroup 6 0x4bc1a98b030dee49c40e5877d11420a4c40b8df1085e007c025887323f2009c07a83130dc2106425c84b504420d3401e8499012a20fc066904b20da433c1de90d8812b41bc87c904d21ca43448478815077e01040a040378036000405d8095075a060400083590036025417b8036812b0d648df8094817702ec1ac802525f2006c0008013237e0e6c6638735017a0bdc02b83470dba34840828e09004e236409f929d01aa457c90e40bd80ea0d6439a83470cee04fc01387ae81770d64012801b000246fc05e83810726036c17b83ad085e02ec42b8873102e12f425c8fbd18f2330423940bb8036036c17b8359006f46fc01b80cd0175036e0128784817b0d648df839b198e02f406d8057020b3e447ce8f6f04ca3e4a06dc35925f2066205ec3590e6a0d1c33b824c804b006c000858306b208bc11a8025025e2ce40b586f70f1a49c40e58cc70efa1ac48b38241102e0cfc1a18df1003e469c3428db3198a363c5be8d54804b0d648df8025048202569388fa300af252c51e4025804a0d6411a91bf00ae025205dcfa91dd23a743dc409586820e0404a82f7075a3ef42394095a4e200de51e8fa2804b0d6439a8037004a03341e340639042317a01bc50d198200961ac8cc7237e28f47ef401b86b2000400991bf0d1614dc8d581bb003600dc0ac80250c5a104c0958103068e0e441c9889b0ebe01b4876403786b2004c00085372356006c8df8231046a104c01b8075048208f42ec867725f218040f6894b11361d3c3af88df008720fc420853e806f000400982350a6e048200dc7531afe19d426983ff0be22142000d1bf06b2000400d81510a8200dc525812f020e040c03183470726010a039c08f079d018e1ac8241042a010e87880cd0a720f3a01bc359002646fc00d854102a23e940008075008600dc17682f7048e411c87880cd02162132021c359237e05442a080631c4a1a8421582950be21fcc1c987a3110500de1ac8013237e006c2a08151000201dc01b804307220e4c06c807326561fa432a824f017612ec22c4073a37e05441ac854100e6023e06690f080e70d640a885410fe1018e2bb807321dd010e7128159076e0d1c3c3819b0a72002c3a283ce806f0d6400991bf003615040a88e25000201d411790f1019a00dc19f834306820f3c46b888301b600b41e68458806f05441ac83b7268e06a440085610c7631fa00dc013000201d41ac8037085608d43f98025003500de3458013000201d48df8359003600dc17682f704824be40ac8043068e0e4c35f8063024610bc34586bf075a0bdc2bb87b3239a060c22a8637092e12fa031c3ad07260e04123812b127e009c19687510aee1f8406690f520123d4c813903902de1d72021c24708721dc44f28a4f0e4e040c94e818301aa010c8af83f7239a143422a808f18fe018c733408fa0d6412487b90d7077a433201bc359002600048df801b006e4be416f8393011e4cac196894b06b207443c5408f86b2004c00091bf00ee006c047811f006e093c16f839313ca23341c880d900ea025410088550bba10a41d2847d03190256047803706b2004c00091bf0d16056400d82df07261f2c347832d122206fa047c03706b2004c00091bf0d16006c16f839313ca23341c0807502560414196868f12221f8201bc3590026000400d803707020e4c8df8359065a43ac06687e080db252c41f4037a37e0d6401b8215268e0cb40c6403786b20edc3b88075045e1ab48df87c1077646042ac80370f6206fc02bc0cd21d500de97c8359046246fc3a7934725f210dc1ac863f0179006e3458075003608bc0ac880680371ab43df80028003004c8df843906b200043508235007217c417682f704a61ac4110808f00d9000600991bf08720d641cd805705da0bdc00d803702a2150476f806d025e05ac1a98393075a279481180011fa901b60a885411dbe4be41cd8fa5006602541d690230bd219c4036816b079228f204ad069068e4314802826515f242248118e0903362cca01bc3590036015c17b82ed00261a2c0ac8095024a0e4c4f281a7020200dc091c4710c3d00de0b583ad07020bdc8df8359073615dc3d9812303220fdc01b41a788c6094a092c359068e2794081877d06b2207a04ac2ed06b20e6c04a8393075a094c433832d10b9025617b82ed237e0d641a38727012a066c0f24095827e13dc01387d304a5006e02b82f705da46fc1ac8239012a043c00d81510a8243c482380cd10d6042e11481f90c05006e97c809500ae08e411782ed00261d3c00d83590efa04942ee84ef023e00b4217842908b9006e17a82ed237e0d649b1801b0726069a00dc2f505da4d8c8df82f70216006c4a584cf06b206bc412822923ba180a0d7d027207206ba00dc359037e033486390271dc642348258f532012038c00d41a7885e237c4a5857718fe0c1429f410b8f820bdc1ac918107761dc423d915f086e02f60df80cd090e02f204ac05704720ba417691bf06b20e6c0de81510a82389487890471f4a033451e816b045a17a40a583ad03820d1409f90c5200a042c0d392f9012a4222116d035124106f602b82f7237e0d640de818103820cb4166857701c2033487a864d065506f602b823905ee46fc1ac81bd03ca1c9c35a84cf021b0c4c08641e586b215dc0df80cd204e3b8c87a8fa9029a25da0dfc35901c1) (q (ReplayFast.packedGroup 6 0x2941cb426b8c2a0a7415090fb04d620da19fc00914b1019e3128aaf23fa0964232806706fd093630e824c866f130c27243358a364b5a199d361080610341864237947a08da195cf2d03050c561c0888c86273dfc49940a9882a091c3098fff0fee0f4c05443058cfe16ec27b42eb8056005c110419b8e22066a16fcf7f185a03343548695181d0b165a486d28573030c15f8ca4856702140ac42ad8aba15da14ac7710b2d0a2e3bf8537026109d628c84aa8263040c022813084e72b4c24e426584ca413c4cf42658bda103a083c12f0256041c278425b858a09c2098c0090261094e69f8d3d0d7d093605390a084630d6431e4229a1861fa479586370165023604680b6805300a43878ced08fd087e344861b2359023e1c1808e83c72cac60c929915a1075e260855d14b506fe10f8714837b002410881bd004e029c34481e30e0906f6053861b203e100c27e818483772eb47a041a7837606f487f81bf034e1f7c50c8c3b03ae2d049008ca7107e0bf432e81c11aae1b2a0dfc1d716821ae40de84f5194e301c0de90ff1952075c5a0830f0c4a3194624902f1a5e1b2464083810ac20de417982590a6506f60de8b7f150208c416a8ca9059a460c540800915de06f45bf81bf034e28646038091045205ea0dfc1a7037d08c60de8b7f034e28641d38229835a269210cc1270431047637383091e261f3c08e42278a1a1a4a0d3c1bb03ae2d0453381bd16fe075c5a081a71902089c6548d8115020e840d481810fea043c01d831f0cba30a2113c1d716821ae40de8b7f21fe2f745408c9d03f20e840d4887b0301087623580b4842f0e841cf81a9059a350437e80f6834f31942b6820a82731d9c0fa839f02720b3412c81a6842b2a249548d4083af06ec0de8b7f03ae083662d8209835213aa0f6d261059a465c07b41d7943206f44ac8b7e837f075c50c41bd837606f40df91d5168107961ac8d32837b26940f2810f03da32440de8c8118ca146c100c5630b0e07ce0d48180837b043c4ea86b7037907b608781e503cf072c0c041e59432002457781d7037e2d0400491d515dd075e08989a483a318dc84741c798921b2a0e0d2130c1906fe00486b9037b23cc00941bb80122bba08ac1bb137e045454b41bb8eb60cdc4ee41af8012217a0d3c6170535066e3018aea833313a420840df802a037a0c8c227030506362a4857682df00b43f98bb482b300240094141a2c63d92092c259155d048e354869501b504862b680da82173dfc56641059b0e2f2206dcf7f12962eaa06acb4f07062c3202ac613230e121402a8414819f01846828150817f0874104802c80ab184c06785c10c26461c0448055017d033e30991870cfe0cca05fc55909ae196a02ac557148e01540d186132245015625a80890785003e02a800e817b415c27c40bb800e09ca054c6f508b9026600381e6812b3a1c6f983db03ea02fa049c3f9016d023e31280b50d9e152c3a440758cf228ba039c623012501363a1860a80871a24382403783f23612012c5370f51006e490825f1285004e009801b004a010c4a5803680870d6437b892f04b500de1ac8036804b00948e78359237e24c4066854102a2071c3f8402587fa28ec026401f83ce0ae200dc94b0026473c1ac80130d12006c0ac8025237e010c00f863d03e636342be883f21d9010e2a1852b235604bc51e8fa4804b46fc2a28061239e46fc1ac863d0fe1007e1ac8013003646fc159882b04aa094c17b82f5042e18f438d80a9103a007c3e08433041a18dc41f84851dca41bc87c8f5521b643942e786c2803f1a240ac84f70b7a1afa00dc01306b208bc11a801b048208f400f80751006252c0128043239e49c412d80ce808708d48df835902a2150402187e90fe1010e8e78042804b200c4a591bf06b20b8447a86ad148e038200fc241046a3cb43c9863906b21e4c97c91bf1296473c31b883f10821ffc543401b802646fc34483590036007c4858073025e0094066893119261c14149402586b200dc8df88570a82473c012407386b2242c170804da39e252c021d1bf06b2026437f401f8036004c8df8359003e150c295812f235602dc3eb802586b208d41a5401f929608d400991bf06b20acc415801f016e1c6a00fc35900260acc41592f90e9e46fc00d8235003e0bdc11c9345103a083431b883f211e41347aa827f0a7d007e009801b045e0d6412b82170d5a007c3098100803f0d64159882b25f21f043a791bf046a20741ab8a830c6e010a00dc23500260d6400d890b003e252c1ac8025006f473c2044025a37e0d640a88541239e1fc200fc0130036252c1fe8ced05c208d48df8359003e0bdc070401f845e0d6412b82170005006e00991bf06b2006c2a1852b1f4a007c1ac808e803f46fc2958543046a0d6451e80b70fe1006e4a583590026006c4158235003e2c0c38d401f86b2004c00d882b25f21d3c11a8fdb086608bc8df8025003e0cfc1a18257042e1ab419a8002804b0bdc11c8c2106ae18dc41f8ee521f2413486d8f55211e111413f8a40803f0d64009882b25f21d3c11a8fdb086646fc1db801f04ae013420a83690f7618dc520900b1081007e1ac882b25f21d3c11a8fdb086646fc74d8f9f1f263e6412b8fa9009a11140eb8f1c803746fc1ac854500c233ec039401386b2004c21c91bf0002006c01292f9006e) (ReplayFast.packedGroup 6 0x3c403c412b805a44ac09543a38ece073a1c6c45f07190c9e193812286eb1d9c58e435f9a42348c35f43438fb228aa18dc76707790bce12c837484c7073c8ea83bc8443002410941f384420d642f8416fa3aa0d4a070c5890b0a06a4286818709f2022c4a84025819a043c13280090336044c1e78181095e043c13280090336045c1a18113019a0f3c0d381f3000a009409a814502de17ac0708b7905e61d4c6bf85370cea1a0c26883ff04c6202a179c1a70bd60d7a0b7c265021e00240cd8113022e07cc0668025028a04d41a183cf18d605bc64b82f319da47ac64342f3992e069c635869b1946166c004819b07b60bca070c35901c10bce2c385b70a020c6a0b7c343095e00143a98d7f0a6e072c33a868309a20ffc4058263170900962578343079e247c002802502de322c3a98d7f0a6e070c0e586750cf619fc34184d107fe202c0058b7904c708bc411835082df317c19a8264804b12bc1a183cf034e247c13285eb18d61a6c0b78359004a325c791851b07a20e8c64383f7171246a41794025995612bc1a181a7123e099400280250ea635fc29b81c3231a19d433d867f09a2133c1ff85531016002c643822f08d6098c7558fc908a618121d1cc9718d633b41e88c8682df12bc1e78265000a069c635869b07a61d4c6bf81c30cea19ec26884d307fe0e8c0b743d398d6325c1e88c8719da1d844b143d18a36158c89e91b10a9a101a070c0090396000435b80e083e70994004819b0226043c06681f3079f33645094025895e00941a1426584ca268c4cc83cd8bee069a1e5c3e1079332e42db43c7822e4b821e2c3c524aa190c2b486990d9a1b241c1862503d61c24861894c878b13342b486990d9218940f589a082db0dcc0b691d48433016410c42a5854a07746bd4051880603045f88051020d0f0e05485dc877b3dfc1ddc943113e24da1d2c0a90a89041e08384f8860b0e7c3b382cd03ea362414d41239efe048c4af407580ea25fa08ec021023906661e5819884db0ff42df42398b52360a10dc40d1291084e92d8af4840b00ac10941f1945a287a075c61501d503ee35080fa822b06f410d41058c621a4206ac39101aa3dfc08a810507b607c4201894b13c24bbc5ce410581aa3dfc0f88205024602dc0828bb7187a036a102c1bd061e4c4c1bd915704da13620f8c20512962f345c881f10e06069c6468781176d07c65c88bcd061e4c4c90681f1176e40bc06d420587b6252c102830f0d7229044f08b91179a4bd4232871325de2e7417984cf0ac2359451081a6840b0c3c381894b179a2e6c0d341158722035418781150b8628bc1029312822b3dfc06a830f0d1219fc339811504723d6c5394115863202dc95881f50646043c18281148473168431b88630ce63dfc06a830f0d721a2410883a5077643e485680cd0472069c46288528777091411d90c1019a069c3a68422874b18dc431810b074a0d644a58266874b43e459880cd04cf2d3c16a8a40820b1884728810481ab3dfc1d280d50247033409140d584ce2c341dd89e102161d9c0fa80d520a2069c48c920f062a2d3a06acb0d05fe21a418c86bb0c3629045e6801301aa36821ddd1d50226257a1d2c2670216252c5e683978c4a0e5c5dd42679efe099c0fa876712962c32133c61304cd0e5e68b80da83734b841ed81b906450e467bf88ba87130d6439a40718c2601c405b4369958e227c7bf8ae286c307e44f1435785da4b921a9c353019a4d9459043539efe2cda1a6c38317090d16066819b06860d140d3434b924228ac08b8a5e868b045c1324343819a30e21a0c0cd034d06de17f8963036e0c7a19fc505140d0c5e17f886118f50b064a2927e853b044c50640a9858243fc66e853b135214ec66e8009015208b44cf85371306265c2ce829d15ae0c5a14ec53b19ba0024054899f05ce0b0459e838908ca0a7400d870a862f073c189887b19d90c4e4c7812d227902a616088f516020ff405442e78a7633744c18537132e0b0417382ef269a345a173c5370a76337416080090f4e0aec0e7822d0ece1d044a142e38012073c11683228583337429d8537132e26ac4c1890513510aee3098070853b027c44c428f8a7a1aca0e7c313019a4d9449340c7818e184c3449238824304845db412d825a26a2063c0c7039e164a09ec009154d032e58b85c0818f184c3278415027a12f415f864125e208e412280cb018e1d8a065c28f01961602147ca6f0ed909ae315885e839f184c32b81cf048a091c0b08bdc839f3dfc0e741d78b4617120e7d1ff0c26105495883db0c42473c07992f103521a242fe929f0192073c25e84b71d6a02dc049858f0ab60f444a5850d034e075c34b826b18b61b242708a0a84d72e0c5b68b65205e2d4a064c0c9019619020f7c9e10a3e27fa0d1c96519f2244a0bcca31070628da04fc09f0d6e185435f80a58cde0dfa04fc615014a11e4043923b013e15d4171409f813e029430a923b058211e494f81ef013e18e42bf81a503463d62052c615247219b42ae409f8c2a0294135881105de05e4150829b013e0374329417984d6185435b86bf17ba1eb40528179051e127a0bcc2ef0cde0aec30a829d06f2027c0bc426b814a185435b847905ce1afc33782ef1e9e0dec1bf8799013e09aa173c0a508f2022418b8f4f05ce460a052c33f25ce38dc2af84d52316))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc04a801b04fe024a04ac9a90012010c4ba8097012a08b4308865f0b3e069c5e581511a4d025600481cf012a0c6a04bc009039e010c0fa809303ea0e8a039c921135201cc0fa809700360a1a04bc1f5012b00240e780430127001c51e832280e7010c4d48073000e006c04a80930e12183a049c009039e26a44908043000e006c883899f0c2a024c0618920812b123c4b240739242002451e812f046e01cc04a877301622254062801709023e3c13d8f9a812b002451e8095092a025c38b822c80e7002411b892100e6025424b849501870a1c4d480091eee08b204ac009025e28f40218f8f045a200c2a388491f6901ce004812f147a1dcc05880c3018a005400b827109023e52021c043040e1adc04a404381d601344a78009039e083c06889210086267c2b58072808701344a780eb041e1a240218619247219e44c78a050b8a25d41ed81a30bcd083e026894f04c60eec1ab826307761ae4021820f05c5098e107800923aa073a107c91301d600240e7810f147a030417d899f041e0ef470889210c3a453c27a80e90fb6263c0788426841f26a40878009147a03044cf859d05f61a2c43c92ad045a0c9c2da41f388ca0f6c31441a38a1a46aa075c1f50012073c18d804d25f2253a04bc0090646073a04ac04d129e00243d3801280ab458c6db404d812a025c02689ab0c2e015400481cf01d62594053879708ee29640f683bc81d726a40d1899f009a26ac04a861700aa263c23592fc812f26a40d1899f012a01344d58055131e00240e78913012e259426489750d164d744c183310779025e02689ab012e01544c78009012a0e6c075850d03e6098c6dd86b90e8e25d20f9c913001228f4345935d130622741de40978012073c0d18055131e244c026839b132e07cc1c6830709120e9c154820f012e043c17d80612582260a04bc0970645083e1cd8009039e068c4898307071a0e9c15481f30912265c0268975147a47dc04bc09724fd068e04a804d135600240e7839b018e265c0d18965037a244c0e9857b12ea04bc4978547109247820d1c055131e01344d580c7132e26a4235913d1305025602a820f12ca04b404a81a3091d025604a8055041e25944d48921009a26ac4c78009039e001c063899f045a16745e881d9064616dc56c8974812b0154107812d135201344d58009039e0ef400d80950ece206c4cf81f525e2069a107c9a9124201344d58009039e1854107899f0d123ad41de82ff07063682107c9a9009a26ac2ce80950ad6068204ac9210012073c039ce11077901364d48009039e0f4c4cf8073009a248411682d506c24114489856b077501ce1e9899f0c8626a402a812d0e1247f2026c9a907a6267c2ce864300aa263c00481cf07b2043c03983bd0ece07d446d8913147a057417d915d064e260c74384cb07b61554303804c80e70f640878009135218741e9899f0c8601cc51e82fb064e2f3a039c3d3133e00240e789a90c3a01cc0d383d9021e16743218095042e236c1938381041e10ac40c43d98012073c4d4840d04c50f4e00483d307b20fe41318009039e0f4c1ec89a907f2103618f865d05fa1984204c7191aae34ba1fcc1bd021e086c51e43d987a626a402a812d1ca60d721e9c9a900aa248416a83d3077a006c82283f9025a42dc30788b5034d0f4e49082d50c8600240e7839b07b225941fc86c105060e0412c83d306390fe630c89a903ea414440181a70246188c2f98ae087b324844d48055131e11ac72981a707b207d45e583db09190f6600481cf0c860e6c3608381063a44dc12c83d385fa0de21d1c3bd00120e8a192cd3b1305015619283bb00aa1c2463b898287870c3c5cd835d8e06069a02ac325077600241cd809f06ba031c1e183d31226068c1c6830702f60e0451e84cf00aa15721e9c0c7000d0f0e5ca835d864a0eec04f89650d6e00240e7899f06ba24841e18913099222c44ba43c3813e1adc00487a70dca07cc402935d116215cc05281e904d21e221aec3250776027c4cf8009039e07e44b289a920a625d42678c2a864b00240e78325001208340e7432592b2244a183c94f071a0e8217dc0a90f5102061ae86ef064a0202103c983135225944c782fb084107ce4cb8965133e07cc041897483e7265c4c183a5060e0c4a041cbdf130502063cd8a17040e0f0a03fcab313960244515403b929600ea03ed327072101ee0d681ce80773dfc0f9884500761f1403f807d02ee06b43d2403b9efe00ec3f183f903e6211403e8081139e240406388e3220e0f4a01dcf7f00fe01f404083d90d7223ec01d8f2919ca237477c8901122e1894798403b87b2020c1fc807b0142026c01d85730aea03641348b9881073dfc04143f18a6e1772041c08311810f667bf83d881073dfc03f808307e10fe67bf83f9105a3d041c081f3108a233c8d987a487f33dfc1fc44079e4612020cfc1831e0e067c19643f187e215521ffc35924e10fe687183d287e3132c45641f3a37e002440692f903e50f6600481f310190f4e004880c83e7438c41640c9836a33f2023c013002300445ab4039819200e48e787e907b2011c35081f28073032417b803881930bdc32b86550d760324009401f8c72007a0b7c16f06d1035606a8aa6825727a45a981b317f1008e011802102550cfe19f898e87a300b43cf8eb6879f252c1c640f19e5a) (ReplayFast.packedGroup 6 0x8946924027814a092c11f8027197a035465b810b012619ac333866f0d0e1a2c346818103062ce406b80ed1962052466a85410b2603d42f0841906a103d634382cb01ea3322013c0d5004e367207ac5cf0681009e06a818101aa0294085814701c6091411f843901ae352401a81fd0dc60dbc6a680e302d6199c337868b0d1a07a40c18d43004e03d40c5816306ce0d445c082bd1aa20a3413740d78d161a3427640938d161af43468da319b6035c0a68d690126094a085c68701ff252c00d40a581aa1a1c71580ff01e633146c7868b0d7a1a34052814d06be024e081809281ff1a1c715866b0cce090483380ff1c32173c2f2834081ff1a1c3458455126a3892079c0cd00350356710823f075e035407986670cde20e483980ff033a0d4206ac23f021619ac33381c3024603542f2842d0f11048e343894b034e08fc73c8ddb0b9e173472a8e7d057e12ec320410b875e03cc333866f0cd21bec1a840db968e18945a240a5814a355206bc1470496336a06ac66b0cce035c15c40c38d0e1a2c3468d6900e6342a060c637107e38ba052ccc5028e363a04fc859064501f61c1830480cf1b1c57040559efe252c09e80550216029403382e307222f343898e5c80cf0b8c1c88055021601f40338bcc80fb027c4f0807d169e083458640a58632068c02a807d169e042c04f89e107220294520826703f21c0419182890352043c0458186814b0e4402a810b013e278403e8b4f014a2c3410b8381061e2f340928378814b027c4f0831900fa2d3c1c1821514821d9c0fc80d4813f026402a810b013e18945e6409f979a015403e8b4f161a0b8c1c8809f061e042c432898b23fa09641bc838101861b3c36583a105b212a432e81ab1b3207dc18e409f80fa2d3c02a810b06c20aa203ec0ad154e02944f081231482027c5ce807d0b5a089a04fc123148202b45538133161a027c0568aa702662c3405289e1179a03045c881b7176e0cc406d41b7815a2a9c09981b71619030654480c0826704cc113c0ad01a904ce0568aa700aa042c0918a4102660422091c12306ae2c32091c0ad154e02944f08123022623aa099c4dd1e7d048617f831f0ece043c0fa8285034e41445e5861920ad02965e68055021602941cb41158e06216c42581a6814b02b45538a8f161a072c5e6806503ca2902032c2ff062a368202ac0a5013a01540908227014a019452080c70722002455386b900aa2edc08a8b9d0e8e2e445e691b922a9045611380c7072200245538065148207e45d0832280cb089c0638009154e029435c88b1173a04cc177811500ca0f1c00d413380aa2edc11380a50d7222c45ce84c500122a9c4f081330ac2333c9114133814a1ae44588b9d179a01545db84c500122a9c8aa92ef0a9e2e441ed8132844f2d3c5dd822713c201545db8567053b06cc2c44227814a001c30b8055176e2eec2b3822708ca28fc389422780aa2edc89d80da814b029487f8a40814b002458681a3154e027e708839080ab04f487f8a41053a0b8c1c881f905e6027c113806508160bec02a80a485f714ac3494227813e1a2c113895285e743fc52082e3072207e458a429d853a0b8e2d682a98632035214ec9e121fe29041c8932716362e7214cc4b508d90a1e3b38b4484ff0d4c506827d238a31d213ec29d06d109c659d81f91519098e96a845881ff3c8c07f400f8b4627ec30d80bf005a003c2e3422d9efe083e4a581a6840f119430741f392963dfc5ad41d787ea075a0e8c6192059073e0fa8009158637e41ba41a38b5a035201dc03b196505c601d8362825b00ec90d410580761b6a075c03b0c11003601d800c81a300ec36b40c5807647d2061c39f169d02c623086c50806031c4e483330f92151204cd1d50226006a04bca711c222cd204ac09504fe0a046f540959b5609f46d7409383d204ba041c7fd0652307a03ac2650a1e1ef408285eb034d01ce0668a3c80a343b432290a8809b287c3128a1c803701cc02684cf003611942ae401b8086006c4b28073009a12341ed83a51a1d0136021899700360c4c4c1401b80e626a402892ad009a267c43781a70b3e18ac03a801b0c19013600481cf00e601344a78051255a0ef417f861513521674041915926aa330c49081f505e203da041c9a90012073c039804d129e014495683bd05fe244c0b889210ece1fb417881f5131e0bcc37c4051935200240e7870900a2267c04189b71d0e47f40f9892081070144039804d129e00243d383270152473433d801280a31c244d5804300e626a4026894f0f4e100c02881bd061a001c502801b01321b141ac81d080a326a40398009039e0304028810f0152048c19187ab03ea22240d34073801201cc51e804312ea0c944cb407380860024039846512ea265c049898f010606a40a88890810700240e780431352020c00383bd0036265c8ae807308ca024c4c7854b02a2161a049c55d0ab6054426b8960810701cc04181bd0f0204b2041c08300e611943cb4083933e259402189750106265a039c073012626ac02687e9129d024e049825900e626a438590b706ba267a049c04d129e01cc4ba809303ea02544cf82ed0df20a644b2808b1aed0256026894f10b601ca049c0730126013442d894e812701344a78073133e0bb44d489750012073c82989650646393451e4073808626a400481cf1242)) (q (ReplayFast.packedGroup 6 0x940188c7b037a1864890808307e601d43cf8a8a80eb32145388b3500ea41440fa8078810732143128025006231ec0de8a710106166434085a52626097459a408380624c4463d403180a62cd40188025049a321203cc0090ece2b6a03bc00915b501d614281a680a70074012829716a231ea021c4e30b6d0096012805312963dfc021407389ce14dc29a402592963dfc0128b6d140e06b462d8b3500df299c3ea40699d0e3212031c15302f5014e7bf802500a6252c5b6405380a6252c63a40539296014c59a81bb140d014e00480531382270a029c94b12b2281a028c01d10f100968df894b00122b6c0128b3505fe0cfa012c025071632140048adb140e0274643830f06f2096435c86251316070463d81190c3604046114025804a321c04e8025190e2cd401891cf18f501261858c84806329c4013c0091c222b6a012ca710c86002456d802518f6321411881a7050a2e9c59a402583f245dc3b381a709ba2cd200ec05300a2009428686870d161a3400e812f16d61164013842d009224d43c48150804f0144012850d00a61a2c00e84590d1a2ce434382f902a100760188053003a009c343868b0d7a194c0128d35203614340a8858f1a9e01dc028868908b212e406c804900e501460188053003a114c48380270d7a194401286870d1614942b2809304860144715405380c60074018866b0cce014c12185e080c7015401280631c321104715406380aa009406a8e17088e38aa024c01d0cd6199c1194025804a39cc0248ae880a7007401386bd0ca61a2434384af1cf1012601884551ca900967108417003a241c0188243012608b200ec0311c4209240248031004a009c35e8657003a1a243438e210cd6115c33384550eb201ca012c01d0092252c01880270d121a1c34586bd0d1a0094029806308a6371472784df158630d40fc815114be01dc2c78d4f0109018e00e805303b60094024894b0062009c34486870d161af4346801b147a05440a78515158630d403b8dc500de368c0fc81c3010a0d2a029ce83004b00740298e21004e1a2433586670d0e1af432b80630bca0092031c2430061014e00e8049129600c42298e731c8a36fc34486870d16137c2d88c34803b00747398e790d161a1c2a08e21003a00c402480530d1a1a2c098812f00d2020c2c94053806238841218049129619ac33386870d7a094c69c845508ae1d6404381a6803b14340248031004e1a1c34586bd0d1a00741508053025e060c03b815110fe070c04a80dd0b1d014e35e8027003a0a84343868b00a621fa00ec6871296006c344868b00ea01e4052801d1a2a16c4031401d8062143402486870d161a34097801d0262020c2c88150814b00c428680490d161af43468253003a04c46d181491ad101d628680490d0e1a2c35e868d00ea094c00e893480f300c428680490d161a34694801d026236540a48d5a80eb00c471082430a1a01244a580270d1219ac33386870d161af434684530cae179403a81a70b2e00740434053804e345468f82811e39012602480551296388401880270d121a1c34586bd0d1a0924796832b054228f407682371a2a347c1408243014a094c02983488093252c7108031004e1a1c34586bd0d1a03bc124917d00f23cb400a8049054202941a5825b0129029635e802705421a2434382531a2a347c6948f1d0b620a0453d406980621ce401881a900d2009c344866b0cce1a1c35e84550cae1d64012815704c9020e71080310cce19bc0c882dc80df3a147418e5f09f6076a019c94b183100c6018802715c900c6668803100661a1c6ce8e79029a03ca019c03119a2038c060868b0d1a02946ed8d9d1a6a35e408187651ac500c607a8cd100de038c060868b0d1a376c0198d35025e00c40b5817d1b7e19f4680403380661a243438073804a39e2019c0c11bb603d4668806f01c617240668031006634d2018c02701ca1a24345868d025e020c0b5817d04f200c46804033806601ca085c94b170900c60188d730da503d601380c104a9021606e829a80df33440378e45010a39e2037c43900de1a2434580c1004e0cf457b40a58182029206ac68b0d12102c35e80d481db1a2c346812e81c7009c70540d585622342066c0c1004e33446ed8e0b1b7e03942ed8188818308d401386890d0e1a347058e790336033406080d501c607e465182d506b22de2071c02719a2039411a86890d0e39e42578439018203540fe86e90e7e08ec705868b0d7a1a3407182a103aa0d1471c8d3505b604bc0be8d9c81c71a2434380d7819a314a060c0c1004e095a060c235047638ac34380cd018103566df823b1c41030e2f583cc812b009c04a8cf519d609ec67840a5804e0942049c2b7065d021e69685cf1a3101ce153822b09fd009e013809319a1009e03980270d7a1cec052808711a10296344868b004e102c0524073804e0154343868b0186397c221807281871a2c01380550d0e113422285431cb1029601380550d0e1a2c29585431c92112c741409384963882037c06f1ca9021e158849a810b112c66840738a863a0a037c4451cf1009e0378027000a38aa037c027010e00140428439047e092c6f18cdb1bfe0b1468340358ece0d4a013c4390d0e1a2c34680d5014a08fc122824b0216024c013812f00e6345468c8d11195e00d4071814700de030c37183392452) (q (ReplayFast.packedGroup 6 0x328406e80251312006c05d8a13019e001a05dc4cb22aa300434c8e3d0d9230d431280ba81a703746508c5f0d7200944c484cb00ee3fe203cc0d5004a317c265898901a61ae46509155180201e45198ca281a70354012839b01a5030650981130181037e6ac805481bb035497c8b7881ab035450980dd035a267a06ec8ab16760354509800915d6148c4cf40d598be1a6406a8b3b14ce1b342b0855b08ca442412c80091942201491840d58d3203545bc83830d9a15c42b780d516f20e0c34c800915d623841d0839f0d96039c15580eb1b720dcc0048aeb0a9205948ea40d5819e002435b88e50001034e2ea8c5e819f0e6c032cb790f862de40048a7b15d632845a58065167503367e187668197239401140bd824e0c840cb84f3017a0abc35588428183475459d40bba55a328a05cc00915d5028e05180a5186602e47bf805518ba2fcc65140b981761d5c05c40bb80062ffc1878c9b01721a7c646802507ae1e4205cc94b194502de4a58c40814b186c02240a3993e186c35c8cb5013f252c655409d8876116c02a4097804a1adc03b40959efe024e4a58b64811b1a8c8ea401d803a3c82043c01d2471002e00e800a810b00743494083803a3be203cc01d0e5901de00e914c80e700749ae404b803a2362022c01d1d6900f600e86be805b0074342401f803a229a001c94b0005004e568811313fd000e1fb807702ce22cc004800300e6007c2bb8c7f005a0d647148012805b002400180731166007c63f857700360fdc1c681d3005a13e47c2850d0b0e09f2016c009000601cc459801f071a0fdc03b84a30106006c02581070a1a31fc004858704fd007e03b80e88007007403b88b307ee059c1a7802300060fec041801f0d6e33b4267872707d6047c4c3802d1e0e0cb43aa822f237617f42909119068d007e45983f700ee059c1a780230006407c15d8009167a020c2bb8c7f2326117401e801f211643d4866869d0b62412412382eb1d7d00f663f824b22324aec3108487085626e40d3402380120d6400986b70aee31fc7144003803a22cc1a7801b01060fdc03b81670012000c35b8ced099e14748a6810f023e08143b7802d065a021446c80d30172021c41f80bb1912180c8534003869e22cc1fb807702ce15dc63f8093014602544c3802309f213dc00186750cf619fc11783c10bc2069c41f89b880470d3c459857718fe002403b808d0126025405183f702ce043c08f876f005a040401e80450be21cc403c824b00461edc744409580ee22cc2158637107e080a049c07711cd023605388e68107007475a8077801222cc30e861509ce252c03b808300361aec6f08013011a28ac1b4821311162a4a046c0091bc2004c00d8087061e001c06f9312810f043c8ea8b4706a62bf44458a30810b00745758a7b1946322c5bc89d9142647544538b3a8107187445984e71296186430a8045129622cc03b810f0012187430a8079010a020c01281f9106a28cc5424083804a00240414085804a0024191808395a228cc42f4079813e084a03bc0090c3a22cc273894b0c32185435d83f709f233b427b850d004a130433a867f0d0631fc022807900ee31ac4818c97002608041e7858680f318848f1883e80ef31fc012855100ee31a468b8c9480ef262c12c837f0d9e28cc1b68b2a808b31fc6508ca3156e317a011c0b90c6e01144f28009048610ac01188f70fe613d47ac811b05920e6425b800704e501d6930827b06e100ee258803a80d3189442f40438be60152018c383027100967bf8024804f255c1f840259296010c01290ff190d00960128b2f190900960048adb189a1a6401282ff166a3d0452a8c84804b00940138009006231ec2d88adb00aa030c00d83c71846313434c82350b5e0c7c3328069021e13045148621234613ca034c02700aa002456d831f078e1994364810f184613043a98c7e804f01d40188c7b190e17e40138bef07c201a203ad0ff008500960138bef006231ec0048adb0796002456d802717de00c463d8055004a31d4191810f063a19842db83db07ca35fc6114025990a01d4643800915b600c463d8767166a37cc01284dd018501d600e800915b61d9c59a935d008500960188c7b0b3a160c02a800915b6009c5f7802516da0c8c82985b7021e308c1ed84f90a1a0b9c63f91b48087010c012800700122b6c018809718f5010e5388043166a002456d8031062d010e0218c2314e200c463d802717de0f940048adb00a707e41e44043803a00940188c7b00a6321c349801b0086015428f8c4c808700c463d8c850b3a002456d8a7103f2010a029c00915b600c463d8a7103f2009c5f7805300aa0c8c18e810f0cc22b5c6bf405387c216e2024c3db07c20d5402a4031806201241e18c84809332140188049172a321a024c0310e06069c59a811512322db2018c02514e200c46438049166a3214004812115b501260128b4b0062321c642862514e24b145b64031803a184c75a801d018e184c53888c3004a2cd401881a70b423ebc9788141019602dc03883ef1846321412f86a10ef21c8441880cf0cb100c653880491669009e0128031190e014c59a802718f606f40468c8514e20c2c0d34027803a00c46438615004a01d435f802714e2029c1789225071101d60298b3516da0e0c012802714e2085403b402780a6009c59a40319186) (ReplayFast.packedGroup 6 0x15cc012427d8aea009213dc4d5004909be26b8024839f1adc01240bd8a2602f208ad1bf022902c67bf81ce81033dfc058405980b20202133c7c3052500e6004803880e33dfc03842618d420f8a10fc21f042601cc043c21f0426059c30b8261010e0092130c21f04261fa4130817c843f006c133821f02ce09ec1378d2e84f70e041c1838902f909ce07480ff04e338f40e9426f8d32074a133c01b004a28cc0e9421f8c86087c03280691fa2015413384cf03a61a6468b83690a6e381c31683ed245e2062133c01b043e01942ce816503a6130c34c866505fa1022132c16506d228d40e942638a36285207dc0fb041d00b62d086a1005909861c18257a57e074a0a6c2430036053412b425b93160a0c463806503ea320c107414d82ce006c12d817d048608c40a6425ba4b20e0c32e8da084af01a4463820e84931b141074129818e077c12482250251093e00d890503a508ce0d581910316068c09582c0835f241400d419f921203fa0b5c00901d1058e00481aa82af06040d9813c820b45e4082415387c201520a6c98b00c90496032813301ea384410440e1829203fc3ee80ec819306ac0fc87d081833a1c00d4099825606440d385690b11024e3a080930132000c02a80a701820d4c0ed85170192067c01240c9819203fa060c08d06d202ee92381d2813303040be808d0385024e30b8b95003601942ce80c10126026404f80bb06d2491c0b340bb80362e5403280c10c2e16740498099013e01f41a98d170c4239fc0da80fe813f068c0be81bf038615a48ea810f01c1026630b8b95003601942ce80c101260c3c05d80250466132c8aa8f4b0321024e00d81a703a6024c03e81db061e02ec0128a271ba500ee29180fe8037002442f8099121e006c0b1809f029a00ec092814f8ac215b40594099803602640b1413b835a03fa092c14d0d322efa073c10900c903360fc8323138e0f2201dc009003600ec0b1890f10be02664ac812500df01bc07f403b807604ec0668125000e3d041c08099035d033600d816307060e7c00480cd10bd035657d8064807700ec0d7801b02c6027e092838301a900ee00d824f004a002442f816b0d6e055c0b1814f1e820e040a985830106027c0a68699073e0e8436687dd0d96039c168818f0075054e0ab815301fe2d640d7425583660b0204cc01b02c604ec1d08d810352027c063806503f21d9c04c831d024a076432e850d0a61094e381820e849f093c092830f1b360532128d2ed257d093e00d8163049e243c62d81a909d606ba127c01b02c60e0c0ae8373035d01964a580648047252c01140db9296036a009c94b0025073e4a581ce8497252c13841219296048208ac94b022901fe4a5807e8493252c54a424792960d0a026c94b009904ae4a5812a848b252c1a641ef929607ba0bcc94b02f1078e4a581e28487252c6444173929605ca120c94b10b108fe4a587d8847b252c188423b9296484211bc94b086908ce4a58c7e845f252c2fa422d929612ca0f8c94b03e108ae4a588968453252c3dd422792962bca112c94b0dd9088e4a59328842f252c44042099296203a102c94b0f8d080e4a588ae8403252c45441fd9296240a0f4c94b108d07964a58c6a83b7252c59541d59296315a0e9c94b15a1070e4a58afc837f252c5b941b792962f6a0d5c94b1565069e4a58be88347252c5a941979296302a0c8c94b17f1062e4a589e88313252c50641879296287a0c0c94b137905f64a58a9282cf252c546416592962b0a0b1c94b1705055e4a58c3e82a7252c64a414f929623e20a6c94b18d105264a58a5e828f252c5434141929629d209ec94b146d04ee4a58a848267252c3f241319296325a092c94b1689048e4a58b108237252c518410792962d1a081c94b163903d64a5882e81e7252c41440f19296276a077c94b13a503b64a58a6881d7252c51540e99296272a06ec94b13fd02b64a589f48037252c0568b450036009406e80eb143903760d7894b003603a43e18c9524be02b45a291d5011a043c60480dd0b0903ae44e8c68815b0d5c074401b81d20d5c00d4099929630fc8fb8a1c8037252c04c8c3f168a006c2ff81ae8133252c07480990f86325463482230b0a146c00d4099929603a43f68cab168a2874075894b143a2d1429680ad013103a64a5800910be2a14074806503f24be414340e9929603b40638cab01d20e0490780ee81d303b444680e881db252c6348c9501da32ac26680ef8462069a076c94b18d232543098a4c81d732541e28c6881d3252c50e92f9168a002404cc09910bd03964a5856b16a20192071c5ef00a9036629480d881bb03842bc40d592962d1410483a081a7252c5438625150901a60348212819f4b9c01240cb899e0092016c6b9061e00b2062cced0049030602e88b08177133c3ce40b98abe0092059cf07004902ae1ef805480bb02cc35d82ed05364a2c15080a101ee1f0c02e80f10452079412780ab0d6e19ec1d5802f0eee0d6c131405d81661aec176829b251603dc13c839b0e4a058438e805d054e02e40df83b50ba62dec09d80c481731adc1cd83ab005e1c342419321247e2d9c05c40b38d760b5c123823d0d4e09241dc83b1114202cc13087828173129406240798a220152032c0c1017201e403240b9817602e2060c07901962de205dc01b0182034c62f807916f2)))) (q (q (ReplayFast.packedGroup 6 0x212052c36903a609d496b4015a3ba084a003c019002a001a050c089050500560288014810b0fa489b401783f2095a00ac06500320764286808500ee00543418309004a0a0c55480171672499200acf8306f60dfc98982c3002a499430081830f1209fc2c74085810a058c022801900ca076404281f9034e02840db832309be0f22050c04503f200640ec801b01fe0a846c283db1afe043c88f409da61e0e9a042c06500360114235808503f21c2c511831c810b01e4042409b801205f2042c00903a501e6817801a808b0064022801b01da132c03c80650ad64a343e84079808a0064076801b003e031c519814680d74afc076404580360114034cba7041d011600c804500a2007c034806b00ca187c042850d00ee052403c80ec80ef032c059828309e209fc5c4406b803201443e8800901d616840358149019600b2035c0ab03721fec24940698032014400f800901d604cc03485a108020b849328149021e06e2034c04500a2007c00c813300ca187c042850d0b1e18d413f878e80a30064072401f8032001a00ec18f1b31006635c8077014a006435c808300ca0c3c1bf801b04b216743068dd305a1006600e87c30032014400f806b030a01a414380cf01662bfc52592d5013a11742a14069803a1f0c00c806b0306026c0e4806881370df41bd82690d061e2413f802480d700743e180190142026c035827f015e09f406c40af803a1f0c00c80a100d609fc04d839480d7033c012827b07a101a613f8394803f0c2436f86e7023a0dfc1e8826904f60a0c0128281034a1e243688794803b007c97c8069008a00741be837b05221a0c0c182830532009200ec0690d721bcc14883770306067400e8887050d007600d84651406083c350801d080d01a603980a500ca006c2ce801f00d2065c235830f25c60dfa034c01f014a019400d862500d201ac0c84069803621b40d781a6807b262c032860d0b3e083c30784650b3200f4141868304f609bc7c180690c360f4405f8bfb0b8901a6341837f06f60b0c7c18675000e1dac13f8789058d00f610382868027041c12280090216085410940118486052c117825f022e0d4c2939194801700f4008812f02c2011c03480130702002c1ac92f9076e06a40574013a5f201a401e801301ad01a601e8009025e03ac00992f90299011e01e816102be04bc07f8009008e004c075814d00d209c2023c03d02c20024097800b06b200e40b9806d0c6e3eac718804682e74be4004800b0646475408d82310495058600883fe82bf00f400480e902be4be4077415f80164752097c03d07120e2c1c08009043e1fa406bc00b23aa0c7c06d865d0d9502be8ea811b02463aec0774011801200f417682f500220d6406b812f015e0aaa097c2f504cd035e01e812f05da0bdc06b82e9001647540af88931ca1057e032911f09ba046a0adc1f500124b841ed8bcb00ca0f94064412f8b26002401e8359075a035c09782350d4242ac0ac4011802207141ac83930765004606b8161075a0ea40088dfb085e164c25a823502be0562008c0d70d4208d426e8161075a0bb401e800900162bec008842f0b26056433c815a802303d4102801102e5058606b82f5001200f4005812f02fe164c2c783af02b222140b0828b1a4505fe13080d6827f0534075412f8016082476c91d501e9035e01e800901fe035c09f812f05da0bdc166800b00da4be40a5814d23aa192c083414b829203ac2ff811a825f083c17b800900160784021821323aa04ba09fc03d05ee18dc036835921f104be97c810681af00f417682f7059a0024032820f001604bc06b911f033504be0978065109e25a40a3412f92d2084a01ec28f06ca00f40e58dfb065605840ac403d9eea0d94004800b025e3e8a005c00b007a00247bf8056807b043c0f34021896a0a32005c00b00270d6401c400b8016164c7ba800b01fe0024087835903ce004c27b80cb059643a2009c1cd001600f40bf81c51eea03fc087835903ce002400982cb0165004e7ba80ff02c23e0409f802102b1002e087803d06b2079c0048f7501fe004c15081ff039a071423a84f909e6389c0bf86750cfe002c0a541ff821e00f47ba80ff06b2079c00480130d3208a4159856103fe0b5c10f82bf0226062a16bc0ff0556044c02686c8855701fc7a641ff821e3dd41ac803d03ce0acc2cb81ff09ee0f6c004822919ce0aac0328293201a34cc12341ff89d207fc1ea849d13de062a159c359007a3cb40b082b285a318940cb42cb8ada004a01ecf75021e00f400d85372356002410f87530196000c07f80130226062c1c784208593177c107403d8006043c3a9867b0fce187c01e42c58d3215b436482c18c4a006a15fcf75003640bc0e780cb10ea13dc03283db05263a1a15dc2bb091a032215ec0650b3a16dc6d0824a85770f240d580eb1aba03a215cc10f056f032c27940e3841e038c03242b18d420b1a157c1ab02121f42155c21f01d60534034c003008a4ab430c821300ca217c03482931cd509c61388164829b01a40a640b9819602e203dc07b07420e041c182a99e82059a03dc07b01d106ee1b482a902ce06ec07442a981d227041b44055889e0152153c43d00a90a8628f80548537106c02a42978a2e0152149c5f900a90a362a48482804b156401242878ab60092141c55d00490a0623e802484ff) (q (ReplayFast.packedGroup 6 0x3400e811500350116697801a802300340058045003a190c006801104620074023c20f00862292008c01f063200743218045008e07d4401801b01fe052c00881210156040c08b815a808f007c0234045800e0114023c0ff15be1d9c0814045801a002c03281f9029208540a0401d803a0d6400640398016003200ec00d00720072020c213006309043b3401d816e00740988a3503c9007600e80470019007600480b7003a019411b80d70425007600d800d003a216c381815e803b00340e68147104e096412f8d4b020d003e107806d23bd0036018800d044201040078031001a08ec8ea801d020d0106018800f001a061c1108147033e042a01ec61d0609003601e80450062003c01e8073001a003c004807a801b006c03a862502320c8c0428383070a03cc90092ef02221c7c0e086610082182c1df82cf001a36e439b8d6d0cba27340b486c8810f0b640d883a6810b1b2c32e920080eb006c077804d0706023c04380b480e700c4007801d00e6060402692c480e7002401e801b0582003c03d811902e500f601e801b036e00c41168073003a00cc34c81f302920b543658a7704b500f6018801b001e00f411680730012059402b817280e7040c00481f3001e02b44ac8164807b006c0078625007a01cc07980ef0012059c90080d923ee4bbc0888301038201041ee80d10c961ccc1524073808a00c400d801d00e634bc34c80ae80e7011400d86250012003c03d8381001e00c400e92c5047a058c1be4045801e03c40bf8094807b003c01e80f12532026a01ec00f00360d9c1c18d2f0d32037400481e2801f002400d8085007a011403a800f03560834091400f80e6003c032803d008a0f9407f83c7043e052a039c085007a01140b2820d0205003e0398085007a011403a800f0356048c10b87d1011e186c0ce8025230e0a0a007c625165e003c1c180b5043a021e04e86ce801f0014022811b0422003a042c03d008a07cc0e1800903b205f2007c61b0c4a204c2e39051001e0f6c47489f1010d00f60398085014a025434c803c814b021403a81a300e6070c00d862504be45443078bd9013b11940b0408580e60274003801f010a006a04ec07300620b541cf83830139021618780850e0207d45cd81a90562083a03ac00900ea0294046821e814b006c03a8073014a02c405d859d01a902ee03a80730c4a0972058c11d0035029600d8051006205e406981c700ea052400480eb05fe2bec076806509861a642ce866480eb01440e1803100e601d408d809d85aa036c3254075837a0194053807500363e1c3ba407580a2070c0fa80f7059a0e9c0d48c4480e700c41108031016e01cc0ec810680e7061407f403d8036189402881a3012a40bc3658a77007900d600481668063002406780b100620da401a81ff0176059a01ac36901d206cc0524031819e02c40398031006a0bfc3b3809d00ea052204ec76705fe02748cc80750b15027603a80ec80e702c403981ff0206081c1a94073819e02c401a807305be02b401981b30d3215a404e86c880e74bbc0398188806300d406b806f0062033a058c0cf001202c40b280e5029201bc018c03102050396058800902ca031c032803500a502c60678035001202c40e281670706031c072820901fd0716063800704e505fe71e80fe819f00240be81f3016300d406b40878ac2033a01ac009006a05f40f981c5012900d61ed800903c207fc01a810302ca00c40a48103025e184c05885c6806b07840ff800907b600d40b38383010e0f940bf4087801207fc0b38383010e05fe0328faf02fd021e00481ff010e03ac0b38383073e0b3411742098706316c4d886cd03521cf41b4403583c207fc01a861715aa08241f28b9500c9082603e8122806b078410481ff044e08a412280c70069091603280ff022e447a117c6552306006c31082a3024508a602287670235089e0f083db03ea4ac4032800707ca07e43e8817915ba188490280ec8413082410aca3501d908262c1801f07b608240fa81f925620192104c767040f28d40ed41e1a1fe081c10a83db041207840ab862f01d90786004820900f607840394215840e031c03283e521fe002407f8057042a031c0329195064614342ca80c8842b06ac0749183035a4a8a104c00906d206240a0932723ee01940fa92b0840f43fc0048149015a067c0b242059a76076a010c021005e06945c341ff8d722f7400341e782320cda0f0c11904a905460a8919483b317fc07f41cd8462083a0e5c421003507268aa801a838b1f7407f41b98ac202ca0cec61b0cfe09bc21f8cd6804b0a0c5548024831f062468b80dc80e728d406e406f80e60076037818f00ca006c18780090c4a167413c8367043e47f44c5825908120de432e869907020c7404a82010d9e0e7c1d081dd09520b6400e406f8216006403781868337002410f418f80362e9c129413b82760e820c2c1170036001c18f83c706460bf41ed81f517362f2c107417f80363694107406980d2006a0b9c31f0cba070412c8a5506f9058e12c81c082c31584143415f84b202aa0a6c01b01d6089c135898a802b002400a412f9c220192055c0ab041d028e2d684db0146061c0858959020d0476142820e81cb087c075865d057a006a06cc0ef0232040a06bc3c701fd02fe04a81e5015f360407640ab803601b4463408585aa) (ReplayFast.packedGroup 6 0xa418c80070002000c032801b006e024c1268012806f01940038319004e000401b81db0236092c1a982970a0e032c7c39358806f0e0c01b8e1100d500de1c1800101964d641ed803701da00347fa403380ba00cc0148383025e03b434c9261059a006c8c18d2f028d01760008033000e000c013811b00be185402e8a110936065423286d50201017e00380290002000c03281070456036c570405d8002001c03280330632046c1258595080a000c0cc8c2a8067001c0008003004e019430e80a711a203fc04681db05420174019805e80bb001c053806521f6017a019c0830e52396c39c81828053000400180270016025401980ff054200a2019c0070016070c17f806510c204f2014c507012d009e0058001004e00a400180bb012a06fc3b48a148053002c01380ad0052001c019831900020174106809e80bb002c0568029016200ca013c0b3015a00cc0058001016e009c107820b07060254057829a804f02dc05a80b300ba002c0148065017602540d180270396073a013c00b000207a4458804b0216009c14980c182a6030205dc0ad0052083401940b7816a02cc056805d0016000420b84c10cf619fc06588b10392065c0d18919266e083a05ac0b3015a00a402e803300160004001861d03da03fc04a869905360a8410780970996142409a9159000200a420b805d04724adc29780290002047c08640b380ba00a40008561015a002c0198065016615b40e780b91162119405a810b1cba006a05ac383007902ce00580b1841a0252057ca890ea502b601480070002076c0a78029000e0174056820f1fa643fc08340ad8052001c0ed805d082e019405680af06a64c5468b40af824603d4000801b015e4cdc29b8632815f054c87f822b1d0d02b6014800700ca017487f805f820e093400d405d80ca00a4003803300ba07e402f80ad10660a9c1e440ad8002076c0fc8417010e0d4c8ee8d17106619d433f86210b960b22043c0010a6e033202fc05d025e00ca02ec00b0052001c000817901da00f634c814f0d9900ce004802901fe074c34c800702ce002c104817c805300cc87f800b006601bc01e805f0012087c052803b020e076c34c802901b61b2a014c065010e04440008381070a0e1c02e823501fe044c0f5831f06461c7c0b782fd03f616cc7ac8ae70166032c13f929d25421d4c0148282815705b41d040a5801601bc06e818701de023e34c83830089017e005806f01e2070c01d819a806700f4032800b0002023c019805f013a0254078810b034600240be810903f2006441e864518790276004838100ca02440c380e907060b540778b8b0849024607f8075835a1c04484821280bf002c019808f07020194000813d02f203b40a38181070a0e1c1878087001203ac088805d046a3d6407f8247026a06b40f583230e3e05540a081fb0b66143414a8ae7056d017602f820f0186107c20e805c8067023c01e800b00ca00cc09e8385070e002400581810fa204f432180eb0122027403a87d100be124c15d84a71191027600580010092026e006814102ae1622048c00b000203b41e48019009205040ab89228067023c01e8065000200cc06e818b001203a40fc8019063a014c573856d205e0c0c180848b144a0dac8834033807a0194048809b001200ca04dc03d011e002c0d18387070a0194000809b035204ac3758009054e0aba04dc065001600040d381a3074e0b4c00482af035603240b88c3d00310246032800b0002357402483db0122023c04d817702f6064c08780c522ca05740df81d506a60e141d382d3187a09440b881090375026e00583ce811f00f4044c069001601940008073012a03c40d18699257e380404886cd037e158402480b908ca1242039c065000204ec06e92bf0012032c8ee80e880d3002c09e813b03010056000806903ca4afc00a4069801600046c08095257e032c8ee809a802b032c00a403d80e600f40344085801600240be838302cd01d615a80fe80e701cc01e806500ea051c084822080eb01cc597801a80e700f4000800300ca0a4c15380690012088412083c880d3019456e86a50c4211948fe801a807b00040018065001601bc01e829321fe07c202ec83303ee07ec0438111025900f6005806f007a006c87f8b2f020d00f60058009043e00f402bc03b01e100f61c18009007a087a011c545056d002e0058022807300e4109401d8002007402b8625031e1b242b08223001a1d2c05c405783ca037c0984039849e0da2011c0010072032c01182ad0171008e044802280730d64111818d1c52056400290f4806706ac06483c8803b069c06f81908033032c615401181960092006c1410ad203b2000c00d0012002c1328001003200e4008835301b208140814019801a0d5c07080390002007400d805d003224140c4401980ba006402b81f503f2019401981e707b62f2c034405d800200cc01c80dd02320542019c039003a0b7c0d7803280af006401c801d001a017416f8033099a13741074019802200e41a9810300020364102401180020c6402b91d48003007400680110f860064000835300e61c0c10786271a2e076a039c0ff00ca004400c8001020601cc09183e5001a1f0c1a985271fcd01ce00880190002040c00682ed01ee07d402ecadf01fd00068cb8011001a0bb42fd87c300e6017418c800080e7))) (q (ReplayFast.packedGroup 6 0x67c06e4021800e031c1118c3d004200ba013c0130032009c014c2c12589009e0f28079032d00360098019004e083c34b800d005207942b6806d0d9100a60368ae0803f075406e89d903c900360068007018e088c00f802903aa0a7406e4029801a001c063801f00260064013800b000200bc0c882330256062c960810f005214343d0402f841e323400d4027802600340038027034e00b426081c90016004c00c80070446031c05f806703c9009e2b68c3d0043001c000801b08420b4458081de803303b403c87d08027001c00086c50032004c00080ed000e000c107829b08c214342834019800e005e04080008027003400980510122061a009c0070002005400981f51112083c5c7801a802b0004001800700860922009c2d5000e0004144808b03a100360038001001a076c34c856d0d92036c1128b0102510036005800700020e0c43e820303a602fc055807101b9001e00680170ada132c34c80090016005400980070066009c03292bf10fa153c2a8838702f2059c12583230a0e142c07c8030802f002400a8013000e00340198065005e03b40ed81d3002e1d9a009c00900420054006856d002600640e587d08033003403280210ada00cc26585510d32009c28580fd0a0e44ec00c838707060e04154803180b607e488f83c9063a051401f83bf0602041409b4021806600641c28387002a01940068013000208040d380ed01ba00240e981f90222014c41e831d07ce012416986630602088c234854e803300540068033257e01cc07640158336002c0378015001a006402692bf00ae076a00cc00b00de00cc006802f00f200da00ac00b00de0054004821f001a00cc10681db01b630f200ac00b00de00cc30b80150042087c03e801906a50086000800b22560034111818d0062004c0138127043202f402c845108ae3ec45288efb02863f8a00ac617001601bc006803100260004458802110ed003600a90ff0019006607f8033036a00f419a802e801b00040188033002603fc01a8019009e050400691b4806b14dc03b40198002032c018804101fe001c019806523ba00d40d481b50dd6002400c40358066316c01a40418002032c01980310026019402085370ea6381c375862d021e0fb404481a907020e0c02291dd009605ec0b5404b801201fa022c13302361e7c1bd40418016026c0328001019647740048001019600c4019801300ca03a400c81d300fe07ac93f80a905710056022804100be0054005809a8083011401980ff00aa01040258141248e03b2025c04501fe0154020804b193200ca025c033136204c2020c0450002032c01880ff00aa001c4ab80650a6e381c00483ed024a202c0208001019600cc1c181cf241e012c1074055800e00c4032811b00aa0024043816680ab076c1318352808b017402a80330706017c0ea81310d32011202fc0010062032c70383ed0026004202ec055001601bc00080cb0062004c1a98e0707da004202ac00b00de01540ed80db1a2d0156019838301fe00f68d98032806f00cc00983830245006600c8368806300c487f8037007a0214032800b02f2004c019838300aa048a01ec03700120194000803d03a6087c95f801b048605344c5820f0c421a8411a85e30b4e1cec05c403d80ba00c40098065007a069c0a9803300ca014c09c80ec807b00f4000405d8062000401b8009002601940ed812302ce017c95f811b0196477202bc033002604e404440378012001c019803700f501560a98052806f019401b800101ce038c3f591dc806f002c037800714ce01a2018c00b006201bc0038009002a03ac11f8036802b00cc032809d002900de0098065028e1f44149815319ed00c60048037006200cc03280eb04260a4c89f4031806e00cc009805700621f4464c819680630194018806502a600cc07f8027052644fc07682a100a9015e00980650236048c1158153201900de009802700ca087c01b80ff00ae076c091822b0542054c02a4057843e0834019403780660294019801300ca2564091822b018100ce005803300de070c004817d00ae002c019806f0386000401b801300ba00240be82ff0a6e068c04a801b205e0ae418f405d801603fc03280130346025401381530542017402a405f810601e40e7405d80ca002c019829321fe042a01bc00b00020254009803300de002404f403380ca002c09e8033000e070c0048e1102f900ce004800b027a05f403281f90002002c07880130346444c12c91dd0016000404a868301964afc98f8036805f0e0c0ed4029852e4b5a00cc00123ba0502009c019002600ba00cc19b0031004e0058029002600640378033001601bc01b80a5058a25640ed404d801601bc01b80a501564afc0ed402f80320004004821f005e002c014801300de019405c801b08ca47f406d803b009900de005809501e222740e14033801607c2017c0330016006403780130002009c0e78037005e23bc14f808506321f0201bc00b067606941724033803213d4000402f805e12d459f40298de2006600480130002000c01380ff003203ac076824705420c7c81585070371006600580ff0026019400c80f1160e05f200cc0650036167407f80130002000c013802901ba03a40f781f90a0e0062014c1a100e9004e0148013033500a600d800700260194004824308de04fa009c00b0066) (q (ReplayFast.packedGroup 4 0xc006821f000e031c30d8383232e414400740118006002c0378007001a031c0f4820301ea023c0fe400d800e000400188ff0006001c000854500c239d43bd40058002001c00181cf0ef5000e0048007001600040028095001a068c00180110216005400d86c5041e1a6c14d86230b3e175a008c007001600140068017034500360058005000202540f48007091200340638071037e008400e80de801b006c002800b0216000404a8699155640bc0dc4005800a001c00880c7001a06040148186800b001c00880c70002001406588b7002603ac0a3803b023600b40234013800e00440638090802300140098019003a00440e980df06d1004600280130032007400080230026001400c80070c260004087832303ea075c0088000803b00040038d050b46004200cc0390026007c00d8019041e00340008005000e1a6400e83fd02ea1bf4062401f801a007c0764019800a00042e48697003601b42cf860b08ca12b405c400d8036001400c8001000e032c141846504ee003200cc01900564c6c00080050196001c00c8fdb021e028403881f5064604fa00cc001000a032c0128013800e000400280cb00360a0c23286c5001b280c1074005800e00040098019001a0014013807100f600bc010c007018e002c0108098805f0014000800700e2) (ReplayFast.packedGroup 2 0x1efe0024001821f001601bc003800d018e16b4000801b000a12240de821b0146043c00a8625064607048ea831f0c9207740e180ef0cba34bc1ce8062800b002c00780950036068c8178004801f0034000800700060044136800b00de031c30d800f020e076c06d82c5039e191c02180fa801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38141 : (runProg 6 (evenMask 217) (s38141,get4 s38141 0) p38141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h54 h58 h61 h63 h64 h76 h77 h84 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38141 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4299 u117 117),(R Z7352 u77 77),(R u1 Z5 1)⟩,⟨(R u84 Z891 84),Z5030,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1754,Z5741,Z1754,Z1754⟩,⟨(R Z2691 u20 20),(R Z6488 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4548,Z7637,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5305,Z1088,Z1088⟩,⟨(R Z1920 u117 117),Z5830,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2962 121),Z6692,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4723,Z7791,(R u1 Z405 1)⟩,⟨(R u57 Z1244 57),(R Z5523 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2202,(R (R Z6082 u40 40) u104 104),Z2202,Z2202⟩,⟨Z3413,Z6871,Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R (R Z4873 u76 76) u107 107),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨Z1553,(R Z5647 u117 117),Z1553,Z1553⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6284 u77 77),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨(R Z4004 u76 76),Z7076,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4404,(R Z7446 u28 28),(R u65 Z28 65)⟩,⟨Z915,Z5197,Z915,Z915⟩,⟨Z1787,Z5765,Z1787,Z1787⟩,⟨Z2825,(R (R (R Z6550 u28 28) u40 40) u104 104),Z2825,Z2825⟩⟩,⟨⟨Z290,(R Z4600 u107 107),(R Z7676 u116 116),Z290⟩,⟨(R Z1128 u94 94),Z5358,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1975 u110 110),(R Z5858 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6744,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z476,(R Z4782 u76 76),(R (R Z7833 u40 40) u104 104),Z476⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5552 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2252,(R Z6130 u28 28),Z2252,Z2252⟩,⟨Z3488,Z6911,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4894 u76 76) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5673 u107 107),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2535 121),Z6340,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4040 u76 76),(R Z7131 u28 28),(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4460,Z7511,(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),Z5256,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1826,Z5786,Z1826,Z1826⟩,⟨(R (R Z2877 u117 117) u127 127),Z6602,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4643,(R Z7732 u116 116),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5379,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z5984,Z2083,Z2083⟩,⟨(R u63 Z3228 63),Z6790,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z547,(R Z4823 u76 76),Z547,Z547⟩,⟨(R u91 Z1384 91),Z5579,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6168,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3559,(R Z6972 u28 28),Z3559,Z3559⟩⟩,⟨⟨Z787,Z4942,Z787,Z787⟩,⟨(R u1 Z1672 1),Z5695,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2608 u116 116),(R (R Z6384 u40 40) u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4112,Z7196,Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4498 u117 117),Z7577,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R Z5277 u107 107),Z1044,Z1044⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5807 u107 107) u117 117),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z2946 57),(R Z6648 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4685,(R Z7756 u28 28),(R u7 Z337 7)⟩,⟨(R Z1207 u20 20),Z5400,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6032,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3328,(R Z6845 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z618,(R Z4852 u76 76),Z618,Z618⟩,⟨Z1433,(R Z5619 u107 107),Z1433,Z1433⟩,⟨Z2401,Z6212,Z2401,Z2401⟩,⟨Z3794,(R Z7043 u28 28),Z3794,Z3794⟩⟩,⟨⟨(R u1 Z828 1),Z5000,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1724,(R Z5719 u107 107),Z1724,Z1724⟩,⟨(R Z2661 u116 116),Z6440,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4244,(R (R Z7273 u40 40) u104 104),Z4244,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4304,(R (R (R Z7360 u28 28) u77 77) u116 116),(R u1 Z16 1)⟩,⟨Z897,Z5036,Z897,Z897⟩,⟨Z1758,(R Z5748 u117 117),Z1758,Z1758⟩,⟨Z2738,Z6512,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4560,(R Z7648 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5334,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1924,(R Z5839 u117 117),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6708,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4742 u76 76) u107 107),(R (R Z7803 u40 40) u104 104),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),Z5527,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2212 u171 171),Z6100,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3427,(R (R (R Z6876 u40 40) u104 104) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z705,(R Z4878 u76 76),Z705,Z705⟩,⟨(R Z1574 u27 27),Z5655,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6300,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R Z4014 u76 76) u107 107),Z7083,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4413,Z7454,(R u65 Z32 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5204 u117 117),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1792,(R Z5770 u117 117),Z1792,Z1792⟩,⟨(R u63 Z2833 63),(R Z6560 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z294,(R Z4613 u107 107),(R (R (R Z7692 u28 28) u40 40) u104 104),Z294⟩,⟨(R u7 Z1137 7),Z5363,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z5866,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6756,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z486,(R Z4792 u76 76),(R (R (R Z7846 u40 40) u104 104) u116 116),Z486⟩,⟨Z1328,(R Z5556 u107 107),Z1328,Z1328⟩,⟨Z2256,Z6138,Z2256,Z2256⟩,⟨Z3501,(R Z6920 u77 77),Z3501,Z3501⟩⟩,⟨⟨Z758,(R (R Z4899 u76 76) u117 117),Z758,Z758⟩,⟨Z1637,(R Z5677 u107 107),Z1637,Z1637⟩,⟨(R u121 Z2548 121),Z6352,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4056,(R (R Z7135 u28 28) u116 116),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4470,(R Z7528 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),Z5262,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1833,(R (R Z5792 u107 107) u117 117),Z1833,Z1833⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6614,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4660 u117 117),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R Z5384 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2093 57),Z6002,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z6808 u28 28),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z553,(R Z4831 u76 76),Z553,Z553⟩,⟨(R u91 Z1389 91),(R Z5589 u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2295,Z6178,Z2295,Z2295⟩,⟨Z3613,Z6991,Z3613,Z3613⟩⟩,⟨⟨Z799,Z4949,Z799,Z799⟩,⟨(R u65 Z1692 65),Z5700,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6400,Z2613,Z2613⟩,⟨Z4192,Z7221,Z4192,Z4192⟩⟩⟩,⟨⟨⟨Z141,Z4508,(R Z7593 u28 28),Z141⟩,⟨Z1051,(R Z5283 u107 107),Z1051,Z1051⟩,⟨Z1876,(R (R Z5812 u107 107) u117 117),Z1876,Z1876⟩,⟨(R u121 Z2950 121),(R (R Z6656 u40 40) u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4696 u117 117),(R (R (R Z7760 u28 28) u40 40) u104 104),(R u71 Z361 71)⟩,⟨(R u84 Z1213 84),Z5405,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2164,Z6044,Z2164,Z2164⟩,⟨Z3357,Z6850,Z3357,Z3357⟩⟩,⟨⟨Z625,(R Z4860 u76 76),Z625,Z625⟩,⟨Z1458,(R Z5628 u117 117),Z1458,Z1458⟩,⟨(R u63 Z2407 63),(R Z6226 u116 116),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3823,(R Z7053 u77 77),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z845 65),Z5010,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1732,(R Z5723 u107 107),Z1732,Z1732⟩,⟨Z2665,Z6448,Z2665,Z2665⟩,⟨Z4264,(R Z7281 u116 116),Z4264,Z4264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4372,(R Z7392 u77 77),(R u65 Z20 65)⟩,⟨(R u84 Z903 84),Z5044,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1762,(R Z5755 u107 107),Z1762,Z1762⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6528 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z267,(R Z4576 u117 117),Z7654,Z267⟩,⟨Z1112,Z5346,Z1112,Z1112⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5845,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6719,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z446,(R Z4748 u76 76),(R Z7813 u116 116),Z446⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5540,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2244,Z6110,Z2244,Z2244⟩,⟨Z3445,(R Z6885 u77 77),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z716 7),(R Z4883 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u91 Z1584 91),Z5661,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6312 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R Z4023 u76 76),(R Z7097 u28 28),(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4422,Z7471,(R u1 Z36 1)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5233,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1814,(R Z5775 u117 117),Z1814,Z1814⟩,⟨Z2848,(R Z6568 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z298,Z4624,Z7701,Z298⟩,⟨(R u7 Z1145 7),Z5370,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z5962,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6761,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4796 u76 76),Z7850,(R Z490 u76 76)⟩,⟨(R Z1339 u94 94),(R Z5562 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2260,Z6146,Z2260,Z2260⟩,⟨Z3519,(R Z6931 u77 77),Z3519,Z3519⟩⟩,⟨⟨Z772,Z4927,Z772,Z772⟩,⟨(R (R Z1654 u94 94) u128 128),Z5682,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2576,Z6360,Z2576,Z2576⟩,⟨Z4080,Z7155,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4478 u107 107),(R (R Z7552 u40 40) u104 104),(R u65 Z69 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5266,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1846,(R Z5797 u107 107),Z1846,Z1846⟩,⟨(R (R Z2926 u116 116) u128 128),Z6628,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4668,(R Z7747 u28 28),(R u71 Z329 71)⟩,⟨Z1191,(R Z5388 u107 107),Z1191,Z1191⟩,⟨(R u121 Z2117 121),(R (R Z6010 u40 40) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,Z6822,Z3318,Z3318⟩⟩,⟨⟨Z561,(R Z4839 u76 76),Z561,Z561⟩,⟨(R u91 Z1393 91),(R Z5604 u117 117),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6186,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3647,(R Z6998 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R Z806 u76 76),Z4973,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1700 65),Z5710,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2630,Z6416,Z2630,Z2630⟩,⟨Z4210,(R Z7250 u28 28),Z4210,Z4210⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4528,(R (R Z7600 u40 40) u104 104),(R Z166 u20 20)⟩,⟨(R Z1072 u117 117),Z5290,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1894,(R Z5819 u117 117),Z1894,Z1894⟩,⟨(R u121 Z2954 121),Z6672,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4702,(R (R Z7764 u28 28) u116 116),(R u71 Z366 71)⟩,⟨Z1223,(R Z5412 u117 117),Z1223,Z1223⟩,⟨(R Z2183 u110 110),Z6054,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3375,Z6859,Z3375,Z3375⟩⟩,⟨⟨Z657,(R (R Z4864 u76 76) u117 117),Z657,Z657⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5634 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2420 63),(R Z6240 u77 77),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3868,(R Z7059 u77 77),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z856 65),(R Z5017 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,Z5732,Z1743,Z1743⟩,⟨Z2671,Z6460,Z2671,Z2671⟩,⟨Z4276,(R Z7295 u77 77),Z4276,Z4276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4384,(R Z7413 u28 28),(R u65 Z24 65)⟩,⟨Z907,Z5049,Z907,Z907⟩,⟨Z1771,(R Z5759 u107 107),Z1771,Z1771⟩,⟨(R u126 Z2815 126),(R Z6542 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z271,(R Z4590 u107 107),Z7667,Z271⟩,⟨(R Z1123 u94 94),(R Z5354 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1969,(R Z5853 u117 117),Z1969,Z1969⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6731,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z459,(R (R Z4775 u76 76) u107 107),(R (R Z7824 u40 40) u104 104),Z459⟩,⟨Z1288,Z5545,Z1288,Z1288⟩,⟨Z2248,Z6118,Z2248,Z2248⟩,⟨Z3470,Z6892,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z723 7),(R Z4889 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1603 u127 127),Z5667,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2507,Z6324,Z2507,Z2507⟩,⟨(R Z4030 u76 76),(R Z7118 u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4440,(R Z7502 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z997 84),Z5247,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1818,Z5780,Z1818,Z1818⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6582 u40 40) u104 104),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4636 u117 117),Z7722,(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),Z5375,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z5972,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6783 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z515,(R Z4819 u76 76),Z515,Z515⟩,⟨(R u91 Z1373 91),Z5574,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2280,Z6154,Z2280,Z2280⟩,⟨Z3545,Z6937,Z3545,Z3545⟩⟩,⟨⟨Z780,Z4932,Z780,Z780⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5689 u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6372,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4096,Z7167,Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4486,Z7561,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z5271,Z1023,Z1023⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5802 u107 107),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z2939 57),Z6638,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4680 u117 117),(R (R Z7752 u28 28) u116 116),(R u71 Z333 71)⟩,⟨Z1202,Z5394,Z1202,Z1202⟩,⟨(R Z2131 u107 107),Z6020,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3322,(R Z6841 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z605,(R Z4844 u76 76),Z605,Z605⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5613 u117 117),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R (R Z2344 u77 77) u110 110),Z6200,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3665,(R (R Z7022 u40 40) u104 104),Z3665,Z3665⟩⟩,⟨⟨Z811,(R Z4987 u117 117),Z811,Z811⟩,⟨Z1706,Z5714,Z1706,Z1706⟩,⟨Z2652,Z6428,Z2652,Z2652⟩,⟨Z4233,(R (R Z7255 u28 28) u116 116),Z4233,Z4233⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4540 u117 117),(R (R Z7618 u40 40) u104 104),(R Z189 u76 76)⟩,⟨Z1076,(R Z5299 u117 117),Z1076,Z1076⟩,⟨Z1899,Z5825,Z1899,Z1899⟩,⟨(R u121 Z2958 121),(R (R (R Z6682 u40 40) u104 104) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4713 u117 117),(R (R Z7768 u28 28) u116 116),(R u1 Z392 1)⟩,⟨(R u84 Z1227 84),(R Z5517 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2188 u110 110),Z6068,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3385,Z6865,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z4869 u76 76) u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1495 u94 94),Z5641,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2449 u107 107),(R (R Z6256 u28 28) u77 77),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R Z3996 u76 76),Z7068,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨Z882,(R Z5023 u107 107),Z882,Z882⟩,⟨Z1750,Z5736,Z1750,Z1750⟩,⟨Z2678,Z6472,Z2678,Z2678⟩,⟨Z4288,(R Z7314 u77 77),Z4288,Z4288⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4300 u117 117),(R (R Z7356 u28 28) u77 77),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),Z5031,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1755,(R Z5743 u117 117),Z1755,Z1755⟩,⟨(R Z2692 u20 20),Z6492,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4554 u107 107),Z7642,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5307 u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z1921 u117 117),(R Z5832 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2963 121),(R Z6694 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4724,(R (R Z7798 u40 40) u104 104),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),Z5524,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,(R (R Z6084 u40 40) u104 104),Z2207,Z2207⟩,⟨Z3415,Z6873,Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),(R (R Z4874 u76 76) u107 107),(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨(R u63 Z1557 63),(R Z5648 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2454,(R (R Z6288 u77 77) u116 116),Z2454,Z2454⟩,⟨(R Z4008 u76 76),Z7078,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4405 u117 117),(R Z7449 u28 28),(R u65 Z29 65)⟩,⟨Z917,Z5198,Z917,Z917⟩,⟨Z1788,Z5766,Z1788,Z1788⟩,⟨Z2826,(R (R (R Z6552 u28 28) u40 40) u104 104),Z2826,Z2826⟩⟩,⟨⟨Z291,(R Z4602 u107 107),(R (R Z7679 u40 40) u104 104),Z291⟩,⟨Z1129,(R Z5359 u117 117),Z1129,Z1129⟩,⟨(R (R Z1976 u104 104) u110 110),Z5860,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3071,Z6745,Z3071,Z3071⟩⟩,⟨⟨Z483,(R Z4787 u76 76),Z7837,Z483⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5553 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2253,(R Z6132 u28 28),Z2253,Z2253⟩,⟨Z3491,(R (R Z6912 u40 40) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z749 71),(R Z4895 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5674 u107 107),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),(R Z6342 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z4042 u76 76),(R (R (R Z7132 u28 28) u40 40) u104 104),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4462,Z7521,(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),Z5258,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1827,(R Z5789 u107 107),Z1827,Z1827⟩,⟨Z2878,Z6608,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z321 71),Z4644,(R Z7735 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z5380,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),Z5988,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 Z3229 63),Z6794,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z548,(R Z4824 u76 76),Z548,Z548⟩,⟨(R u91 Z1385 91),(R Z5581 u117 117),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6170 u77 77),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3609,Z6975,Z3609,Z3609⟩⟩,⟨⟨Z788,Z4944,Z788,Z788⟩,⟨(R u1 Z1677 1),Z5696,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2610 u116 116),Z6392,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4113,Z7198,Z4113,Z4113⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4500 u117 117),Z7587,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R Z5278 u107 107),Z1046,Z1046⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5808 u107 107),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2947 57),Z6650,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4687,(R (R Z7757 u28 28) u116 116),(R u7 Z339 7)⟩,⟨(R u84 Z1209 84),Z5401,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6036,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3351,(R (R Z6846 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z620,(R Z4854 u76 76),Z620,Z620⟩,⟨(R u84 Z1435 84),(R Z5622 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2402,(R (R Z6214 u40 40) u104 104),Z2402,Z2402⟩,⟨Z3795,Z7047,Z3795,Z3795⟩⟩,⟨⟨(R u1 Z830 1),Z5006,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1726,(R Z5720 u107 107),Z1726,Z1726⟩,⟨(R Z2662 u116 116),(R Z6442 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4247,Z7275,Z4247,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4306,(R (R (R Z7378 u40 40) u77 77) u104 104),(R u1 Z17 1)⟩,⟨Z899,(R Z5038 u117 117),Z899,Z899⟩,⟨Z1759,Z5750,Z1759,Z1759⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z6514 u40 40) u104 104),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z247,Z4562,(R Z7649 u28 28),Z247⟩,⟨Z1103,(R Z5336 u117 117),Z1103,Z1103⟩,⟨Z1931,Z5841,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6710 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4744 u76 76),(R Z7806 u116 116),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5529,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2215 u171 171),Z6102,(R Z2215 u171 171),(R Z2215 u171 171)⟩,⟨Z3428,Z6878,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4879 u76 76) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1580 91),Z5656,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6304,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R Z4016 u76 76) u107 107),Z7084,(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4414,Z7455,(R u65 Z33 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z5206,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1794,Z5771,Z1794,Z1794⟩,⟨(R u63 Z2836 63),(R (R Z6562 u28 28) u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z295,(R Z4614 u107 107),(R Z7693 u28 28),Z295⟩,⟨(R u7 Z1139 7),Z5366,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R Z5869 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6758,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4793 u76 76),(R (R Z7847 u40 40) u104 104),(R Z487 u76 76)⟩,⟨(R Z1336 u94 94),(R Z5557 u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2257,Z6140,Z2257,Z2257⟩,⟨Z3503,(R (R Z6922 u28 28) u77 77),Z3503,Z3503⟩⟩,⟨⟨Z761,(R Z4901 u76 76),Z761,Z761⟩,⟨Z1638,(R Z5678 u107 107),Z1638,Z1638⟩,⟨(R Z2556 u117 117),Z6354,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4060,(R Z7136 u28 28),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4472,(R (R Z7529 u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z1013 84),Z5263,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1834,(R Z5793 u107 107),Z1834,Z1834⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6616,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z326 71),Z4664,(R Z7744 u28 28),(R u71 Z326 71)⟩,⟨Z1177,(R Z5385 u107 107),Z1177,Z1177⟩,⟨(R u57 Z2095 57),Z6004,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z6817,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z555,(R Z4832 u76 76),Z555,Z555⟩,⟨(R u91 Z1390 91),Z5590,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2310,Z6180,Z2310,Z2310⟩,⟨Z3642,(R Z6995 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z800,Z4950,Z800,Z800⟩,⟨(R u65 Z1694 65),(R Z5702 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,Z6404,Z2619,Z2619⟩,⟨Z4200,(R (R Z7222 u40 40) u104 104),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4516,(R Z7594 u28 28),(R Z162 u20 20)⟩,⟨Z1054,Z5287,Z1054,Z1054⟩,⟨Z1879,(R Z5814 u107 107),Z1879,Z1879⟩,⟨(R u121 Z2951 121),Z6664,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4698,(R (R (R (R Z7761 u28 28) u40 40) u104 104) u116 116),(R u71 Z362 71)⟩,⟨(R u84 Z1215 84),Z5406,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2166,Z6046,Z2166,Z2166⟩,⟨Z3359,(R (R Z6851 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z652,(R Z4861 u76 76),Z652,Z652⟩,⟨Z1459,Z5629,Z1459,Z1459⟩,⟨(R u63 Z2409 63),(R Z6228 u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3824,(R Z7054 u77 77),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z847 65),(R Z5012 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1739,(R Z5728 u117 117),Z1739,Z1739⟩,⟨Z2667,Z6450,Z2667,Z2667⟩,⟨Z4268,(R (R (R Z7285 u40 40) u104 104) u116 116),Z4268,Z4268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4374,(R (R Z7395 u77 77) u116 116),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),Z5045,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1763,(R Z5756 u107 107),Z1763,Z1763⟩,⟨(R u126 Z2809 126),Z6532,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z268,Z4580,Z7659,Z268⟩,⟨Z1114,Z5350,Z1114,Z1114⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z5847 u117 117),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3020 57),Z6720,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z452,(R Z4749 u76 76),(R (R Z7818 u40 40) u104 104),Z452⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5542 u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2245,Z6112,Z2245,Z2245⟩,⟨Z3446,Z6887,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z719 7),(R Z4884 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u91 Z1585 91),(R Z5663 u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6316,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨(R Z4024 u76 76),(R Z7108 u28 28),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4428,(R (R Z7474 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u84 Z950 84),Z5239,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1815 u107 107),Z5776,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2857,Z6572,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z303 7),Z4628,(R (R Z7713 u40 40) u104 104),(R u7 Z303 7)⟩,⟨(R u7 Z1146 7),Z5371,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z5964,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3120 u128 128),(R Z6772 u77 77),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4797 u76 76),(R Z7851 u116 116),(R Z492 u76 76)⟩,⟨(R Z1340 u94 94),Z5563,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2261,Z6148,Z2261,Z2261⟩,⟨Z3521,Z6932,Z3521,Z3521⟩⟩,⟨⟨Z774,(R Z4928 u107 107),Z774,Z774⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5683 u117 117),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6362 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4084,(R (R Z7158 u40 40) u104 104),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4480 u107 107),(R Z7555 u116 116),(R u65 Z70 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5268 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1848,(R (R Z5798 u107 107) u117 117),Z1848,Z1848⟩,⟨(R (R Z2928 u104 104) u128 128),Z6632,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4674,(R (R (R Z7749 u28 28) u40 40) u104 104),(R u71 Z330 71)⟩,⟨Z1196,Z5390,Z1196,Z1196⟩,⟨(R u121 Z2119 121),(R (R Z6012 u40 40) u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,Z6823,Z3319,Z3319⟩⟩,⟨⟨Z564,(R (R Z4840 u76 76) u107 107),Z564,Z564⟩,⟨(R u91 Z1421 91),Z5606,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6188,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3649,(R (R Z6999 u28 28) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R Z807 u76 76),Z4977,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1701 65),Z5711,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2631,Z6420,Z2631,Z2631⟩,⟨Z4212,(R Z7251 u28 28),Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4531,Z7601,(R u84 Z179 84)⟩,⟨(R Z1073 u117 117),(R Z5294 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1895,Z5820,Z1895,Z1895⟩,⟨(R u121 Z2955 121),(R (R Z6674 u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4704,(R Z7765 u28 28),(R u71 Z368 71)⟩,⟨Z1224,(R Z5413 u117 117),Z1224,Z1224⟩,⟨(R Z2185 u110 110),Z6056,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3378,(R Z6861 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z663,(R Z4865 u76 76),Z663,Z663⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5636,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2429,(R Z6244 u77 77),Z2429,Z2429⟩,⟨(R Z3976 u76 76),(R Z7062 u77 77),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨Z859,Z5018,Z859,Z859⟩,⟨Z1744,Z5733,Z1744,Z1744⟩,⟨Z2672,Z6464,Z2672,Z2672⟩,⟨(R Z4278 u107 107),(R (R Z7297 u28 28) u77 77),(R Z4278 u107 107),(R Z4278 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4390,Z7420,(R u65 Z25 65)⟩,⟨Z908,(R Z5051 u117 117),Z908,Z908⟩,⟨Z1773,Z5761,Z1773,Z1773⟩,⟨(R u126 Z2816 126),(R Z6544 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z287,(R Z4594 u107 107),(R (R Z7668 u40 40) u104 104),Z287⟩,⟨(R Z1124 u94 94),Z5355,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5854,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z3032 57),(R Z6738 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z462,(R Z4777 u76 76),(R (R (R Z7825 u40 40) u104 104) u116 116),Z462⟩,⟨Z1296,(R Z5547 u117 117),Z1296,Z1296⟩,⟨Z2249,Z6120,Z2249,Z2249⟩,⟨Z3471,Z6895,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4890 u76 76) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1606,(R Z5668 u117 117),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z6328,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z4032 u76 76),Z7122,(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4448,Z7503,(R u1 Z41 1)⟩,⟨(R u84 Z998 84),(R Z5249 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1820,Z5781,Z1820,Z1820⟩,⟨(R Z2874 u117 117),(R (R Z6584 u40 40) u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4640,(R (R Z7724 u40 40) u104 104),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z5376,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z5976,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3197 126),Z6787,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4820 u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1374 91),Z5575,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2282,Z6160,Z2282,Z2282⟩,⟨Z3546,Z6940,Z3546,Z3546⟩⟩,⟨⟨Z782,(R Z4933 u117 117),Z782,Z782⟩,⟨Z1659,Z5691,Z1659,Z1659⟩,⟨Z2596,Z6376,Z2596,Z2596⟩,⟨Z4100,(R (R Z7178 u28 28) u77 77),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4492,(R Z7568 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1027,Z5272,Z1027,Z1027⟩,⟨(R Z1866 u104 104),(R (R Z5803 u107 107) u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2940 57),Z6640,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,Z4682,(R Z7753 u28 28),Z334⟩,⟨(R Z1203 u20 20),Z5395,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,(R Z6022 u116 116),Z2136,Z2136⟩,⟨Z3323,(R Z6842 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z606,(R (R Z4845 u76 76) u117 117),Z606,Z606⟩,⟨(R u91 Z1427 91),Z5615,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2345 u77 77) u110 110),Z6202,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3666,(R Z7025 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u1 Z814 1),Z4989,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5715,Z1712,Z1712⟩,⟨Z2657,(R (R Z6430 u40 40) u104 104),Z2657,Z2657⟩,⟨Z4236,Z7261,Z4236,Z4236⟩⟩⟩,⟨⟨⟨Z194,Z4543,Z7622,Z194⟩,⟨Z1077,Z5301,Z1077,Z1077⟩,⟨Z1902,Z5826,Z1902,Z1902⟩,⟨(R u121 Z2959 121),(R (R (R Z6684 u40 40) u104 104) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4715 u117 117),(R (R Z7777 u40 40) u104 104),(R u1 Z395 1)⟩,⟨Z1232,Z5518,Z1232,Z1232⟩,⟨Z2194,Z6072,Z2194,Z2194⟩,⟨Z3386,Z6866,Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z4870 u76 76) u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z5643 u117 117),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6260 u77 77),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨(R Z3998 u76 76),Z7070,(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩,⟨⟨Z884,(R (R Z5025 u107 107) u117 117),Z884,Z884⟩,⟨Z1751,Z5738,Z1751,Z1751⟩,⟨Z2680,(R (R Z6476 u40 40) u104 104),Z2680,Z2680⟩,⟨Z4291,(R Z7337 u77 77),Z4291,Z4291⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4301,(R (R Z7358 u28 28) u77 77),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),(R Z5032 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1756,Z5744,Z1756,Z1756⟩,⟨Z2731,Z6500,Z2731,Z2731⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4556 u107 107),(R Z7645 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5308 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z1922 u117 117),(R Z5833 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2964 121),(R Z6702 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4739 u76 76),Z7799,(R u65 Z421 65)⟩,⟨(R Z1256 u27 27),Z5525,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2209,Z6092,Z2209,Z2209⟩,⟨Z3422,(R (R Z6874 u40 40) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R Z4876 u76 76),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨(R u63 Z1562 63),Z5650,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6292 u77 77),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R Z4010 u76 76),Z7079,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4408 u117 117),(R Z7450 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z5200,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1790,Z5768,Z1790,Z1790⟩,⟨(R u63 Z2827 63),(R Z6554 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z292,(R Z4610 u107 107),Z7682,Z292⟩,⟨(R u7 Z1132 7),Z5360,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,(R Z5863 u117 117),Z1977,Z1977⟩,⟨Z3079,(R Z6748 u77 77),Z3079,Z3079⟩⟩,⟨⟨Z484,(R Z4789 u76 76),(R (R Z7843 u40 40) u104 104),Z484⟩,⟨Z1316,(R Z5554 u107 107),Z1316,Z1316⟩,⟨Z2254,Z6134,Z2254,Z2254⟩,⟨Z3498,(R Z6917 u77 77),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z751 71),(R Z4896 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z5675 u107 107),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),(R Z6344 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4043 u76 76),(R Z7133 u28 28),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4463,(R Z7525 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z1007 84),(R Z5259 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1828,(R Z5790 u107 107),Z1828,Z1828⟩,⟨Z2885,(R (R Z6610 u40 40) u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z322 71),Z4652,(R Z7737 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z5382 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R Z5990 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z3230 63),Z6795,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z550,(R Z4828 u76 76),Z550,Z550⟩,⟨(R u91 Z1387 91),(R Z5582 u117 117),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6172 u77 77),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3610,Z6976,Z3610,Z3610⟩⟩,⟨⟨Z794,Z4946,Z794,Z794⟩,⟨(R u1 Z1678 1),(R Z5698 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2611,(R Z6394 u116 116),Z2611,Z2611⟩,⟨Z4115,Z7199,Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4505,(R Z7590 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,(R Z5280 u107 107),Z1047,Z1047⟩,⟨Z1871,(R Z5809 u107 107),Z1871,Z1871⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6652,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z340 7),Z4688,(R Z7758 u28 28),(R u7 Z340 7)⟩,⟨Z1210,Z5403,Z1210,Z1210⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6038 u77 77),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3352,(R Z6847 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z621,(R Z4857 u76 76),Z621,Z621⟩,⟨(R u84 Z1438 84),(R Z5623 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2403,(R (R Z6216 u40 40) u104 104),Z2403,Z2403⟩,⟨Z3800,Z7049,Z3800,Z3800⟩⟩,⟨⟨(R u65 Z840 65),Z5007,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R (R Z5721 u107 107) u117 117),Z1729,Z1729⟩,⟨(R Z2663 u116 116),(R Z6444 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4248,(R (R Z7278 u40 40) u104 104),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4307,(R (R (R Z7383 u40 40) u77 77) u104 104),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),Z5040,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1760,(R Z5753 u107 107),Z1760,Z1760⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z6516 u40 40) u104 104),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z263,Z4564,(R (R Z7650 u28 28) u116 116),Z263⟩,⟨Z1105,Z5338,Z1105,Z1105⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z5843 u117 117),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6714,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4745 u76 76),(R (R Z7808 u40 40) u104 104),(R Z436 u77 77)⟩,⟨(R u121 Z1271 121),Z5530,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,Z6104,Z2242,Z2242⟩,⟨Z3441,(R Z6879 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z710 7),(R Z4880 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1581,(R Z5659 u117 117),Z1581,Z1581⟩,⟨Z2487,Z6308,Z2487,Z2487⟩,⟨(R Z4020 u76 76),Z7086,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4415,Z7457,(R u65 Z34 65)⟩,⟨(R Z943 u27 27),Z5222,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1797,Z5772,Z1797,Z1797⟩,⟨(R u63 Z2839 63),(R (R Z6564 u28 28) u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z296,(R Z4615 u107 107),(R Z7696 u28 28),Z296⟩,⟨(R u7 Z1141 7),Z5368,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z5956,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z6759 u40 40) u104 104),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4794 u76 76),(R (R (R Z7848 u40 40) u104 104) u116 116),(R Z488 u76 76)⟩,⟨(R Z1337 u94 94),Z5559,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2258,Z6142,Z2258,Z2258⟩,⟨Z3505,(R Z6923 u77 77),Z3505,Z3505⟩⟩,⟨⟨Z770,Z4921,Z770,Z770⟩,⟨Z1640,Z5680,Z1640,Z1640⟩,⟨Z2560,Z6356,Z2560,Z2560⟩,⟨Z4068,(R (R Z7147 u40 40) u104 104),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4474,(R Z7530 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),(R Z5264 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1838,(R Z5794 u107 107),Z1838,Z1838⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z6620,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z327 71),Z4666,(R Z7745 u28 28),(R u71 Z327 71)⟩,⟨Z1182,(R (R Z5386 u107 107) u117 117),Z1182,Z1182⟩,⟨(R u57 Z2102 57),Z6006,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z6818,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z557,(R (R Z4834 u76 76) u117 117),Z557,Z557⟩,⟨(R u91 Z1391 91),Z5591,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2313,Z6182,Z2313,Z2313⟩,⟨Z3644,(R (R (R Z6996 u28 28) u40 40) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z804,Z4966,Z804,Z804⟩,⟨(R u65 Z1695 65),(R Z5703 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,Z6408,Z2620,Z2620⟩,⟨Z4204,Z7232,Z4204,Z4204⟩⟩⟩,⟨⟨⟨Z163,Z4522,(R (R Z7595 u28 28) u116 116),Z163⟩,⟨Z1060,(R Z5288 u117 117),Z1060,Z1060⟩,⟨Z1888,Z5817,Z1888,Z1888⟩,⟨(R u121 Z2952 121),(R Z6666 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4699,(R (R (R Z7762 u28 28) u40 40) u104 104),(R u71 Z363 71)⟩,⟨(R u84 Z1219 84),Z5409,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2171,Z6048,Z2171,Z2171⟩,⟨Z3372,Z6852,Z3372,Z3372⟩⟩,⟨⟨Z653,(R Z4862 u76 76),Z653,Z653⟩,⟨Z1461,Z5630,Z1461,Z1461⟩,⟨(R u63 Z2413 63),Z6232,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3854,(R Z7056 u77 77),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z849 65),Z5015,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,Z5729,Z1740,Z1740⟩,⟨Z2668,Z6452,Z2668,Z2668⟩,⟨Z4272,Z7287,Z4272,Z4272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4376,Z7402,(R u65 Z22 65)⟩,⟨(R u84 Z905 84),(R Z5047 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1764,(R (R Z5757 u107 107) u117 117),Z1764,Z1764⟩,⟨(R u126 Z2812 126),(R Z6536 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z269,Z4582,Z7660,Z269⟩,⟨Z1118,Z5352,Z1118,Z1118⟩,⟨Z1957,(R Z5848 u117 117),Z1957,Z1957⟩,⟨(R u57 Z3021 57),Z6725,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z453,(R Z4773 u76 76),Z7822,Z453⟩,⟨(R u121 Z1279 121),Z5543,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2246,Z6114,Z2246,Z2246⟩,⟨Z3447,Z6889,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z720 7),(R Z4886 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u91 Z1590 91),Z5665,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6318,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨(R Z4026 u76 76),Z7112,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4432,Z7483,(R u1 Z38 1)⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5243 u117 117),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R Z1816 u107 107),Z5777,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2858,Z6576,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z305 7),Z4632,Z7717,(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R Z5373 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),(R Z5968 u77 77),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6773 u77 77),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z493,(R Z4816 u76 76),(R Z7852 u116 116),Z493⟩,⟨(R u91 Z1368 91),Z5564,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2262,(R (R Z6150 u40 40) u104 104),Z2262,Z2262⟩,⟨Z3522,Z6934,Z3522,Z3522⟩⟩,⟨⟨Z777,Z4929,Z777,Z777⟩,⟨(R (R Z1656 u94 94) u128 128),Z5684,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6368,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R Z4088 u107 107),Z7159,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4482,(R (R Z7557 u40 40) u104 104),(R u65 Z71 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5269,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1853,(R Z5799 u107 107),Z1853,Z1853⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z6634 u40 40) u104 104),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4676,(R Z7750 u28 28),(R u71 Z331 71)⟩,⟨Z1197,Z5391,Z1197,Z1197⟩,⟨(R u121 Z2126 121),Z6014,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3320,Z6828,Z3320,Z3320⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z4842 u76 76),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z5608 u107 107),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6194 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3651,(R Z7000 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z809 u76 76),Z4983,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1703 65),Z5712,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z6422,Z2632,Z2632⟩,⟨Z4224,(R Z7253 u28 28),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4536,Z7612,(R u84 Z183 84)⟩,⟨(R Z1074 u117 117),Z5296,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1897,Z5821,Z1897,Z1897⟩,⟨(R u121 Z2956 121),(R (R Z6676 u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z4709 u117 117),(R (R Z7766 u28 28) u116 116),Z387⟩,⟨(R u84 Z1225 84),Z5415,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2186,Z6058,Z2186,Z2186⟩,⟨Z3382,Z6863,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4866 u76 76),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5638,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2431,(R Z6248 u77 77),Z2431,Z2431⟩,⟨(R Z3984 u76 76),(R (R (R Z7063 u40 40) u77 77) u104 104),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨Z864,Z5019,Z864,Z864⟩,⟨Z1746,(R Z5734 u117 117),Z1746,Z1746⟩,⟨Z2674,Z6468,Z2674,Z2674⟩,⟨Z4284,(R Z7298 u77 77),Z4284,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4392,Z7425,(R u65 Z26 65)⟩,⟨Z909,(R Z5052 u117 117),Z909,Z909⟩,⟨Z1779,Z5763,Z1779,Z1779⟩,⟨(R u126 Z2818 126),(R Z6546 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z288,(R Z4596 u107 107),Z7672,Z288⟩,⟨(R Z1126 u94 94),Z5356,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5855,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z3046 121),Z6742,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z472,(R Z4779 u76 76),Z7827,Z472⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5549,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2250,Z6124,Z2250,Z2250⟩,⟨Z3472,(R (R Z6896 u40 40) u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z739 71),(R Z4891 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1614,Z5670,Z1614,Z1614⟩,⟨(R u57 Z2512 57),(R (R Z6330 u40 40) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R (R Z4036 u76 76) u117 117),(R Z7128 u28 28),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4452,Z7505,(R u1 Z42 1)⟩,⟨(R u84 Z999 84),Z5250,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1821,(R Z5783 u117 117),Z1821,Z1821⟩,⟨(R (R Z2875 u117 117) u127 127),Z6592,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4641,(R (R Z7726 u40 40) u104 104),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),Z5377,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z5978,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3204 126),(R (R Z6788 u40 40) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4821 u76 76),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1375 91),(R Z5577 u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2285,(R Z6162 u116 116),Z2285,Z2285⟩,⟨Z3547,Z6943,Z3547,Z3547⟩⟩,⟨⟨Z783,Z4935,Z783,Z783⟩,⟨(R u1 Z1663 1),Z5693,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,Z6380,Z2605,Z2605⟩,⟨Z4104,(R Z7182 u77 77),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4494,Z7570,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1030,(R Z5273 u117 117),Z1030,Z1030⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5804 u107 107),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2941 57),Z6644,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4683,(R (R (R Z7754 u28 28) u40 40) u104 104),(R u7 Z335 7)⟩,⟨(R Z1205 u20 20),Z5397,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2140,(R Z6024 u116 116),Z2140,Z2140⟩,⟨Z3325,(R (R (R Z6843 u28 28) u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z609,(R Z4846 u76 76),Z609,Z609⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5617 u107 107),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R (R Z2346 u77 77) u110 110),Z6204,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3668,Z7031,Z3668,Z3668⟩⟩,⟨⟨(R u1 Z817 1),Z4992,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1717,(R Z5717 u107 107),Z1717,Z1717⟩,⟨Z2658,(R (R Z6432 u40 40) u104 104),Z2658,Z2658⟩,⟨(R Z4239 u117 117),(R (R Z7267 u40 40) u104 104),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4544,Z7627,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5303 u117 117),Z1079,Z1079⟩,⟨Z1908,(R Z5828 u117 117),Z1908,Z1908⟩,⟨(R u121 Z2960 121),(R (R Z6686 u40 40) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4716 u117 117),(R (R Z7782 u40 40) u104 104),(R u1 Z398 1)⟩,⟨Z1235,Z5519,Z1235,Z1235⟩,⟨Z2196,Z6076,Z2196,Z2196⟩,⟨Z3388,Z6868,Z3388,Z3388⟩⟩,⟨⟨Z689,(R (R Z4871 u76 76) u107 107),Z689,Z689⟩,⟨(R (R Z1497 u77 77) u94 94),Z5644,(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨(R Z2451 u127 127),(R Z6272 u77 77),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨(R Z4000 u76 76),(R Z7072 u28 28),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩,⟨⟨(R Z885 u20 20),(R Z5026 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1752,(R Z5739 u117 117),Z1752,Z1752⟩,⟨Z2683,Z6484,Z2683,Z2683⟩,⟨Z4292,(R Z7342 u77 77),Z4292,Z4292⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4303,(R (R Z7359 u28 28) u77 77),(R u1 Z15 1)⟩,⟨Z895,Z5034,Z895,Z895⟩,⟨Z1757,Z5745,Z1757,Z1757⟩,⟨Z2735,Z6508,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4558,(R Z7646 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5310,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z1923 u117 117),Z5835,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6704 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4740 u76 76),(R Z7801 u116 116),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5526,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2210 u171 171),(R Z6094 u116 116),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3425,(R (R Z6875 u40 40) u104 104),Z3425,Z3425⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4877 u76 76),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u63 Z1563 63),(R Z5654 u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6296,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R Z4012 u76 76),Z7081,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4412,(R (R Z7451 u28 28) u116 116),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),Z5202,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1791,Z5769,Z1791,Z1791⟩,⟨(R u63 Z2830 63),(R Z6556 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z293,(R Z4612 u107 107),(R Z7687 u116 116),Z293⟩,⟨(R u7 Z1135 7),Z5361,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R Z5864 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z6754 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z485,(R (R Z4790 u76 76) u107 107),(R (R (R Z7844 u40 40) u104 104) u116 116),Z485⟩,⟨Z1322,(R (R Z5555 u107 107) u117 117),Z1322,Z1322⟩,⟨Z2255,Z6136,Z2255,Z2255⟩,⟨Z3500,(R Z6918 u77 77),Z3500,Z3500⟩⟩,⟨⟨(R Z754 u77 77),(R (R Z4898 u76 76) u117 117),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5676 u107 107) u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2547 121),Z6348,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4044 u76 76),(R Z7134 u28 28),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4464,(R Z7527 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),Z5260,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1832,(R Z5791 u107 107),Z1832,Z1832⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R Z6612 u40 40) u104 104),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4658 u117 117),(R (R Z7739 u28 28) u116 116),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R Z5383 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2091 57),(R Z5992 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u63 Z3231 63),Z6806,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z551,(R (R Z4829 u76 76) u107 107),Z551,Z551⟩,⟨(R u91 Z1388 91),Z5584,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2294 u76 76),Z6176,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3611,Z6981,Z3611,Z3611⟩⟩,⟨⟨Z798,(R Z4948 u117 117),Z798,Z798⟩,⟨(R u65 Z1689 65),Z5699,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2612 u116 116),(R Z6396 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4116,(R Z7217 u28 28),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4506,(R (R (R Z7592 u28 28) u40 40) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R (R Z5281 u107 107) u117 117),Z1049,Z1049⟩,⟨Z1873,(R (R Z5811 u107 107) u117 117),Z1873,Z1873⟩,⟨(R u121 Z2949 121),(R (R Z6654 u40 40) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4695 u117 117),(R (R (R Z7759 u28 28) u40 40) u104 104),(R u7 Z342 7)⟩,⟨Z1212,(R Z5404 u117 117),Z1212,Z1212⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6040 u77 77),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3353,Z6849,Z3353,Z3353⟩⟩,⟨⟨Z623,(R (R Z4859 u76 76) u107 107),Z623,Z623⟩,⟨Z1447,Z5627,Z1447,Z1447⟩,⟨(R u63 Z2404 63),Z6224,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3821,Z7050,Z3821,Z3821⟩⟩,⟨⟨(R u65 Z843 65),(R Z5008 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1731,(R Z5722 u107 107),Z1731,Z1731⟩,⟨(R Z2664 u116 116),Z6446,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4260,Z7279,Z4260,Z4260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4308,(R (R Z7386 u77 77) u116 116),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),(R Z5043 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1761,(R Z5754 u107 107),Z1761,Z1761⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6524,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z265,Z4568,(R Z7651 u28 28),Z265⟩,⟨Z1108,Z5344,Z1108,Z1108⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z5844,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3018,Z6717,Z3018,Z3018⟩⟩,⟨⟨Z440,(R (R Z4747 u76 76) u117 117),(R (R (R Z7810 u40 40) u104 104) u116 116),Z440⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5534,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2243,(R Z6108 u77 77),Z2243,Z2243⟩,⟨Z3443,(R Z6881 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z714 7),(R Z4881 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1582,Z5660,Z1582,Z1582⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6310 u28 28),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨(R Z4022 u76 76),Z7089,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨Z35,Z4416,(R (R Z7469 u40 40) u104 104),Z35⟩,⟨(R u91 (R u84 Z945 84) 91),Z5227,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R Z1813 u107 107),Z5774,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u63 Z2840 63),(R Z6566 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z297,(R Z4616 u107 107),Z7699,Z297⟩,⟨(R u7 Z1143 7),(R Z5369 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z5958,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6760,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4795 u76 76) u117 117),(R Z7849 u116 116),(R Z489 u76 76)⟩,⟨Z1338,Z5561,Z1338,Z1338⟩,⟨Z2259,Z6144,Z2259,Z2259⟩,⟨Z3517,(R Z6926 u77 77),Z3517,Z3517⟩⟩,⟨⟨Z771,Z4926,Z771,Z771⟩,⟨Z1649,Z5681,Z1649,Z1649⟩,⟨Z2564,Z6358,Z2564,Z2564⟩,⟨Z4076,(R (R Z7153 u40 40) u104 104),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4476,Z7533,(R u65 Z68 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5265,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1839 u40 40) u164 164),(R Z5796 u107 107),(R (R Z1839 u40 40) u164 164),(R (R Z1839 u40 40) u164 164)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6622 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4667,(R (R Z7746 u28 28) u116 116),(R u71 Z328 71)⟩,⟨Z1186,(R Z5387 u107 107),Z1186,Z1186⟩,⟨(R u121 Z2115 121),Z6008,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z6819 u28 28),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z559,(R Z4836 u76 76),Z559,Z559⟩,⟨(R u91 Z1392 91),Z5596,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6184,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3645,(R Z6997 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z805 u76 76),Z4971,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1698 65),Z5705,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z6412 u28 28),Z2623,Z2623⟩,⟨Z4208,Z7247,Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4524,(R Z7596 u28 28),(R Z164 u20 20)⟩,⟨Z1070,Z5289,Z1070,Z1070⟩,⟨Z1893,Z5818,Z1893,Z1893⟩,⟨(R u121 Z2953 121),(R Z6668 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4700,(R Z7763 u28 28),(R u71 Z365 71)⟩,⟨(R u84 Z1221 84),Z5410,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2177,Z6052,Z2177,Z2177⟩,⟨Z3373,(R (R Z6858 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z654,(R Z4863 u76 76),Z654,Z654⟩,⟨Z1464,Z5632,Z1464,Z1464⟩,⟨(R u63 Z2418 63),(R Z6236 u77 77),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3866,(R (R Z7058 u28 28) u77 77),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z854 65),Z5016,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1741,Z5730,Z1741,Z1741⟩,⟨Z2669,(R Z6456 u28 28),Z2669,Z2669⟩,⟨Z4274,(R Z7293 u77 77),Z4274,Z4274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4380,Z7405,(R u65 Z23 65)⟩,⟨(R u84 Z906 84),Z5048,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1765,(R Z5758 u107 107),Z1765,Z1765⟩,⟨(R u126 Z2813 126),(R Z6538 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z270,Z4584,Z7663,Z270⟩,⟨Z1121,Z5353,Z1121,Z1121⟩,⟨Z1960,Z5850,Z1960,Z1960⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6726 u40 40) u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z456,(R Z4774 u76 76),(R (R Z7823 u40 40) u104 104),Z456⟩,⟨(R u121 Z1280 121),Z5544,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,Z6116,Z2247,Z2247⟩,⟨Z3469,(R Z6891 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z722 7),(R Z4887 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u91 Z1591 91),Z5666,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6320,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨(R Z4028 u76 76),Z7117,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4434 u107 107),(R Z7486 u116 116),(R u1 Z39 1)⟩,⟨(R u91 Z958 91),Z5245,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1817 u107 107),(R Z5779 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6580,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4633 u117 117),(R (R Z7718 u40 40) u104 104),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),Z5374,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z5970,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z6774 u40 40) u77 77) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4817 u76 76) u107 107),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1372 91),Z5570,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2279,(R (R Z6152 u40 40) u104 104),Z2279,Z2279⟩,⟨Z3524,(R Z6936 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z779,Z4931,Z779,Z779⟩,⟨(R Z1657 u128 128),Z5685,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6370,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4092,(R (R (R Z7165 u40 40) u104 104) u116 116),Z4092,Z4092⟩⟩⟩,⟨⟨⟨Z87,Z4484,(R (R Z7558 u40 40) u104 104),Z87⟩,⟨(R (R u84 Z1022 84) u116 116),Z5270,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1859,(R Z5800 u107 107),Z1859,Z1859⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z6636 u40 40) u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4679 u117 117),(R Z7751 u28 28),(R u71 Z332 71)⟩,⟨Z1198,(R Z5393 u117 117),Z1198,Z1198⟩,⟨(R u121 Z2128 121),Z6016,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,Z6838,Z3321,Z3321⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z4843 u76 76),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R u91 Z1424 91),Z5609,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2332,(R Z6196 u28 28),Z2332,Z2332⟩,⟨Z3663,Z7003,Z3663,Z3663⟩⟩,⟨⟨(R Z810 u76 76),Z4985,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1704 65),(R Z5713 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2634 u179 179),Z6424,(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨Z4228,(R Z7254 u28 28),Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4539 u117 117),(R (R Z7613 u40 40) u104 104),(R u84 Z186 84)⟩,⟨(R Z1075 u117 117),Z5298,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1898,(R Z5824 u117 117),Z1898,Z1898⟩,⟨(R u121 Z2957 121),(R (R Z6680 u40 40) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4712 u117 117),(R Z7767 u28 28),(R u1 Z389 1)⟩,⟨(R u84 Z1226 84),Z5513,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2187 u110 110),Z6060,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3384,(R (R Z6864 u40 40) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z4868 u76 76) u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1484,(R Z5639 u117 117),Z1484,Z1484⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6252 u77 77),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨(R Z3988 u76 76),(R Z7067 u77 77),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨Z873,(R Z5022 u107 107),Z873,Z873⟩,⟨Z1749,Z5735,Z1749,Z1749⟩,⟨Z2677,Z6470,Z2677,Z2677⟩,⟨Z4286,(R Z7301 u77 77),Z4286,Z4286⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4400,Z7428,(R u65 Z27 65)⟩,⟨Z910,Z5054,Z910,Z910⟩,⟨Z1782,(R Z5764 u117 117),Z1782,Z1782⟩,⟨(R Z2821 u117 117),(R Z6548 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z289,(R Z4598 u107 107),(R (R Z7673 u40 40) u104 104),Z289⟩,⟨(R Z1127 u94 94),Z5357,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5857 u117 117),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z6743 u40 40) u104 104),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z473,(R (R Z4780 u76 76) u117 117),(R Z7828 u116 116),Z473⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5551 u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2251,Z6126,Z2251,Z2251⟩,⟨Z3473,Z6900,Z3473,Z3473⟩⟩,⟨⟨(R u71 Z740 71),(R Z4892 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5672 u107 107),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2518 57),(R (R Z6332 u40 40) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4038 u76 76),(R Z7130 u28 28),(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4456 u117 117),Z7506,(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),Z5255,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1822,(R Z5784 u117 117),Z1822,Z1822⟩,⟨(R Z2876 u127 127),Z6600,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4642,Z7727,(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R Z5378 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2024 u104 104),Z5980,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6789,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4822 u76 76) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1378 91),Z5578,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6164 u116 116),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3550,Z6953,Z3550,Z3550⟩⟩,⟨⟨Z784,Z4940,Z784,Z784⟩,⟨(R u1 Z1666 1),(R Z5694 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u116 116),(R (R Z6382 u40 40) u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R Z4108 u117 117),(R Z7192 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4496,Z7572,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z5275,Z1032,Z1032⟩,⟨(R Z1868 u116 116),(R Z5805 u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2945 57),(R Z6646 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4684,(R Z7755 u28 28),(R u7 Z336 7)⟩,⟨Z1206,(R Z5399 u117 117),Z1206,Z1206⟩,⟨Z2151,Z6028,Z2151,Z2151⟩,⟨Z3326,(R Z6844 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z615,(R Z4847 u76 76),Z615,Z615⟩,⟨(R u84 Z1431 84),(R Z5618 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2347 u77 77),Z6208,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3756,(R Z7034 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z823 1),Z4996,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,(R Z5718 u107 107),Z1723,Z1723⟩,⟨(R Z2660 u116 116),Z6436,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4240 u117 117),Z7272,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4546,(R Z7633 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,Z5304,Z1082,Z1082⟩,⟨Z1919,Z5829,Z1919,Z1919⟩,⟨(R u121 Z2961 121),(R (R Z6688 u40 40) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4722,(R (R Z7787 u40 40) u104 104),(R u1 Z404 1)⟩,⟨(R u57 Z1242 57),Z5522,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6080,Z2198,Z2198⟩,⟨Z3390,(R (R Z6869 u40 40) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R (R Z700 u77 77) u110 110),(R (R (R Z4872 u76 76) u107 107) u117 117),(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R (R Z1498 u77 77) u94 94),Z5645,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R (R Z6276 u40 40) u77 77) u104 104),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨(R Z4002 u76 76),Z7073,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨(R Z887 u20 20),(R Z5027 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1753,Z5740,Z1753,Z1753⟩,⟨(R Z2690 u20 20),(R Z6486 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z4296,(R Z7347 u77 77),Z4296,Z4296⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38141 ok38141)
