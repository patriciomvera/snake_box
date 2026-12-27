import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s18509 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16442523668) (lf 155653) (lf 155653)) (node (lf 3288719399) (lf 12349341728) (lf 3288719399) (lf 3288719399)) (lf 122610245066907) (lf 123155772080156)) (node (node (lf 2214731785) (lf 16845684774) (lf 2214731785) (lf 2214731785)) (node (lf 64875347197990) (lf 8781560015069509140550) (lf 64875347197990) (lf 64875347197990)) (lf 1108012517094375590) (lf 1474612)) (node (node (lf 10738704538) (lf 138002266128458) (lf 10738704538) (lf 10738704538)) (lf 125907840311491) (lf 2023651) (lf 9150620998433449492552)) (node (node (lf 15369281699) (lf 828755799320117260) (lf 15369281699) (lf 15369281699)) (lf 112713566560397) (lf 3326247) (lf 131956025983066))) (node (node (node (lf 2483101701) (lf 1130525562327777302) (lf 2483101701) (lf 2483101701)) (node (lf 12819226791) (lf 101166076461092) (lf 12819226791) (lf 12819226791)) (lf 122610177917086) (lf 9150449846254446313516)) (node (node (lf 14161240211) (lf 138000118644778) (lf 14161240211) (lf 14161240211)) (lf 4362592303) (lf 7449894955) (lf 109963645616186)) (node (node (lf 12819112095) (lf 6272523563778688778248) (lf 12819112095) (lf 12819112095)) (lf 8412670172896167501956) (lf 16712130791) (lf 8855464088253328293964)) (node (node (lf 11879637157) (lf 10066509844) (lf 11879637157) (lf 11879637157)) (lf 16040714443) (lf 3293511) (lf 1130485978969063432))) (node (node (node (lf 13490069641) (lf 1130500274231050272) (lf 13490069641) (lf 13490069641)) (node (lf 16174686381) (lf 101166479114282) (lf 16174686381) (lf 16174686381)) (lf 15369789603) (lf 119858310889516)) (node (node (lf 5972959255) (lf 2007224) (lf 5972959255) (lf 5972959255)) (lf 106115691389105) (lf 13503521126143398363182) (lf 131953878499386)) (node (node (lf 123705863954589) (lf 87970057289736) (lf 123705863954589) (lf 123705863954589)) (lf 57730333745223) (lf 3162371) (lf 119860995244116)) (node (node (lf 3959791659) (lf 1507348) (lf 3959791659) (lf 3959791659)) (lf 48384216547348) (lf 8264916049926136627228) (lf 1103472078054785036))) (node (node (node (lf 918820095555379332) (lf 1130500274499485732) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12550824099) (lf 14899675230) (lf 12550824099) (lf 12550824099)) (lf 1892455) (lf 109963242962996)) (node (node (lf 120409073885339) (lf 1103500669115629636) (lf 120409073885339) (lf 120409073885339)) (lf 13624729795) (lf 132507124990128) (lf 136352327729216)) (node (node (lf 12013838499) (lf 891789696731086860) (lf 12013838499) (lf 12013838499)) (lf 6107537483) (lf 3162383) (lf 1835104)) (node (node (lf 26391299309580) (lf 6494019608349008805910) (lf 26391299309580) (lf 26391299309580)) (lf 8120901705) (lf 8486403079600620503068) (lf 134701180551188)))) (node (node (node (node (lf 548899) (lf 1103469879702585366) (lf 548899) (lf 548899)) (node (lf 4228243499) (lf 111061412429856) (lf 4228243499) (lf 4228243499)) (lf 1126021967331803290) (lf 8855473069064303984668)) (node (node (lf 10805715085) (lf 1103512761730449446) (lf 10805715085) (lf 10805715085)) (node (lf 16711688377) (lf 8781650087062056714310) (lf 16711688377) (lf 16711688377)) (lf 66527500755045) (lf 9150593965840568942644)) (node (node (lf 1302559) (lf 2007144) (lf 1302559) (lf 1302559)) (lf 125908377215173) (lf 2056371) (lf 136352864600136)) (node (node (lf 15369347237) (lf 7010555458514021908492) (lf 15369347237) (lf 15369347237)) (lf 112713499443340) (lf 3309867) (lf 8855473108646722584676))) (node (node (node (lf 4630618117) (lf 1130494776270176282) (lf 4630618117) (lf 4630618117)) (node (lf 62126769446957) (lf 11006705700) (lf 62126769446957) (lf 62126769446957)) (lf 6510280736) (lf 109962706092076)) (node (node (lf 3557007381) (lf 1130512369932877872) (lf 3557007381) (lf 3557007381)) (lf 864796144299262110) (lf 7382581290) (lf 8265096210403906191418)) (node (node (lf 14966579355) (lf 693629111150739464) (lf 14966579355) (lf 14966579355)) (lf 1468229558850879559) (lf 8121139288) (lf 9150621000632472748108)) (node (node (lf 11879637129) (lf 101165807435796) (lf 11879637129) (lf 11879637129)) (lf 1728595) (lf 3178857) (lf 1130496974085505032))) (node (node (node (lf 42334217805837) (lf 1130512368859136032) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174817457) (lf 101166881767472) (lf 16174817457) (lf 16174817457)) (lf 1876069) (lf 125355869110316)) (node (node (lf 5972860937) (lf 16845832296) (lf 5972860937) (lf 5972860937)) (lf 106115624272048) (lf 131957436235950) (lf 112163071557696)) (node (node (lf 123708011454609) (lf 6494019600652427411464) (lf 123708011454609) (lf 123708011454609)) (lf 57729259970569) (lf 3252619) (lf 126458065109076)) (node (node (lf 102816082649251) (lf 13153894420) (lf 102816082649251) (lf 102816082649251)) (lf 134154915848402) (lf 8412526031313100505116) (lf 1130496974353940492))) (node (node (node (lf 385041) (lf 1130514568150859812) (lf 385041) (lf 385041)) (node (lf 3557179428) (lf 130854232637544) (lf 3557179428) (lf 3557179428)) (lf 61029808365607) (lf 112162266251316)) (node (node (lf 981871590655615122) (lf 1130514570432561222) (lf 981871590655615122) (lf 981871590655615122)) (lf 15235375299) (lf 974931) (lf 116561655005256)) (node (node (lf 15235080355) (lf 6493929530858903093260) (lf 15235080355) (lf 15235080355)) (lf 120410282221763) (lf 3293455) (lf 1867876)) (node (node (lf 97318390292621) (lf 111060741341206) (lf 97318390292621) (lf 97318390292621)) (lf 136904298930377) (lf 8412670146501176623132) (lf 138000118136852)))) (node (node (node (node (lf 1597573) (lf 1130496975025029142) (lf 1597573) (lf 1597573)) (node (lf 7449600047) (lf 828755800930730020) (lf 7449600047) (lf 7449600047)) (lf 12913153249393756454942) (lf 7527082324569524437036)) (node (node (lf 11879587985) (lf 138001058709546) (lf 11879587985) (lf 11879587985)) (node (lf 32438948806682) (lf 14899019870) (lf 32438948806682) (lf 32438948806682)) (lf 66527500755017) (lf 8855473082258443518004)) (node (node (lf 2080595991) (lf 134704670769240) (lf 2080595991) (lf 2080595991)) (lf 117111747289221) (lf 9224480056518695862450) (lf 116561923440716)) (node (node (lf 125906229436549) (lf 101164465848332) (lf 125906229436549) (lf 125906229436549)) (lf 5302214727) (lf 3309873) (lf 136354743648356))) (node (node (node (lf 11074084997) (lf 1130511268944838682) (lf 11074084997) (lf 11074084997)) (node (lf 11216124835161333678096) (lf 108862791794726) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 15101264032) (lf 8043735273822407524396)) (node (node (lf 1237015) (lf 1130525564072607792) (lf 1237015) (lf 1237015)) (lf 105565935485086) (lf 16175177901) (lf 1523770)) (node (node (lf 8191210140627843104918) (lf 972852292208459784) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 113263121064130) (lf 136905708437688) (lf 136353133035596)) (node (node (lf 12416491657) (lf 972865486348091412) (lf 12416491657) (lf 12416491657)) (lf 14698586323) (lf 3309935) (lf 1130507969201946632))) (node (node (node (lf 9887797121271134814221) (lf 1130525562998865952) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1466419) (lf 882802290967740464) (lf 1466419) (lf 1466419)) (lf 55531914428452) (lf 131952938975276)) (node (node (lf 10404224882845128286226) (lf 16845881406) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1597507) (lf 131407076245678) (lf 1572928)) (node (node (lf 1008911880453079184) (lf 104462731952136) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 119310502125705) (lf 3211529) (lf 123159932829786)) (node (node (lf 102266125508770) (lf 14898937876) (lf 102266125508770) (lf 102266125508770)) (lf 53332287332425) (lf 8264979100320919928860) (lf 1130507969470382092))) (node (node (node (lf 1695889) (lf 137999715991588) (lf 1695889) (lf 1695889)) (node (lf 134152768102578) (lf 12751536190) (lf 134152768102578) (lf 134152768102578)) (lf 131407143526567) (lf 9150539922645040398388)) (node (node (lf 18143888236565) (lf 1130525565549002822) (lf 18143888236565) (lf 18143888236565)) (lf 55530505183301) (lf 679987) (lf 136352864600136)) (node (node (lf 1351717) (lf 6272613637970259607564) (lf 1351717) (lf 1351717)) (lf 119860459299010) (lf 3178789) (lf 136355548954736)) (node (node (lf 130303739076749) (lf 12349292570) (lf 130303739076749) (lf 130303739076749)) (lf 136354476007624) (lf 125354795368476) (lf 138001460477972)))) (node (node (node (node (lf 106663500726404) (lf 1130511268676403222) (lf 106663500726404) (lf 106663500726404)) (node (lf 16040468655) (lf 7010555471708161441828) (lf 16040468655) (lf 16040468655)) (lf 123160269373646) (lf 8043618180232095678508)) (node (node (lf 10403111059) (lf 1130514568553513002) (lf 10403111059) (lf 10403111059)) (lf 1126004372998013082) (lf 66528037642313) (lf 7822284280641524072506)) (node (node (lf 6375596055) (lf 630578715964833800) (lf 6375596055) (lf 6375596055)) (lf 7822338331541218279556) (lf 2007221) (lf 119860458373196)) (node (node (lf 11745419427) (lf 882782499758440460) (lf 11745419427) (lf 11745419427)) (lf 7449731143) (lf 3195205) (lf 136355548954736))) (node (node (node (lf 13221798021) (lf 1130534358689366042) (lf 13221798021) (lf 13221798021)) (node (lf 16174686383) (lf 7010555475006696325162) (lf 16174686383) (lf 16174686383)) (lf 843875) (lf 119858310889516)) (node (node (lf 2214780949) (lf 134703329247300) (lf 2214780949) (lf 2214780949)) (lf 4362584112) (lf 1080994217999302828) (lf 9150611983537613340730)) (node (node (lf 53330676293661) (lf 7969669054559328321544) (lf 53330676293661) (lf 53330676293661)) (lf 126457663250626) (lf 2056379) (lf 126458065109076)) (node (node (lf 101166211170440) (lf 11140382740) (lf 101166211170440) (lf 101166211170440)) (lf 14698569875) (lf 6641602571436743295004) (lf 1130525561388253192))) (node (node (node (lf 112710479093893) (lf 1130494776941264932) (lf 112710479093893) (lf 112710479093893)) (node (lf 483379) (lf 12752191550) (lf 483379) (lf 483379)) (lf 1099008066820260004) (lf 9150449850652492824628)) (node (node (lf 102815008792731) (lf 1130534361105285182) (lf 102815008792731) (lf 102815008792731)) (lf 13356277955) (lf 7584202800) (lf 123158187999296)) (node (node (lf 2885984291) (lf 118756383326216) (lf 2885984291) (lf 2885984291)) (lf 110514207752328) (lf 3195149) (lf 1785946)) (node (node (lf 26941055131661) (lf 87970996813846) (lf 26941055131661) (lf 26941055131661)) (lf 5973385289) (lf 8412580074508629049372) (lf 1130525561656688652))) (node (node (node (lf 113261375897744) (lf 1130507971215212582) (lf 113261375897744) (lf 113261375897744)) (node (lf 4228276247) (lf 122058944790596) (lf 4228276247) (lf 4228276247)) (lf 135805189808295) (lf 125356405981236)) (node (node (lf 17594132414484) (lf 1130534361642156102) (lf 17594132414484) (lf 17594132414484)) (lf 97926681115941660810297348) (lf 2007267) (lf 8486529204579442917448)) (node (node (lf 10773132750418740527108) (lf 720652913172807692) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 5167988804) (lf 3162407) (lf 8486529214475047567450)) (node (node (lf 1062944631225090188) (lf 7305658338692754096160) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 50033349713947) (lf 119857237147676) (lf 2007060))))) (node (node (node (node (node (lf 286725) (lf 16845176852) (lf 286725) (lf 286725)) (node (lf 4228259887) (lf 107762877497376) (lf 4228259887) (lf 4228259887)) (lf 122610245001371) (lf 8486529180390187106332)) (node (node (lf 3288473609) (lf 1130525563401519142) (lf 3288473609) (lf 3288473609)) (node (lf 12953526453) (lf 118760544075846) (lf 12953526453) (lf 12953526453)) (lf 1108016365720617126) (lf 8265123228703135580212)) (node (node (lf 87971467575436) (lf 1130534361910591562) (lf 87971467575436) (lf 87971467575436)) (lf 125908377182403) (lf 2023635) (lf 126457259802696)) (node (node (lf 125906229436579) (lf 7010528436916257636364) (lf 125906229436579) (lf 125906229436579)) (lf 130305886871693) (lf 3162411) (lf 136354072559706))) (node (node (node (lf 4630585349) (lf 137998776467478) (lf 4630585349) (lf 4630585349)) (node (lf 16040452263) (lf 104464611000356) (lf 16040452263) (lf 16040452263)) (lf 53332690018337) (lf 105564659515436)) (node (node (lf 945853788618670227) (lf 1130534359763107882) (lf 945853788618670227) (lf 945853788618670227)) (lf 11732417495893935505438) (lf 7449698347) (lf 8486403096093294919738)) (node (node (lf 14966595743) (lf 6493884492663606050824) (lf 14966595743) (lf 14966595743)) (lf 1630279) (lf 16645021926) (lf 9150611993433217990732)) (node (node (lf 12416508069) (lf 972859988789870612) (lf 12416508069) (lf 12416508069)) (lf 14966972615) (lf 3342663) (lf 1130488177992351752))) (node (node (node (lf 109960827576452) (lf 134702523744288) (lf 109960827576452) (lf 109960827576452)) (node (lf 132504104607917) (lf 855777394668585002) (lf 132504104607917) (lf 132504104607917)) (lf 15504007363) (lf 9150593961442522431532)) (node (node (lf 5972877321) (lf 2056376) (lf 5972877321) (lf 5972877321)) (lf 106115691389089) (lf 132507192058063) (lf 136351925076026)) (node (node (lf 106113677893777) (lf 7969714090555602108424) (lf 106113677893777) (lf 106113677893777)) (lf 48933166964745) (lf 3187075) (lf 123159530176596)) (node (node (lf 10994520702001000833058) (lf 118759604551700) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734747664404) (lf 8412490002516081475612) (lf 1130493675819008012))) (node (node (node (lf 918828891648401540) (lf 138001058660388) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824083) (lf 1507432) (lf 12550824083) (lf 12550824083)) (lf 61029942616135) (lf 112162266251316)) (node (node (lf 120409073901723) (lf 1130522266879852612) (lf 120409073901723) (lf 120409073901723)) (lf 14161600707) (lf 132507124990128) (lf 112163608428616)) (node (node (lf 15235063971) (lf 9395404812) (lf 15235063971) (lf 15235063971)) (lf 6107553867) (lf 3211535) (lf 126459138850916)) (node (node (lf 24741830492172) (lf 12349259798) (lf 24741830492172) (lf 24741830492172)) (lf 123709622493385) (lf 8412634117704157593628) (lf 137999715434516)))) (node (node (node (node (lf 1161964990027153412) (lf 1130491477466808342) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 7449468971) (lf 909815092638990368) (lf 7449468971) (lf 7449468971)) (lf 1126020317460381850) (lf 126454307012636)) (node (node (lf 11879456909) (lf 1130534359494672422) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261812) (lf 122059347443786) (lf 136352328261812) (lf 136352328261812)) (lf 57731273498697) (lf 123157382692916)) (node (node (lf 2214846491) (lf 2056296) (lf 2214846491) (lf 2214846491)) (lf 117111478853765) (lf 1859795) (lf 116561923440716)) (node (node (lf 12148056197) (lf 7305703363693911605260) (lf 12148056197) (lf 12148056197)) (lf 129756131049612) (lf 3178801) (lf 9150621013826612281444))) (node (node (node (lf 2483200005) (lf 1130496975293464602) (lf 2483200005) (lf 2483200005)) (node (lf 11215908654132681342992) (lf 12349390886) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 123710025179297) (lf 112161729380396)) (node (node (lf 5704491029) (lf 1130514568956166192) (lf 5704491029) (lf 5704491029)) (lf 105565935583406) (lf 6577274922) (lf 9150539925943575281722)) (node (node (lf 12819095703) (lf 720650709317615624) (lf 12819095703) (lf 12819095703)) (lf 1468229558850871362) (lf 8121024600) (lf 126457528238156)) (node (node (lf 12416508041) (lf 855771894291628052) (lf 12416508041) (lf 12416508041)) (lf 6107603027) (lf 3309929) (lf 1130500272620437512))) (node (node (node (lf 9887652997286160605188) (lf 1130514567882424352) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16174686353) (lf 104465416306736) (lf 16174686353) (lf 16174686353)) (lf 57731139018789) (lf 9150620983040286703660)) (node (node (lf 5972959241) (lf 1130511271360757822) (lf 5972959241) (lf 5972959241)) (lf 106115624272032) (lf 1080995317645164718) (lf 116561118134336)) (node (node (lf 864779649745649808) (lf 96766150443016) (lf 864779649745649808) (lf 864779649745649808)) (lf 57730333745161) (lf 3260675) (lf 9150666041026793046100)) (node (node (lf 837765199746654370) (lf 13288128532) (lf 837765199746654370) (lf 837765199746654370)) (lf 134154714497220) (lf 9150395794262824747036) (lf 1103478675124649996))) (node (node (node (lf 1216014783430770704) (lf 16443015204) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 3557179412) (lf 107764890763326) (lf 3557179412) (lf 3557179412)) (lf 65428391780391) (lf 116560312827956)) (node (node (lf 981886983952629915) (lf 16443293766) (lf 981886983952629915) (lf 981886983952629915)) (lf 1613893) (lf 974899) (lf 125357748158536)) (node (node (lf 12013887651) (lf 82472767504396) (lf 12013887651) (lf 12013887651)) (lf 981897982156300482) (lf 3195163) (lf 131956831289446)) (node (node (lf 95119232770189) (lf 10067181590) (lf 95119232770189) (lf 95119232770189)) (lf 123159866671304) (lf 9150539909450900865052) (lf 134701985955860)))) (node (node (node (node (lf 1335443) (lf 1130500273559961622) (lf 1335443) (lf 1335443)) (node (lf 11879702699) (lf 7010528450110397169700) (lf 11879702699) (lf 11879702699)) (lf 1576312102422429726) (lf 8412526040109193527340)) (node (node (lf 792721505079361672) (lf 1130507971483648042) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015911211163) (lf 15972810856) (lf 105015911211163) (lf 105015911211163)) (lf 66528037642341) (lf 126455917625396)) (node (node (lf 4228112411) (lf 138003608305758) (lf 4228112411) (lf 4228112411)) (lf 125907840311429) (lf 2040053) (lf 119860458373196)) (node (node (lf 8412526040113556504708) (lf 104463000387596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6375989323) (lf 3277119) (lf 9150666050922397696102))) (node (node (node (lf 13221568645) (lf 1130512368456482842) (lf 13221568645) (lf 13221568645)) (node (lf 11879702701) (lf 11140923430) (lf 11879702701) (lf 11879702701)) (lf 6913040483) (lf 8265096202707324796972)) (node (node (lf 10604437650) (lf 138000521297968) (lf 10604437650) (lf 10604437650)) (lf 105015844126878) (lf 15906676941) (lf 119859250413626)) (node (node (lf 1318945) (lf 5903633718300100444168) (lf 1318945) (lf 1318945)) (lf 1035941177416278210) (lf 1121531563521802424) (lf 119860995244116)) (node (node (lf 12416589961) (lf 765702099425329172) (lf 12416589961) (lf 12416589961)) (lf 14295916739) (lf 3252619) (lf 1130514566271811592))) (node (node (node (lf 86321394720901) (lf 134700912672800) (lf 86321394720901) (lf 86321394720901)) (node (lf 434227) (lf 108863462883376) (lf 434227) (lf 434227)) (lf 125909316706469) (lf 136350985551916)) (node (node (lf 10404368998033204142098) (lf 1130525565012131902) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4765294659) (lf 1974385) (lf 119859653066816)) (node (node (lf 1008911880453062800) (lf 107761266884616) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 119310502109321) (lf 3293449) (lf 125358956118106)) (node (node (lf 102266259726498) (lf 851988) (lf 102266259726498) (lf 102266259726498)) (lf 66526963769429) (lf 8412553052910864777244) (lf 1130514566540247052))) (node (node (node (lf 1433759) (lf 1130496976098770982) (lf 1433759) (lf 1433759)) (node (lf 134152566751396) (lf 130854635290686) (lf 134152566751396) (lf 134152566751396)) (lf 127008828350631) (lf 116560312827956)) (node (node (lf 18143888236557) (lf 134703462809670) (lf 18143888236557) (lf 18143888236557)) (lf 55531042054213) (lf 64877763379250) (lf 1638472)) (node (node (lf 29140078338083) (lf 7010483400919983849484) (lf 29140078338083) (lf 29140078338083)) (lf 119860593516738) (lf 3195173) (lf 1966192)) (node (node (lf 792728653582860428) (lf 107762474844186) (lf 792728653582860428) (lf 792728653582860428)) (lf 1794139) (lf 131951865233436) (lf 134703328296980)))) (node (node (node (node (lf 1089541) (lf 1130512368188047382) (lf 1089541) (lf 1089541)) (node (lf 11745452199) (lf 7305703376888051138596) (lf 11745452199) (lf 11745452199)) (lf 123160269373598) (lf 102266124582956)) (node (node (lf 12013723795) (lf 16443064362) (lf 12013723795) (lf 12013723795)) (lf 1126002723126591642) (lf 13282196222757368004680) (lf 105565599039546)) (node (node (lf 6375858207) (lf 5682227753418909384712) (lf 6375858207) (lf 6375858207)) (lf 8412634141899923931268) (lf 8121147495) (lf 9150593979034708475980)) (node (node (lf 15503515811) (lf 108861046964236) (lf 15503515811) (lf 15503515811)) (lf 7449862223) (lf 3162439) (lf 1130480481410842632))) (node (node (node (lf 882795696314450053) (lf 1130493677161185312) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 132504104607919) (lf 7305703380186586021930) (lf 132504104607919) (lf 132504104607919)) (lf 811075) (lf 136350985551916)) (node (node (lf 1543675913) (lf 134703463465030) (lf 1543675913) (lf 1543675913)) (lf 4362584096) (lf 1957999) (lf 125356808634426)) (node (node (lf 4362346513) (lf 5903651732698609958920) (lf 4362346513) (lf 4362346513)) (lf 1646665) (lf 2056429) (lf 131955623329876)) (node (node (lf 101166882275464) (lf 792726996127137812) (lf 101166882275464) (lf 101166882275464)) (lf 981901281160872082) (lf 7084324429206577840156) (lf 1130485979237498892))) (node (node (node (lf 112711552835717) (lf 1103475378200330276) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550840499) (lf 13154844740) (lf 12550840499) (lf 12550840499)) (lf 1099004218327990436) (lf 105565196386356)) (node (node (lf 120407194837147) (lf 1130514570298343492) (lf 120407194837147) (lf 120407194837147)) (lf 13624713411) (lf 7584153648) (lf 125357211287616)) (node (node (lf 2886000675) (lf 122054918258696) (lf 2886000675) (lf 2886000675)) (lf 118760746303624) (lf 3244301) (lf 125359358771296)) (node (node (lf 24741897609229) (lf 7969714098252183502870) (lf 24741897609229) (lf 24741897609229)) (lf 8120901717) (lf 8855301932278463594524) (lf 134700240912404))) (node (node (node (lf 1187857) (lf 1103490771497566246) (lf 1187857) (lf 1187857)) (node (lf 4228177943) (lf 13154189380) (lf 4228177943) (lf 4228177943)) (lf 1108016365720846534) (lf 126455917625396)) (node (node (lf 17594132414476) (lf 16443326538) (lf 17594132414476) (lf 17594132414476)) (lf 117111478853827) (lf 2007251) (lf 8855464086054305038408)) (node (node (lf 10773348923200854310916) (lf 7010501415318493364236) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 5167988748) (lf 3211559) (lf 125358956118106)) (node (node (lf 1062946280693858444) (lf 7453232291282698944544) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 51683154083914) (lf 8412724189696705167388) (lf 2056212))))) (node (node (node (node (node (lf 548869) (lf 138004682096660) (lf 548869) (lf 548869)) (node (lf 7449485359) (lf 882793494874718240) (lf 7449485359) (lf 7449485359)) (lf 1126021967331868874) (lf 8855464061865049227292)) (node (node (lf 3288604689) (lf 134701315325990) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184565) (lf 13288407110) (lf 136902151184565) (lf 136902151184565)) (lf 9076870067985174806694) (lf 119858847760436)) (node (node (lf 10537353356) (lf 16443441240) (lf 10537353356) (lf 10537353356)) (lf 117111747322053) (lf 2023603) (lf 9150666034429723279432)) (node (node (lf 12148121765) (lf 7305676342096147333132) (lf 12148121765) (lf 12148121765)) (lf 130305886822541) (lf 3195179) (lf 131956428636256))) (node (node (node (lf 1409392645) (lf 1130534358420930582) (lf 1409392645) (lf 1409392645)) (node (lf 16040583343) (lf 855774096133701668) (lf 16040583343) (lf 16040583343)) (lf 6510329944) (lf 109962706092076)) (node (node (lf 29139004465171) (lf 138001058758704) (lf 29139004465171) (lf 29139004465171)) (lf 106115691405487) (lf 7382777930) (lf 9150485882748046737466)) (node (node (lf 10671579287) (lf 76974940848136) (lf 10671579287) (lf 10671579287)) (lf 1468216364308684866) (lf 2039929) (lf 125358016593996)) (node (node (lf 11208532105) (lf 855768595756695572) (lf 11208532105) (lf 11208532105)) (lf 16040714439) (lf 3277151) (lf 1103469878763061256))) (node (node (node (lf 1155085) (lf 138001058627616) (lf 1155085) (lf 1155085)) (node (lf 132503030833297) (lf 107763548586026) (lf 132503030833297) (lf 132503030833297)) (lf 15504007331) (lf 123156845821996)) (node (node (lf 2214764553) (lf 134704671424600) (lf 2214764553) (lf 2214764553)) (lf 106115691323553) (lf 132507192058031) (lf 109964048269376)) (node (node (lf 123705863938193) (lf 6272631650169745866760) (lf 123705863938193) (lf 123705863938193)) (lf 57729259986953) (lf 3195139) (lf 9150611997831264501844)) (node (node (lf 102816082665643) (lf 12348882964) (lf 102816082665643) (lf 102816082665643)) (lf 119311307530437) (lf 8855211860285916020764) (lf 1130494775330652172))) (node (node (node (lf 918828892453732493) (lf 1130507971080994852) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 837768498751226002) (lf 15973417070) (lf 837768498751226002) (lf 837768498751226002)) (lf 61029942616103) (lf 8412634130898297126964)) (node (node (lf 120409073868947) (lf 1130525565414785092) (lf 120409073868947) (lf 120409073868947)) (lf 15235342531) (lf 16175186096) (lf 116561655005256)) (node (node (lf 11476983971) (lf 6051207673089068548108) (lf 11476983971) (lf 11476983971)) (lf 113813212455107) (lf 3244303) (lf 131956697071716)) (node (node (lf 26391299260428) (lf 972878684648833046) (lf 26391299260428) (lf 26391299260428)) (lf 136904298930389) (lf 112160655638556) (lf 134701314785300)))) (node (node (node (node (lf 1204357) (lf 1130493676490096662) (lf 1204357) (lf 1204357)) (node (lf 4228243495) (lf 10738270240) (lf 4228243495) (lf 4228243495)) (lf 1826911) (lf 9150666010240467468316)) (node (node (lf 10805715081) (lf 1103478677137915946) (lf 10805715081) (lf 10805715081)) (node (lf 1531963) (lf 13556842570) (lf 1531963) (lf 1531963)) (lf 66528037642343) (lf 9150611980239078457396)) (node (node (lf 2214846487) (lf 16443621486) (lf 2214846487) (lf 2214846487)) (lf 125907571875973) (lf 1859763) (lf 8043735291414593568844)) (node (node (lf 15369412773) (lf 792710507210866700) (lf 15369412773) (lf 15369412773)) (lf 129756131000460) (lf 3211569) (lf 126459138850916))) (node (node (node (lf 4630814725) (lf 1130500273828397082) (lf 4630814725) (lf 4630814725)) (node (lf 11216124826914795126800) (lf 855775195645329446) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15101313240) (lf 112161729380396)) (node (node (lf 5704687637) (lf 16443113520) (lf 5704687637) (lf 5704687637)) (lf 105565935583390) (lf 16175177957) (lf 116560715481146)) (node (node (lf 14966579351) (lf 101164196724744) (lf 14966579351) (lf 14966579351)) (lf 127007083520195) (lf 136905775325369) (lf 9150666036628746534988)) (node (node (lf 12416589989) (lf 891800691847462932) (lf 12416589989) (lf 12416589989)) (lf 6107586627) (lf 3342697) (lf 134702523547656))) (node (node (node (lf 9887797112474236461060) (lf 16442982432) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 132504104607889) (lf 855780693203468336) (lf 132504104607889) (lf 132504104607889)) (lf 57181383442500) (lf 126455380754476)) (node (node (lf 1269787) (lf 1130512370872401982) (lf 1269787) (lf 1269787)) (lf 106115624206496) (lf 131957436039342) (lf 116561118134336)) (node (node (lf 1008894837821505680) (lf 12349145096) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 119310502125765) (lf 3318163) (lf 131955623329876)) (node (node (lf 95669055742114) (lf 13556596756) (lf 95669055742114) (lf 95669055742114)) (lf 134154915848388) (lf 98966515908636) (lf 1130500272888872972))) (node (node (node (lf 1302673) (lf 16845668388) (lf 1302673) (lf 1302673)) (node (lf 3557064724) (lf 108864402407486) (lf 3557064724) (lf 3557064724)) (lf 61029808136231) (lf 8265096207105371308084)) (node (node (lf 981886983952621714) (lf 16845946950) (lf 981886983952621714) (lf 981886983952621714)) (lf 55530505150531) (lf 811091) (lf 126457259802696)) (node (node (lf 15235113123) (lf 7010456379322219577356) (lf 15235113123) (lf 15235113123)) (lf 113263389532354) (lf 3277083) (lf 136354877866086)) (node (node (lf 130303739125901) (lf 7010483408616565243930) (lf 130303739125901) (lf 130303739125901)) (lf 136354476007636) (lf 116558702215196) (lf 16443179028)))) (node (node (node (node (lf 1597587) (lf 138001058545686) (lf 1597587) (lf 1597587)) (node (lf 11879702695) (lf 7305676355290286866468) (lf 11879702695) (lf 11879702695)) (lf 123710025195727) (lf 9150395803058917769260)) (node (node (lf 1812111379) (lf 1130511270018580522) (lf 1812111379) (lf 1812111379)) (lf 1126004372998078634) (lf 62129454227529) (lf 131953475846196)) (node (node (lf 6375596059) (lf 1130534363252768862) (lf 6375596059) (lf 6375596059)) (lf 125908377182341) (lf 2007269) (lf 136353133035596)) (node (node (lf 1368103) (lf 855760901994168332) (lf 1368103) (lf 1368103)) (lf 7449731147) (lf 3350935) (lf 131956831289446))) (node (node (node (lf 11074117765) (lf 1130514567479771162) (lf 11074117765) (lf 11074117765)) (node (lf 132503030849709) (lf 130853024677926) (lf 132503030849709) (lf 132503030849709)) (lf 827491) (lf 9150539918246993887276)) (node (node (lf 1237138) (lf 1130534360165761072) (lf 1237138) (lf 1237138)) (lf 1581121) (lf 15906676909) (lf 8412724206189379584058)) (node (node (lf 4362346525) (lf 828744803935240200) (lf 4362346525) (lf 4362346525)) (lf 126457260597442) (lf 136905573990584) (lf 123159530176596)) (node (node (lf 101166882275492) (lf 792723697592205332) (lf 101166882275492) (lf 101166882275492)) (lf 14295916691) (lf 3187075) (lf 16442785800))) (node (node (node (lf 112710479126669) (lf 137999447556128) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959857203) (lf 111062486171696) (lf 3959857203) (lf 3959857203)) (lf 130307497435301) (lf 8412553066105004310580)) (node (node (lf 10404369013426501156891) (lf 138001460822078) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 5033730115) (lf 62129856913457) (lf 8412724209487914467392)) (node (node (lf 1335331) (lf 108860778528776) (lf 1335331) (lf 1335331)) (lf 118760746303684) (lf 3326217) (lf 131956025983066)) (node (node (lf 1417261) (lf 15972810772) (lf 1417261) (lf 1417261)) (lf 6510288981) (lf 102265050841116) (lf 16442818572))) (node (node (node (lf 1695903) (lf 1130500274633703462) (lf 1695903) (lf 1695903)) (node (lf 134152768102564) (lf 108864805060676) (lf 134152768102564) (lf 134152768102564)) (lf 135805726941351) (lf 119858847760436)) (node (node (lf 15944730714125) (lf 138001997692998) (lf 15944730714125) (lf 15944730714125)) (lf 55531042086981) (lf 2023669) (lf 119860189937736)) (node (node (lf 29140078338053) (lf 7305631306099873546252) (lf 29140078338053) (lf 29140078338053)) (lf 1679437) (lf 3227941) (lf 2031736)) (node (node (lf 1062946280693907620) (lf 10335617050) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 52232909905947) (lf 136349911810076) (lf 134703462531092)))) (node (node (node (node (lf 872488965) (lf 1130514567211335702) (lf 872488965) (lf 872488965)) (node (lf 12819226795) (lf 792723701350400036) (lf 12819226795) (lf 12819226795)) (lf 1008928926708908190) (lf 8043645201829859950636)) (node (node (lf 14161207443) (lf 16845717546) (lf 14161207443) (lf 14161207443)) (lf 1564735) (lf 13282196226605860044872) (lf 8043645209526441345082)) (node (node (lf 10805829787) (lf 5903588682303826657288) (lf 10805829787) (lf 10805829787)) (lf 8412670170696942895236) (lf 991351) (lf 123158993305676)) (node (node (lf 15503581351) (lf 720658405899026452) (lf 15503581351) (lf 15503581351)) (lf 13893198023) (lf 3211591) (lf 134699301371912))) (node (node (node (lf 1122313) (lf 1130494776672829472) (lf 1122313) (lf 1122313)) (node (lf 12953460909) (lf 792726999885283370) (lf 12953460909) (lf 12953460909)) (lf 15504023779) (lf 1409068)) (node (node (lf 5972877333) (lf 138001998348358) (lf 5972877333) (lf 5972877333)) (lf 35738289045536) (lf 7584211047) (lf 8855473085556978401338)) (node (node (lf 6510092321) (lf 84671522357256) (lf 6510092321) (lf 6510092321)) (lf 57729259987013) (lf 2007277) (lf 136353669906516)) (node (node (lf 101166882259080) (lf 11408850964) (lf 101166882259080) (lf 101166882259080)) (lf 48933972254741) (lf 7527046286976412385308) (lf 1130488178260787212))) (node (node (node (lf 112711552966797) (lf 1130496975964553252) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170915) (lf 13289062470) (lf 12148170915) (lf 12148170915)) (lf 9003074083391570215076) (lf 7527172400960118521908)) (node (node (lf 102814874558611) (lf 16443277380) (lf 102814874558611) (lf 102814874558611)) (lf 14161584323) (lf 132507192107185) (lf 126456722931776)) (node (node (lf 11208532131) (lf 9127657480) (lf 11208532131) (lf 11208532131)) (lf 118760746287240) (lf 3260685) (lf 131956428636256)) (node (node (lf 26941055082509) (lf 6272631657866327261206) (lf 26941055082509) (lf 26941055082509)) (lf 66526963769417) (lf 9150449837458353291292) (lf 137998775795732))) (node (node (node (lf 1140957193) (lf 1130512369261789222) (lf 1140957193) (lf 1140957193)) (node (lf 7986470951) (lf 111063962566726) (lf 7986470951) (lf 7986470951)) (lf 1108016365720846502) (lf 131953475846196)) (node (node (lf 15944663597068) (lf 16845979722) (lf 15944663597068) (lf 15944663597068)) (lf 125907571876035) (lf 2007219) (lf 9150611991234194735176)) (node (node (lf 11611185315) (lf 7305649320498383061004) (lf 11611185315) (lf 11611185315)) (lf 42336164282380) (lf 3227943) (lf 8855473103149164445786)) (node (node (lf 1433647) (lf 91270202834976) (lf 1433647) (lf 1433647)) (lf 51683154083866) (lf 8855446047466539712540) (lf 134704670638100))))) (node (node (node (node (node (lf 286739) (lf 1130488178931875862) (lf 286739) (lf 286739)) (node (lf 3154468903) (lf 108862389141536) (lf 3154468903) (lf 3154468903)) (lf 1126021967331868826) (lf 125354795368476)) (node (node (lf 9731940489) (lf 137999850209318) (lf 9731940489) (lf 9731940489)) (node (lf 16711622837) (lf 130855172161606) (lf 16711622837) (lf 16711622837)) (lf 62129454243941) (lf 8412724202890844700724)) (node (node (lf 10738704524) (lf 16846143582) (lf 10738704524) (lf 10738704524)) (lf 125907840344261) (lf 2056419) (lf 131954818023496)) (node (node (lf 11611185285) (lf 765688909446594572) (lf 11611185285) (lf 11611185285)) (lf 129756131049668) (lf 3244331) (lf 136354475212896))) (node (node (node (lf 2483134469) (lf 1130491477735243802) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 107763145932836) (lf 1450033) (lf 1450033)) (lf 6510329888) (lf 9150485875051465343020)) (node (node (lf 46732801122323) (lf 1130507971886301232) (lf 46732801122323) (lf 46732801122323)) (lf 106115691405471) (lf 7382777898) (lf 112162668904506)) (node (node (lf 12819095707) (lf 675614712372822024) (lf 12819095707) (lf 12819095707)) (lf 12027736546106405347394) (lf 8121139304) (lf 8855473095452583051340)) (node (node (lf 12416589991) (lf 891797393312530452) (lf 12416589991) (lf 12416589991)) (lf 16040845519) (lf 3318163) (lf 1130491476527284232))) (node (node (node (lf 42333143932933) (lf 1130507970812559392) (lf 42333143932933) (lf 42333143932933)) (node (lf 12953460881) (lf 12349472816) (lf 12953460881) (lf 12953460881)) (lf 1035953273856082082) (lf 9150611975841031946284)) (node (node (lf 5972959253) (lf 16443179112) (lf 5972959253) (lf 5972959253)) (lf 106115288670369) (lf 131957436235982) (lf 9150503900445091135552)) (node (node (lf 123708011454621) (lf 6493992579054663139336) (lf 123708011454621) (lf 123708011454621)) (lf 57730333745221) (lf 3219847) (lf 125358553464916)) (node (node (lf 102815948431523) (lf 12751192084) (lf 102815948431523) (lf 102815948431523)) (lf 1098997070630109380) (lf 9150359765465805717532) (lf 1103475376589717516))) (node (node (node (lf 918828892453707908) (lf 1130512369127571492) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1482805) (lf 118759604682840) (lf 1482805) (lf 1482805)) (lf 57731273252903) (lf 9150503893848021368884)) (node (node (lf 837756402579759250) (lf 1130534361507938372) (lf 837756402579759250) (lf 837756402579759250)) (lf 14161633475) (lf 16175169712) (lf 8043735289215570313288)) (node (node (lf 12013854883) (lf 6272568601973985820684) (lf 12013854883) (lf 12013854883)) (lf 120410416455883) (lf 3260687) (lf 136354743648356)) (node (node (lf 97318390292645) (lf 107762206408726) (lf 97318390292645) (lf 97318390292645)) (lf 136903762026697) (lf 116558702215196) (lf 137999849668628)))) (node (node (node (node (lf 1335429) (lf 1130494776001740822) (lf 1335429) (lf 1335429)) (node (lf 7449468967) (lf 130852622024736) (lf 7449468967) (lf 7449468967)) (lf 53332690034719) (lf 131951865233436)) (node (node (lf 11879456905) (lf 1130500274902138922) (lf 11879456905) (lf 11879456905)) (node (lf 34638576050203) (lf 14496366680) (lf 34638576050203) (lf 34638576050203)) (lf 62129454243913) (lf 125356405981236)) (node (node (lf 4228128799) (lf 16846274670) (lf 4228128799) (lf 4228128799)) (lf 125908377247941) (lf 1728691) (lf 8265096220299510841420)) (node (node (lf 15369281669) (lf 12349177868) (lf 15369281669) (lf 15369281669)) (lf 1695823) (lf 3244337) (lf 9150666049822886068324))) (node (node (node (lf 9463472261) (lf 1130507970409906202) (lf 9463472261) (lf 9463472261)) (node (lf 91882494649641645491191824) (lf 107763280150566) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 15101313184) (lf 116559775957036)) (node (node (lf 46732801187861) (lf 16845766704) (lf 46732801187861) (lf 46732801187861)) (lf 864796144299262110) (lf 16175177933) (lf 119859250413626)) (node (node (lf 14966841503) (lf 9126969352) (lf 14966841503) (lf 14966841503)) (lf 127007486189767) (lf 136905708437720) (lf 131955086458956)) (node (node (lf 11879620745) (lf 10737680404) (lf 11879620745) (lf 11879620745)) (lf 6107586579) (lf 3285391) (lf 138001058430984))) (node (node (node (lf 9887797121270329483268) (lf 16845635616) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8855301943827497320592) (lf 107763951239216) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 57181383442468) (lf 9150666019036560490540)) (node (node (lf 50031738724379) (lf 1130514569895690302) (lf 50031738724379) (lf 50031738724379)) (lf 106115221553312) (lf 1080995317645164718) (lf 136352327729216)) (node (node (lf 1008911880453079196) (lf 972878683709308936) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 110514274869385) (lf 3178761) (lf 136353669906516)) (node (node (lf 102266259734699) (lf 14496235540) (lf 102266259734699) (lf 102266259734699)) (lf 1777753) (lf 8043618171436002656284) (lf 138001058463756))) (node (node (node (lf 1433745) (lf 1130525563267301412) (lf 1433745) (lf 1433745)) (node (lf 1098979476296319140) (lf 111063425695806) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 131407143526599) (lf 8412670159695316156468)) (node (node (lf 1286173) (lf 1103500669249847366) (lf 1286173) (lf 1286173)) (lf 46734412161093) (lf 811059) (lf 131954818023496)) (node (node (lf 8338730055520019054755) (lf 7305604284502109274124) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 119860593524939) (lf 3293467) (lf 1884262)) (node (node (lf 97318390243469) (lf 7305631313796454940698) (lf 97318390243469) (lf 97318390243469)) (lf 136354006204616) (lf 123155772080156) (lf 16845832212)))) (node (node (node (node (lf 1597603) (lf 1130507970141470742) (lf 1597603) (lf 1597603)) (node (lf 12819243183) (lf 765702103586127908) (lf 12819243183) (lf 12819243183)) (lf 123710025195679) (lf 7084387488397454164012)) (node (node (lf 1812127763) (lf 1130512369530224682) (lf 1812127763) (lf 1812127763)) (lf 1126004372998078618) (lf 66527500738633) (lf 136351522422836)) (node (node (lf 4228112407) (lf 134706147213416) (lf 4228112407) (lf 4228112407)) (lf 8412670172896167502018) (lf 2007253) (lf 1671244)) (node (node (lf 1324114368627269666) (lf 107761535320076) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 6375989319) (lf 3178821) (lf 136354877866086))) (node (node (node (lf 13221601413) (lf 16845586458) (lf 13221601413) (lf 13221601413)) (node (lf 12953460911) (lf 828759099868315690) (lf 12953460911) (lf 12953460911)) (lf 6778806339) (lf 116559775957036)) (node (node (lf 1294487) (lf 138001461477438) (lf 1294487) (lf 1294487)) (lf 35738356162593) (lf 15906480301) (lf 123157785346106)) (node (node (lf 6509830173) (lf 82472499068936) (lf 6509830173) (lf 6509830173)) (lf 126457663258823) (lf 2056411) (lf 125358553464916)) (node (node (lf 96768164659336) (lf 11006148628) (lf 96768164659336) (lf 96768164659336)) (lf 14698569923) (lf 3219847) (lf 16845438984))) (node (node (node (lf 112711552868493) (lf 1130534359092019232) (lf 112711552868493) (lf 112711552868493)) (node (lf 3557187603) (lf 11812012080) (lf 3557187603) (lf 3557187603)) (lf 1099008066820260036) (lf 102266661453876)) (node (node (lf 10404369013426501148690) (lf 1103512763341062206) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 5033746499) (lf 62129789796400) (lf 8855446067257749012544)) (node (node (lf 2617548835) (lf 111059801817096) (lf 2617548835) (lf 2617548835)) (lf 972888033719779464) (lf 3178765) (lf 136354072559706)) (node (node (lf 26941055131685) (lf 828750302432985110) (lf 26941055131685) (lf 26941055131685)) (lf 66526426865737) (lf 8043645193033766928412) (lf 16845471756))) (node (node (node (lf 1695919) (lf 138001058676774) (lf 1695919) (lf 1695919)) (node (lf 4228276263) (lf 111063828348996) (lf 4228276263) (lf 4228276263)) (lf 131407143297191) (lf 123157382692916)) (node (node (lf 18143888187405) (lf 1103512763877933126) (lf 18143888187405) (lf 18143888187405)) (lf 97926681079912863791333380) (lf 2056437) (lf 123158724870216)) (node (node (lf 55528894341157) (lf 87970325725196) (lf 55528894341157) (lf 55528894341157)) (lf 42336231399437) (lf 3326245) (lf 123159932829786)) (node (node (lf 1062946280693907596) (lf 90170691190816) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 52232909840411) (lf 9150566931048665137180) (lf 138001997414420)))) (node (node (node (node (lf 1409359877) (lf 16845553686) (lf 1409359877) (lf 1409359877)) (node (lf 16040452267) (lf 12349374500) (lf 16040452267) (lf 16040452267)) (lf 123160269275294) (lf 8265006130714777223212)) (node (node (lf 12013756563) (lf 1130525563669954602) (lf 12013756563) (lf 12013756563)) (lf 4362592315) (lf 13282196226605860028488) (lf 105565599039546)) (node (node (lf 10805829783) (lf 6051162634893771505672) (lf 10805829783) (lf 10805829783)) (lf 8412670172895966150788) (lf 974951) (lf 8486529206778466173004)) (node (node (lf 126455515504802) (lf 101165136265236) (lf 126455515504802) (lf 126455515504802)) (lf 14966972619) (lf 3227975) (lf 1103464381204840456))) (node (node (node (lf 1188989885118226436) (lf 1130496975696117792) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11879686289) (lf 12349423658) (lf 11879686289) (lf 11879686289)) (lf 15369789635) (lf 8265123224305089069100)) (node (node (lf 2214780937) (lf 138002266783818) (lf 2214780937) (lf 2214780937)) (lf 4362469408) (lf 7584211023) (lf 126456320278586)) (node (node (lf 106113677910173) (lf 828750301493461000) (lf 106113677910173) (lf 106113677910173)) (lf 40136939708425) (lf 16779215084) (lf 1736788)) (node (node (lf 1400875) (lf 11811553300) (lf 1400875) (lf 1400875)) (lf 48384216547396) (lf 94568469331996) (lf 1130491476795719692))) (node (node (node (lf 774704907479523460) (lf 1103478676735262756) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12148170899) (lf 14497022040) (lf 12148170899) (lf 12148170899)) (lf 1099008066820014244) (lf 109963242962996)) (node (node (lf 120407060603027) (lf 16845930564) (lf 120407060603027) (lf 120407060603027)) (lf 15235326147) (lf 16175186156) (lf 131954281152576)) (node (node (lf 11476967587) (lf 855760899175251980) (lf 11476967587) (lf 11476967587)) (lf 1663051) (lf 3293453) (lf 136354475212896)) (node (node (lf 26391299309604) (lf 6493992586751244533782) (lf 26391299309604) (lf 26391299309604)) (lf 8120967257) (lf 105563585773596) (lf 134700912082964))) (node (node (node (lf 3288473613) (lf 1130514568285077542) (lf 3288473613) (lf 3288473613)) (node (lf 7986470935) (lf 8191264204709729747014) (lf 7986470935) (lf 7986470935)) (lf 1071983720075411622) (lf 136351522422836)) (node (node (lf 88521223397517) (lf 1130525565817438282) (lf 88521223397517) (lf 88521223397517)) (lf 117111747289283) (lf 2056439) (lf 8855473093253559795784)) (node (node (lf 12148056227) (lf 738667311682322444) (lf 12148056227) (lf 12148056227)) (lf 130305886871749) (lf 3309863) (lf 126458467762266)) (node (node (lf 3288719403) (lf 96767761055776) (lf 3288719403) (lf 3288719403)) (lf 50033282596890) (lf 9150593952646429409308) (lf 138003608223764))))))
set_option maxRecDepth 524288 in
private def p18509 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x236e24084d091432c541674887844e14ec085822515e621c603a886989ce13322a1c3970726150a3f1c08716791f0e3f180b91019160e2da85828d231a443e187c890bb14dc44c8729112d1af62d9857c8d2307740ec885c8af314dc1ca83990a8721fc394887c8217042c2a388808217230c0858b2f121e22bc10285470a76141c27f85430362138423e8579103a1ecc48084d508ca02fc4258af9043a22645968b428af306c40b885390a6e1ca447a85790c9a06143cd86bd0d22194612a82688af314dc39488f50af2194426a8b3b03822282328cb2d0f52204405d87e88a87042c4578547121e14ec28384ff09c211f42a1886910e215e426a846503ea2174596864c8a87141c27b853b08b206dc46d85430af207d432884d5097a22840eb864c8ca319440eb81dd112e1f24450846d010e00bc3c4806308960e0444a45798a7214dc443454382ae081429d8b5112022c3c0cb864d09aa15e40fa8543043a162c5a9822d010a212a46dc5370e52240458784d508ca19443c48b050896021c01788db069e010a587c1d503ae2bac44c4887843a074c00b8373100f01d4159477d8a6e1ca44764727810a020c3d3410b921e128c0858aeb1139042e08588c3121e0e5459788af040a14ec0ea8b050e4e07d40d888a10f5213540418ae50212043458e8b0b107d1c9e58281d50216221c4878395115e151c29d85390a6e141c27f821d03a62d4c0098af7100e2c3c042882709c211f442a84d508ca1df459c836100ba1c9a403c10d0222209a085c887121e0e5459788af0a72128c408821d039e074c5a981d50026202c57b8085100e042c58747c383ae1f0a443c90f0a8e22bc5978887094621ca443c80f072a081429c821d039e074c0ea801315ee20a40888b53107a021457284d5110d2d4e29c8b1496a321fc23688e8969f16dc2ac4ae595ca08b247ac46d08ca23d25a6c537105220d4236872910652d2e4768b45120d2d2601a805e968f051c1674b4587462c6a596c53916592d0e43f87b31662020c55d404d80d601345a0c5610b6a155a59fc07f03ba08b259ec02f00bd2cee29c86be967314e429b877d0d7a033c3044b37805e0412590c395073223a22a6c5790afe150c2a6854f0b422c822a4c06b0ac215942a185490a9e167c590cb21007d2cd62d9859e966705540e94b3182b6065a597c12b016d2cb60e086bc96570b5c1954b2988ca22ca591c537072a0e64455872911512c6e29b84208a8f14e4110854702120aca3cdc4d51215151e4878b1b0a8e088429c879b162b0484159479b8a722c8c1108539034606ac15582b3056a04bc0958b1516522c7c3df87bb017e1e6a594c8410f562c9e05f8812963f076403f8b1e962b14dc1ca839b07322c54592c72911e12c6e2a38b0515d60884487853916360aca117c22f00d516462ac85b70b19151e2a381a30a7216440908b23859e0aaa2c8c22115e508be2b4822f0a9a1642590c005064d2c7e1028ae68a8f088429c854705652c76415811110212c5e43181d711212c4e07887e28a8f243c1108b130a8e2c6c090812f021214e429b850709fe0aac0cf82b508f61ca458b4b1b824204bc084888f113e20fc102839b010a01ac2b085430b16081429c82ab056a08c456fc4d5114115b62d7856c8a8f004c57b8017001e14ec1108b1303ea243c29c853705562b7c15982b500be01d4084812f025604840778373162e151a58cc4a310392c5e2518b148a8f151c4084b15841622ac434884b11fe075c042839b15cd151e41f888f1056227c44c8085040a025c1cd83f70a8d2c4e29c816503a52c46230832a95f714e457d4b0f840214e457382b505552c3611082b2961703fc57e4b098b6a15e2583c5b70ad52c1629d853903ee07ec10e8b0382be074a580c39f0841166e2da859a8a8f034c2b585470ac601aa57fc1210a72085c16282ae95fb14e429b80ea95f70b041554af98a72048416182ae95ef049c56d4aeb8a722baa57ac07708412bce29c82b295e310d42524aef8afe01ac2a6856895db14e41554ae98a7214dc5744aeb843a073a574c09901d92b9e1158ae580d6162c2da8560900b03c44024ae38a6e0e5c1c98ae191f21ca44814adf8a722b76036806f05651c8e0c6872295b714e429b80ec855b0e8c21042ab855a01cc1554ad98a2e0c141e34ad782ce05a428845318a260a242984ad58a260f9c2974ad380ee107a568c5130a612b3e09e82ba959b0b042724acb8a2614ba564c14708612b1e29c8297053209840e6423b849a08ec03c4ac580aa05140814ac382da2b0610f81cc957f086c0e6416182c2057c14d4abd852e0a6c0af872d843a0732394c39d05c20dca391c519050609ba390c7210e46121c24987288e471cb424487268e431c8c390848d0e3d25664ac895d0682255255dc22d157315e42da858a853714e414d4ab7811a010a0b1c16102c6144255ac39d06612ace1cf8372956314bc2908338955f137c2738219155b0e9c03c45338a4214ca0a9c08d06a6010a0a7c15300da053a29ac3e90a692aae28985348f730864267441b8f660fdc3dc4419883601d420c4aa983222a9e0c18018954b14741ef852895470d841fd41cb82ca072a550c4b70a7d2a7e1b083fe953b02840744a9b8a3a14a254cc3b3076a006254bc52909d609a226dc22909b52a560b2821b033d) (ReplayFast.packedGroup 6 0x5c0aa815f06e621bc47f8021072a0cac035846108da158447885b5066509f62d080b1023e04ac0848537073617e4166827d0f7a01ac2b285b30b3e1a6c3e9883d10f221fc41488748fa71f4c095811f059a01cc29b853902aa055c5ac81d310c220fc44c8829856e0fdc36947d387360424095811f059a0cac236882d0fa620a442583f70a8520b6230807500e614e4466889303a6005c19c47d390520adc3e9854290530e6c29b86d310ca1f4e1fb88aa8f7b02c4095811f07362dfc08480730a7220a44178827105a20ac15b81d302aa219213ec0b10256047c2fc839b16fe042413e8829105e209c416815b056e21922fcc39b0b422dfc08480750a6e17e441487bd10562be403584a30e520dcc2b28b4d10660b4416d85b31062167c5c447bd96fe042403a80730a72074c5b9801702aa1ef400e806b06561584230846d0b6a20cc199c54f066517e6058811f00e614e413e85f9107e074c00980b48bf30e6c2d0810900d615942d9859f04fa1a6c2b385af0b4a15842da855700e614e42fc83f71132073c5b981d5173a1f4a2fcc0b1023e0424208889d16fe01cc29b8b73020604dc2fc48d587ee104a34dc07500e614dc29c835f06e6005c16882db03a6225443987d110b909f6058812b0a6e141c27f827d0e52121434d47d188da2e2234dc0b1025609f429c88d1051e1afc3be846d110109f613e861d8946233a13ec5370a720a3c35983f707ea128443f827d04ef09dc27945a18162047c5c1457f8946212a195caef032d08be09680b18162207a09fc537072a0e645c240b1845e09ec5bf8aeb105e02fc423822f16b202c40398ba5173e1a6c45b813f065623642bf8b0301062ae22bfc07500e6133426885370a0e13fc29c84810e52233c1fb869d0482073c30e81c111250cae5ac80b1021201cc107839b10ca2c0c46a81970afe169c2b485a100d60cac03e88cf0fa22dcc251889290cb083c041806b0ac215942da85b30b1615f411884bd032d04fe5ac810900da01cc29c813f058e2c0c0418201157223641cd8ae703aa073c4498b1f03ae1f445a488649573080403a807309a2133423084d3032e2ae41184aeb80e602fc34d822f00ea2d4c5768b330402081c1078841107e215c575824309992cce03a80730a722114160884101062e9c42b84d1099a118426982310b1e16cc2be819716622cca5d3c4bb02152e96091812f108d1a6e34d82b515da2342199c33317470cec01f432b80ea14dc3948373119a0b441cb832a91ab119446a4b9f91a62d4c428469b84f608be05f8b7f00ea01cc29b8539105220f45a9812310f2220c117854307ee21fc1b9801703a62e8a2a1c5370a720a7c359422f817e20f409188830a8601cc5a9887916fe20a408480750a6e14e45cf888b099a134c34d887303a6073c00b81d506e621fc1fb87c5048621d40418203045d1f1629b86d28d3702fc41e807316a621e45bf88290a720a3c34d8073017e20f45a98879041201d45cf888b099a134c09188830a8604fc3e28875058e21da3e2c10900da020c11781d503b2075c3e28b4910b12e7e05f883d00e62d4c43c8b7f105214e45cf8ba390e62e8614786b0973f02fc41e8123110601cc5a988790422150c5bf8829021201d429b853903a6073c00b81d506e621fc1fb86d310ee0b1c43a808315cd2d66039853902aa056c5ac4b9d803a03cc0254b9b89a222d25cccb6911392e5e10481ff114d2e0e040884e96ff2e0c08e812916fe2e5605f8850972701d40398391072a23c448a8b8d88ee13425c0c4a311fd2dfe5c18b81023a2dfc05f883c8a8714dc2a14b7f80ea01cc5bf839b072e2b8c5c5c4d108ee23b25bfcb83023a049c5bf8b69170604745c58b8c914708444514b8b9716167c2d98565023a042401e8209172601ac0408727034e21025c9c209108a02040354b91856e08c25c7c53b09cd2c4603a80730a6e233c3948373119a005c1688b11033d2e2e5c58b83023a01d429b80bf10961ca41b9885510920b441a2832497172da45c1811d1716128c5c6c0bf107d2e2e5c1811d00ea01cc5c584d108c22cac23b80bf10912e2e05f885697130cfc1934b33966620fa5c3c39b15c52e16425872910912e065c08b8395d2047440580c50fb92e0608e812704f62dfe05f884696fb0e4c0354b03914e09ec40945898b4e1622430c53910c22c0c4474b7b843213425bbcb771071079e0af81e696f304b40594b77851e228a5bac3731155168e2ca85a296e714e40f481ce96832d040354b718432137a554c2fd1551079e29c81e703a12dbe14780d096db0a3c0e1471f8ef20d8438f4b6b8426074a5b4c53916cd157e2c485a70abd07be04581ef16912d9e0b2821b03a52d9619f883096c716bc2b34b6187560f6c1e04b5f8ad201aa5aec25504d52d6e29d886881d7229c29b8539056a0b3408e80ed01d62c2c00980ef0fa21fc403f8025009615642db858d045607f40ff8b5983a6224a5abc14705992d5645b81a3034e21940eb88a696a30e4c1cb8b438efa233a59dc8cf072a2362596c53916592ce609382b2965b07440e7801300e62b6a574c12515d12c3e1cb83930efa20d2582cb1d0a72049c5828b0f055d2c761128b15842e042a587c1270a7222bc11b82b2960b049c29c8227021608941594af99056128c41a47a3875613ca20dc41b0f45)) (q (ReplayFast.packedGroup 6 0x6862b385af0b4a158c2db856b021214dc0d080d5113a0a3c46688d90e5218720d0c109034212841fac5370a720a8e14786b284f3201442b41a1907e1f4c44f413f826212fc0588b690a6e04fc08f8121024617e413f869f03421ca41518617094623fc1fa82788c2f20841fb881c854724541fb882a8343069c45e413f826202c403a80730a6e0684097812d0afe0a8c2b48729171a185c05f813e8c2f20941ca881c8ad304b42b4457f8afe082410588cd171a23622bfcb691126225c5c6883485470a8c0d0812d025e04c40588b69021201d4039853700d6158c2db856b0afe1ca45c685930c2e034404b8b191049185e0d08593025e10341478617108d164e0588b6910ca20fa2bfc81b112e233404b8b6e827f04fc42b42a3834204b415181310a6e164c3fb87290ffe15fc42b47ff825a228a3fbc84901e21fda2c9c0b116d22062151c131016201d40398b8d054506860d08593172a20822c9c1a10a6e0fdc2b48729109602fc40e456982620a8e42480bf10350686058813110622da413f81090a6e04ac2fc828f041201ac3ff85630b6e15ac2c2869f01a2000400381c303aa068447889150e522e020d0c0b1021201ac2b485a70b62159c2d785930ac216d42a78131097e01b403984f70a0e14ec29c83f710560a8c15a824f03422264269803f08b2130424586ba906301d4039853717162e1c4788b930dbd1ffe0588b69026209fc09585f90412042403585670b5e164c34f883110a203c43ff48318bf20824147853707ee20ac151813510921ca42bf482b8a6e2b8234fc131016201d40398b8a8bf314dc46688d30e520fdc467427f90ba0fdc44f413196fe02c45b481090bf21a7c0988839105620c4105806a826304c413f85f901622da409088a8826304c4414c5370eb104c6459869f0bf20424098806b01622da4487820b1033218441f413184fe04c4206812f174a185e05f8616826322cc25f8b7f02622bec42280bf116601d429b882107ee20741b9882905b62062459c27f0bf202c45b4812b1153224c46c861d01622da434f810904fe17e446c8893041601ac03a853706e620a416d88ca8fe3211405f88148943211c07887f084ff1a7c2fc80b116d2042441a806b0ac6159c2db85af0ad6169441884a1023e048c454827f1166034404a80970fb922ce0588b69051e2272454c5370a721acc1478413113d09fe0588b690d3e04242fc883500d620c4067827e907701ac2b085b50a9e00fa418c5f916fe01d429b886f06e620a416d8830894302c45b4889d016212fc147883a84f3128413c48a381e202fc3ee483b90760d1444cc1a7119120ee0588b690d3e04242fc883500d6158c2db856b0ac216d42a784bf034200fc000802101a22c4c41d486f81622da45bf8af9107121960588b69025a218605f8810906b0824451482f80d620a62b085b50a9e209e011833f007d1a7e2fc8399121d17e62fc8397120e048c096884f017e207a2fcc90b00ea04240588b6900e6134423085f9068a227410485488bf317e446884bf15f6048442245f98bf204bc46845f991a204ac05f8133097e2dfc0988afb102912fe25f85f9114e04840958b27108117e625f807500e614ec2fc8b2310d222d22fcc0b116d212fc447807500e614dc2fc88a90e5222ac5c684a3116917e60588b69097e223c104810900d615942d9859f00ea14dc45983450bf20c9c16882d716e917e603a807308c2118c5cd44bf80ea01cc29d8869097d04fe1ca813e897f02c45b48547045e12fc5bf810900ea14dc34f85f91072215c5bb811f0246209448a809715c601ac2b185650b6e16cc2b5859f01ae0fdc481872906e623e416882db064a0cfc47345f996fe02c425f854716d208bc34f810900ea14dc44e84a3027e01ac2b285b30b3e209c41a872906e620cc16882db16ca0c9209fc537027e0e6c2fc4827851e09fe29c86b084f309fc13c84f28bf30e6409185f88dbf1ca447f469f96d22e9446c889311a6128c0848b5100d615942d9859f162112fe058807500e62e3c2668547097e0adc46844bf971e02c403a8073099a151c09982cd0dbe1a7c5b4822f121e042425f8ae68d3f234411485390d3e01d403984cd16fe02c45b48b7703822b7a36fc133016201d40398b8f099a151c16688270dbe2da415b8b551125209e0588b6900ea01cc5c784cd0a8e08bc09982cd0dbe0adc46c8827072a0e645a1482782122b923decb2111f20e44481461791a604b440b45a18ac201aa13ec2b7051e185a117cb970406224a058c881045e241c2d0807500e609f426884610162047c5bf81090a721ef44138081161e20a4416c1d302aa0caa414c82b02b60caa3dec0b1023e213c2d0807500e609f42688461021214dc28384ff0a72020424083230e521ef40aa800702b6074c42e839307ee01ac2b185670b6e16bc2b585a501a61f4e09b84108f7b0cac34dc39311f9168603a807304fa1334058812b0a721a6c1068201040e224c2d088a68d3701d4039827d099a02c4095853910f20824101887310ea168612081ce84fb02c4095827d06670ccc107821110f10cce445820d11b109f648785a1045e14dc13e888306660e541cc85f9964a23fa199c333113e042403a853700d615942d9859f094623fc394837311e20b4416d846d17122392199c10900ea01cc29b853903a6) (ReplayFast.packedGroup 6 0x745b4803d0a6e14e446882a31139079e29b85390d5d035605882170a720abc1608aff1089007600e80b1042e2bca00ec8d1007a02c429b801d071e10841c7853701aa2e1c48a8399072a1b7c2a340d5871e14dc25f87290d36241a00ec01d094200f429b850709fe0e8c1d382d103fa2204242846d0efd0076089801d01aa0ccc03585670b5e16944838113007a104a06ac0b10432133413e8881113a08340ad80d4803b044c01e85370a7201dc2a4833300d615842da85570ae21acc147889d027e079c0e981cf003a21b40aa81d502f2012c05487fa8a93044c1d083a511fa220447682d7041a01ac2b285b30b3e164c2a483268b27119c4854569842601e22a3c5370a0e13fc29c88f9090a1dfc35984bd051e1e0444b821304fb14e40e78245848a01e2028c22504f900f60288537016200f421043578a6e0dca01ec03d00a20e9c468810b016201dc29c803d11a20abc16088c2807b0144058803d081a2d2a0fec3a311d900f602881fd010201f43eb8083115e04fc147807b016200f429b850709fe14e41918569083a17e425f8593121e12141b7884f11020e04215846d0a8e0d5c35145f9842a01e22b4c051073e15a22c9c323097e15fe47e84a3121d04fe3eb813f113912fe28384ff097d15a60fe807d0106014416888fd115e1f5c09f84a3113915261a2890a8a8f0d0c19f88e283fb14dc02880b1160207f2234c223171907f60fe8469094623f225fc21911b511ae29b842105a30e9c48741fd80a207f429b80b1160107f602880b103fa0b445cc846a894302c458d446b88d201440588537113a11ac25082ad11d112860288113097e0fe425044bf816214dc156887c8943084403580b10a6e2bd405885370a72073c0e981d502aa057c15685650b6615f42b085b50ae20844433802102f2065c12984a088d7084408980b108d621fc13d80b7103911ae03580b10a6e0b5c2358af50ac616dc2a2853903a605540af88590042002c04a87e688d702c429b853908da108403b882c88d301440fe890e85a32d143de427f8406083443a42798a76087c43441fd8a6e02c40fe42778a6e07f61d3842080a30144483413f84262dca098c13109aa244a098c2110a722b940ea81d102aa0cac235846904ed01460288131027e07f413c827f0a8e234213fc13100a204fc13c88d115f6230a13cc28f0a6e1ca448782790a6e1ca44768463121509e628384ff0a7212fa0fec051027e04c413f827903fa020c4688217115d07f6098813f00a209fc13c853700ee0dcc16d82d103fa2e1c08a806b0aca16cc2cf8b150262243c2fc88790fa2232a13fc27f016214e415988d084ff04c409f805104f30a3c487853909fe14dc3948507090a1afc25e86c10a76137a028c0b10a72014413c8b69161a224a13cc13100a2243c09f8b87022a14dc44e827f00ee07f410e821306e617e443c88a705b611b40418279119509fe44e8131121e04fc05885390afe09fc1998205041e0abc43a82c110ed09fe29b853903a6005c1b88375039e075427f87290a0e12145c3811500d615842da85570ad21f5c1c08b730a91014609f8131170e045429b805100ee07f41b982db0b262da410a827f112a223c011833f010620ea2c9c13f0a6e014403b8373002e07f429c889d042607442c98083115d164e09884ff0a6e04fc3948507090a0dcc16d836f170e045403585610b6a153c2c985498a7614e41c684e300ba152406786bf097a1b022c9c8f9104e239a028c57f173201422bfc08300fa22744578b730fad0146098829d066613fc29b813f0e52141c2428b87022a14ec29c806b0ac216d42ab890f113a073c0e981d5002e0dc41ba8051019e1afc25e86c109c62dcc3eb8569803a013a028c37503aa01ac2b085b50aae13fc28384850a7601443eb8b7300ba138c2a4c60f097a182a25fc47b0d7d1286235846909e504c6098890684fb02c45794131826208640fe807707ee045429b88fd0e520dcc16d88af11da237c0418397105d09e619f8548826302c429b853b027e0e841b7813106e506860ec827c826301e416d8131071904fe1fb88fc8263022c5ad412b8116139a06ac4d101a7118419540b196fe20dc41480d301aa048c09080b116d214e42fc8ba104fd034e06a812101622da444e80d30a6e14e415188d081a702c45b4889d01aa0484468828f01aa034c03a8123064601f401e85370a72241c3eb890b07ee0d1447e86a106de0e041ac40d59706034e0588b7f00ea01cc29b813101a620cc3948b8d10dd034e09880b116d2042403a8073027e034c08f8121024615fc418806b0ac6159c2db85af0ad616940958b8d0a6e04ac39481a1097e209406a88d88343217446a889e8257206c44b88cd01ab025c14780d681a704fc09880b1021201d403985370a7204ac097812d0afe068413c85690e52164c069856b0b6e158c30e806a81a7034c06a8097051e205a13cc1a1025604bc09f81310a6e14e425082790c2e1ca430ec2a31675185e3be87bc84f312840d0807300ea02c4098812b025e15fc096813f021214dc03585630b6e15ac13c87f70e5212fe58c809701ae0a3c46844a18b2604aa0d0c07300ea02c40958b8d0ad104ae0588b6902561a7c0398075026215fc487820b097e2bec448412b8d3e02c425f8131106204fc5b4810900d6068457d812b0fe1))) (q (q (ReplayFast.packedGroup 6 0x15ca005c54b00150f1e2a2800a8667150400542d1963a2bca15bc52115a90abe28985328547145422c42738a3209ca14bc539052d0a6628b83c8852b14dc203427f8a6e102213ec537081509e629b840484ef145422b42758a2a117a138c51508b509be28a845c8463145c1e642158a2e0f1a104c517079507f628c827083cf146413a41a18a3209ba0adc5390531054e29c8294827f1484565410b85c22ad2075c03302a5007600e87b281af00743d540d5803a1ea2069c4b30a7d01ae25b83868057048c2104025804a22fc0158025116d00ae06b806b023a2c2c574802502160b2409f833306c60d840698b6901aa205408b80eb034a1a4443187ef0f9e00ac03f84a081d7042c01288a481af009445b806b0216009409882c906660d8c0698b69034a03540ad80d5114a211408b8085056e2c5c57340d380d62ba406b8025821601ac574801d004a1ecc467881d03560a8a028c07f03ba009c025402595d213dc29b85090a7614e409f81ab0362068408e8b0b011a2bf407681fb01de003459682730086014401280d30d22079c15a814701d614dc08b81fd15ce0e3c1c9841d04f107f603f87d683cf13dc27f815105160fa42974025901e204c411880d0f761f74348815700fe0094025855b0ab216cc2db85750afa16340bd8197090e08b20d0c8d1059a0ccc1b1827f02b6068413d883c8343045c13f8ae901a6021415b8ae703aa2cb405c87c303ae1fa20adcae91016204c406810f010a0adc57381d503ae2cb4408413b8a722daa06bc0d7102904c600e87ae821704fc0d988c281af09ec43b406b80d604fc0d588c280fb0e94234406b906e234408581e700d601f429d84e30a0e13fc48788af08fa1e6c44081230f2a2d1447a407d83ce042c28384ff0a7601f443f88ab1206138423e813b120101f6085806b03ce141c27f853b01ae01f444184e108fa04c203ec0d700fa141c27f853b09c211f40988913027713542328794826314dc1fb827d097a1dfa06bc88b04f62094058c11f016d01f645883f7116a21d429b850709fe2ca4168406b91fa04c4039810b059a079c29c806b025a01f40e780b103aa0ccc13f811301a60adc042836315cd034e5818874816320f413d880a80fb01f405884a304f621ca035c10b059a079c06980d710820abc03588b0826323f4085815b115e035c427827f010a0adc089853708d60e54210853900ee073c0ea8ae681af042c16681e701ae04c4445857900d6220a06bc5370a76215c42883f709c2035c42a4131859a14dc15b813b0da602141ca82cd00d60fe41ca8113026104ee48a83f7082501ae13f81130a6e0fdc369813d027610440358b630b49056e0f3857f1139034e08582cd113a0684069827f02b6082444141e7821614ec29c81e7043e073c0e9815f03f6085404481fd0a76042c0f3821f10e107f603c83a50a0e13fc29d84e703f908560f38539043e073c0ea810b04fe044c10a88ab10960adc042823115cd085608581e7043e085403a8b5a842b14ec10f8539039e074c0af81fb02aa075413f8113003a08c410a83a700f2021c13b87aa842b2204089827f090a15942d9857d0a7608540cb4277803a1e9c39382b715cd079e0f3807500e613340858b8e83cf079c47e41a18a7614e40fb810304ee0a3c1fa841b07ee21440d087d8883714dc29c869d0c320adc0ec87be87eb14dc29c88410f9a22c407983f70b9d09de29b888f0f9220fc44f80f3056e0fdc2eb40d3803a14dc29c87a90f561e9c20d828f01a5079e13b889d051e241c1fb81e682b7044c44e828f02b612142b185b70b0a070c0ea83f4890b22bc4278907010a2df21fac08702022cf2085c83707ea23f40858881003a09ec24287a08217042c09f84bf023e0fdc19981b3059512fe096890687eb00741fa44a19682013a242c1b31029042e00e810b07eb0fd43d8410b816e042a1fac1b3116d0a8e13d887e84f309ec4414237846e01e2117c23900f108261fb83f483fb1204264413f803a1eda028c0510412081c43c405180a2224a085c81f04f6220203ec07d104903565cb822f111d02c613d888a80fb128c4084051841a21ca00ec01d106e2ba440f80bb0ff500f62cd854e803b007404188af007a007404080d4807b00f400e808300fa14dc29c88af11a20a8c09f401d803a02c408580510161034e15b869c8163034c1c780b10a6e07f45a8842111a507f60fe82788667150c3e2427984f20cca209c2b70f890cce0698537121e0e641ca88ed0e5223f2157cb23116909e6069801d113a08c61c7827881a70074069810b00a2034a06bc4d50f01034e25f8485003a034c5b4822f00d6158c2db856b1732234401e828f01ae02543fd40d381a623440fec03d07e9034e46880d3003a00f429d81fd0826222a0fec4bf01a60ccc242801d007a14ec44e84e3121e07f425e827c83fb01ac2b085b50b1614e419581550a8607440ea822a81a712fc00e82af172e01ac2b085b50b1612840fe8485007a2204468815b01a608c426344bf82262342250c2af003a2e5c44088d102b6044c2c9832a855f121429c8881113a2344106821f039e044c1574485803a22ba209c4e10a6e141c27f8781097a0b4623e877e855f075401e854315cd08c62698543046109f629b8780842b118427384c883fb0e94476401d803a085405885390566) (ReplayFast.packedGroup 6 0x14dc17580cd037e14fc07b85d50d311a1e12084e68bab02b43fc40f78a7e03dc10981fb10b205c430c866e81ef01e408e87f90faa213407b85cc8ba307a41b3836901ca071c4308019071a00e411f81fa83d30d9c1b4838100b6015c0f480cd0a6e06fc1af853f0a2a21842e985d104aa1aa22e8c0cd037e1fe405782550ba1174e2b5868683d307a40f580450ba6215c13a81bf06be1754432469984aa1ab22eac869019a06fc43385d504aa15c434c4869843a049c03c4867819a06fc166813301f61752432c56b0cdd215e07281c70031174e0f58275008a174c42b4863878213c413545d584aa17522e9c0cd037e0d7c43080fd04aa15ac2e94861838a038c03c485d843e133242bc53710b1195642b8a790846280a148c4ab09de10d4148865490b314fc289885915361a5a42cc3d30d2d215e1de89d1084626ba411c1390851000610180008e4f122441146ff8e4e1bfa424c2f10865013e013804e901f0d14407469b89121a6a2d5c4af09cd104e0428412883b04bc20e421b850616aa0e5c25b02a5001e094800680cf086c0e54065896212bc41e806700e20194031884100220dc2033c4b1095e20f41b7836d10820044033483d907a21240314855839a087c10984e490a30dbc1b683b1109f0b6c104484b83661392424c00f0022073403b836c908f13b41ff484581c209fa420c0e1107f0a54287829a907b01bc03881cd002e0db241dc3a7043e01e241cc3a30ac520de1f1842c906b051c217483381c220b2418c5210a6120be10a85031595205628684808a9b096c14b403d807a1532408c2f50c311e2e24a848f09321e2a380c4bd0e051bf64ac881510211be6243849509261c02348c6fd0d221be2003c0a1000d20b61d882949057144416f8829888a0062413c165157d13260ae819e898f131c03b84c8904b00dc02f48238a36149a351c25309e516261d583be8387070c2c486a2904308a415f481f94ea0d24542481d9596206e28182989033142c104404f83ba013a40bc4b7049d20561a18345151d083e232820e840f081c598481392ae0ddc492481195060d2c542480f867a254a241c43d05450cfe19f8a7a88ff120c280847e81e303c44f780f512e903c607b80f112dd203625b805d07190cae0ab832a9017202c495891901e624a2405c80b123a03d449d480b81ee03c448d403d8012000c01e47c584a61f12402c4ad04ed1ffe25a853e8fef02e449a47f18fe202fc062899e8fe326a405d89d68fd324dc05c892e8fcf02fc06289a08fbb10f4240432b84020caa2a6c54d032d157604f8100841f055c1078196880300bc0438042851f01d40388150822301c403784d0800f10040764001851e07642ae80d10002001c088455d8ade15b42c4855d16da000c025411183fe04422f4c08901fe017a2e4c5c9015202b42f445c98b9202ac33747d98a7214fa3ebc2f3086a11323e9c1210c1d1f4621e82768867122c219844c887312f421c84a48f9f12dc02e81f685fb0bf418680188f9b00dc0334185830a079a3e4ca411322076452447c58a3e10e427947c3895e0e2a3dfc1dd13011ef64b5837713cd1eee2908ad08f6f12b429f47b38492139a3d8c0ad04d51ebe1f182148f57124c3d4c51d0a4d1e9e12980a904d51e86129826a8f3713041fa8b5e8efb26540ed8a248e4f076c0eb89888dff25ec0ec8a18889f10d422746c187560f5405683c0807f0e4401f46bf8d821afc4d580f512e51b0636089ec8df7146429f46df87a62a6a360c9a501ee25b235fc0f101e6257a359c03700c51abe0b5816d0a211a8e0ff8b5e8d430e4c202469f824201e21bfc37f0a7d1a761d28336806300c4021469b892e124c37f4691891a124424486fa8c3b0eac1fe4619886a114230bc2290571157e0eb81c282230764025855f0385025e088809701a1183e10e80788c170b6401b838500c612d418f45f982b2076c0e1422d80ae07da092c5910459026609280990165175e14381fc8b9f0a2455545b78a1609da2dac3b115b116ce10e82b0864312b42734317862e004419045078a0e14fa2d8c25304d116be1d882988b5b038408245ab831a079a2d3c091085a048c55745a5830200622d0c3cf0859167e0a382ca8b37038414a4599888200622cac249059d164e09e8428848b110421f8018846b08d41224585885e15fe0a2814100f115f611481e081fb02bc07e4579831a068212ac255052115d60af81cc8ae70a0c0f34571827203ea2b5c4350955159e1d583fe8acb08741498b388ac70b641a68330864f00dc03042d786de0dcc16d838c807f0b5c1a2803d864e00f401f45618046020c2acc349007d152e03f83770052013a2a4c12102a1151e010803e8a8b2a2c1cb8a7c8a87145c29f42e585ca0b8c288454180e6052a29ac4af0a7d14ce15380788a5f04bc1128aac89ff0b6427bc3a3066112fe16c833089430b6418c4485802e0c6a235c5130a7d11a6100846509aa2aec0cb445f844a133a22ec2d90671116e2158aca82c7058c0c944598a32144c1454457860a0e1a20ec2250561106e16c831c85bf0b7c16e851083e307c429f440782f2101c2c3441384062e42208c5131561102e29c8abc8813144c29a44078b6615d2202c5b50b410cce2da833287f316542d643f58b4e16c21e6c5a70b550f1e2db83c6879716dc2cc43c98b6e)) (q (ReplayFast.packedGroup 6 0x1d1c277863686d312b426f41e98562054a023c0470e7d03f6272847f03520d6a06fc1770c6d019625784de80bf12bc2354047808e017c07e83f5095e0dc400884b1002e12b40c9806506be10b41e784a503d20eac1b480de87eb12bc256842d079e0fd21b4c0ad06d1037e06f862c894b1dec1d583c10ace02bc06681050c0d0fd6334868f0d0a0dbe17a858881fb011c02f84af06e20dbc1d084b100ee005c0e6801500ea01c403285a501fa054408343d18f8a1caa1e1c4350d4507a632084a90e31037e17a83be819f18a432688490c59017e434805e814f1a3c33486931092198202fc0cf014e011c21785ef06e60b5c00880890fb217a402f84fd0536037c14b40a7808e07a4053429185de08b61e88588814f033c148804706be08b425280a70f22082e3328652814f0eac269828d0ed22bc42b583c30416029c1fd856707360454068856f07ea1c9c26044a58eee1e0c3bd864107a605dc54b422d89e21a5a073c2b1158d033e02380cf01ce0dba067c22d019e09043e7436982ee26da07ac0f506f90a461b480af06be137c25d8291094913be0bb844e888f13d427c847a847f17b411f436986be111c1b440fd81d203f21b4c0470cf207a642c85ef06e503f6158815a808f0da407e84b1095e07a402384ad0b721994258863686d319cc023c35f06d213bc25480fd095a12c425781e9008e16e612985c904d513be1b4804701fa12c425781e909de12b425785e302ee02b413644ef808e0da407e84af095a02bc32a436986d213bc1af85b88b7b12ec2d245b985ea0de2277c0fd096212bc0f4804709de16f21b4c0fd095a12c4324404781fa0d7c1b480468b4b092427243698b4a12a41b445a5895e19a21b4c4ad0d1d011e07e84b1095e07a407e84b106be0a3425684af0b72184c023861083d316b442040fd81fa07a444185e683df069c56840fd8bf203f41dc83690b3203bc27381ef0b4a0e322ccc27505460c4c2cc45f986be07a42fc466f84920b222fcc4470e8d17b65b884e684df137c5bd84e680ab0d9c0708841052a142c287840b052e09bc1c0810300aa1f4a2e1c50d081513ae04884e683d307a427545a586261692293c04503c913ae275835f1106111c30344f18dbe1a2a125c24b09c9015602a810489d713bc2e143c384da09ac27884eb0786112c29345e582660afa2e1c6990d1d08be125822e880f0fa456540fd9102210407e85ed080e03f4343835f0b86111c33745c38e2218dc3a3804902ee2bc40f284bb044e139207ec4070d0e220442080fd0b860d7c2fc85e48b870d7c2e1466582ee16c22fcc4a90be1170e22385c289530bd42b5837d03b6204207ec40701f907860b8848281fb078434385f9015e195402484a901f917e61af85f88cab1c940bb826c8b43168429445f9888e19220f0c1e1080f216432a4047808e15aa0f0c687051a0d7c0f08407008e19a2203c6650c2601241bd404785ea2bc4105837d102201240238159080e17e234cc35f088f111c57844a9819a1d4a0f0c56b0952199430984bb00921a640f045ad907a16b2441c0e10fb213ec14a48818d0e17bc1b680170bab17540e64753852a0b9c32a4699844e1382223c4bb09bd0ba617484468cab0db42f7c3a109bd0ae614e82b887730ee4072829484ab0b841ce836c847f0e84268422d845a2204441807506e60ba416d8698845b033c12a842f0fb217bc27e8153047e08b212ac73f019e220c2f7888100ea0dcc16d835f0d0209543b045ef823a04840ad42558a7211ac1c68655008a17bc093829b04a2222c12a83ab0ea5222e21a85f7075613cc28e87748bef2a6c3c145ef82b603342fb80fd0bdd17de32a80fd0ace2a6c2fb4883819e220c14d84fd0fb1220e44080e9002a039c1b94881819e0d9c41f80e301ca0da4440422d846a08b411284e4910308d40fa81f700b605f400c42438486139a116c235045a01e211fc3a1047d21fe54c829890fb145c3ec4879826e176243bc07505610c46188820890e3052c21745d18ac611fa06dc5370a85033e06d80cf00ba1744438887701da041243bc013002a074c03b837290e301cc03a887090eb0f6c2944873815a2d82437c4f104d121b62b5868c819f036c2e881bf06be21cc437856b10da211c06786ba90e706fc1af886f0ad61dea423c847095521be0b681d300ee0dcc42cc2e910dd175610985d482db05b442c487183a6005c1b945d18ba207a629c81e890df0b6c13b45d1837e0d7c2e8486d8ad6181a434c5130fb115a6290847a847f090427140e78742090427240db81b6039a06fc21d0b09036e02e810506ce0da406f80db00ba21a40fd823f0ad121a60af8187830e0062433c07302a1219625e874881cf039c42b486187d210b242cc15f0545215e14a84fb0d6b14dc29f45d18ad61da2277c0af0f4109563ad87670be20f4c05783c081cf0954073429189de09aa12ac2910ba214dc1af81bf019a14fc28a856b04aa1aea354c11d00f10a461af81bf0a6e14fc2e88515019a0a422e8c36706d203940e388610032015c217838d012217422e9c3130719174601c81fa81cf039c29b85d103d20d7c0df80cd0ba615ac12a86b48d33062413740f9892a1f5a07bc13901f1039e2e880e701ed175610f84e081cf01bc03681d30026039a07bc53701ee07a628a853e81ef0d9c0f4838d0ba2) (q (ReplayFast.packedGroup 6 0x59634586750cc20a44339416184ce058428d816501c2015430380e105f105961e880f704ce0b9c0b083ad07ae19a429882890b9e14142058451053609c40b2835303710f5e28d80cd07ba0f5c39943dd819a12aa1d6c0f70a360f7413382e70a7217741d644ed851216521d6c0cd01ee099c17381610a360f442558831075912ae363875887a303dc13382e702c2146c41883d08633120c18c8ad087a31c4438c83ab07a110ee056886287bb19a437a825104d205c413881838dc600dc08241618306038402a85b702c20c3417cc50f04fa0e7c15fc36d00221b8a0c1c0f707ba0be40c182bf0e82094c3d842bf887a1dcc15f836106f20bac138843982e216c215fc6c90c5a08a415f80cd07ad0be61ee80f705f20eb421c83ab0f8a1e54395864d0dba1b1c114856e88731e043bf86410da612f426c42f982c2109418080dd0966016417c442580b212cc2e943dd82ea14e42ee4319807210f418c82d9034612021ebc7170d8e1cfa1d7c50515a1060e21e84b300b2060c13b43ad8e221d043a4874d06c210e2189c2970bee0c3614d85b3052d09d6186827082c312cc13a831302c10df638e86c70eed0be62ff85ee82eb03dc28d800b05ce0be4338868907aa05d217cc0f70016146c17382f90cd60f4c0ba42f98cee0b9e3ba800b00aa103417c80e105cd0be600580e10a360be4334825315361c6c13483d704c2098c0b886f706670bf413842f981ee1d0a0bac0e108521094099840d020620fc41e827e82e70e7c1b6405581c2015413f400b801619fc005867701ee1b7c3354115895a195413a826104c60bf2005c00b0ee903460cd84808017002c3a886df01ee1d02005c51b01a221cc0054095895a120a005caa501ee0cec0778449051a18cc387836104a61474135826902ea05cc00584ed075a0ebc255833303b6165c17c837c80172a8c2798a9f022a10ec04a800a81a3146c07b83dd01a21b7c3c1873105221c22068c0f707ba1a343c3400b81a215b400543dd8e861d3c1ee8a9a8e37114400786e28deb19a42058451001e005c18c82708dc70404082808900c5159e2b383610e611b1e1d58a9e8d47003c00b83188d3300cc0db468d8dee1ddc34683d70b111a3638e82ef0ded174e13b8441888210fc2f741838602060a0b0c669096609dc151830102c217ba0c1c1830545016625980590ba50f761ee86e88cd3143422084508ccf17240a941c982de072403c465987be1cf20b6c16d0bdd17fe0c08598830706042f740f78bfe0c0c18a80f704b609cc0c185ee8cab11440b6829a8c9306341394621873e107a309c48108f6067426640f781ee1a02308c3df0ced181e2288101020a003c0a180628bff082428580db04e117e62e382970bef048408040db831e036a2f7c5c90032178e06e84508b93098413180188b8f0404082808902a114ae0a98ac30a2113a628a87b681ef03dc1d8883301c20dee13e839f0b6e107a0f0c2db06d903de3b080f70eb20bac2e4830f0e2d03de07b81e10eb2171c1bd84270e2e0d843ba8773087220c43b7449983462b42213c13908510dee29c85dd0ee9078607b84b30a7211ac3ba4139827a1b4207bc13905d60c3c18481e101ee0c240f084270f020dec37a44278612078418782eb0b921cbc371837b893214aa0f0c3dd0de503de29280f70bee0d841be8045020a033429484e907fd03de25680f703c22a5a09cc1390eb20f7c38b83610852109c1bd40f781ee14a2213c0450266041a173c2e7084d1776256846a8b87140c1e28aca84eb09dc2e182748b930d841bc45c7879e08c22dec48108fa16e61d283308b6f01cc0978ac68b5b12cc18787d08ae305dc0f18045020915be06682be8a37145425987d889b308a426c4369887a09c215fc2bf05cf04cc0804055908216b4259805483df14e400c8261105504e610484b30b6d036e0c08a98819f12cc13b40a789621f62024c4d109c9011e173804700920ec4427813904aa0db41d080a70a4211fc0f784e4814f011c1d8804902720954427836d07420da428d85ef09620d7c1d8883301b6029c21a83b1052a033a28dc3e71556212c1ad40db81b6181a275c1770c31114614d872d052d012602482e782720b9a1b8c51b0edd0b9e1b882db05ce08240234139808e145c07dc4af0fb101260248047027203ea14ac1770b72114207dc5170fb212b441980fb0c0d04e602480470762145c3ec84af095a12c41af80db01f70d7c2de8af081b71c942e486488093012402384ad01b503de28d872a8093011c419856f07620a5407185f9009203ec07b81390cca171a09cc6cf10660ec414a80e3027213ac321817707621842275c299079e208a07bc0fb008e20cc2b783b1052a038c2fc80490bc603dc2ff85dd0b8e05dc30c82eb042a0f3c2c940f7808e0ec42b785f906be03dc36385c90c4103de02383b110660a5407185e30ade17e4024835f01ee190c2e4871a81ef0ec414a80cd01ed03ee2fc8766809303341af8615009203ec09cc4af09d610ba07dc5cb0d1a1964344886d027203ec0ed86108093172c32c80cd0bc6199c34480490ae118462dc861889d713ac0a545f9808e0ec42f6c2990bd30f3c54d45e38bc6213c1b645e380e221c22e4c04906fa16e617582088adf12c443e804681ef02a407b44f1810a0caa260c3cf0531129601c820887eb) (ReplayFast.packedGroup 6 0xc4e005831306bd099e133865286270f9431d851701f60f8c1f286f104cf099c3cc416d85be0d7c005804d02da0c4a1afcac900150c4e1f2867e85bf2a6c16f42f9826610c217ac30504610b9e070827c85bf05b416f82e70516297a173c04d103a0b7e026800b07ca05b41dd42c380de01b415842bf80160c342db8141085d0af616c8334852b06ec01881b484a3122c3c9416d809a05b429c800b0a2e096c139840b01c203640fe837b050e068c15c83b304120b7c16c852308fe130c26284210b0905b60b6804c82eb096c139837b06bd05b628b85390a7e12e412d827306f60f4c0bf82c3057105860a3811585061652026ca9b0099037e15c81a0809b013406f825b04a219fc3d8873c81bf05b4005853908d612e4189816d001614e423584b901be058415e8505080e096c0ba811482c3058406681010016050415f41618016141420382bd052a096c17c40df801605b42828407057a096c06f811507560efc17a8160857f039c11c84e5044a087c0ad42bd8a1e002c070859b04fa105415f416d8016096c28280df057a0b9c203816d02eb05d42c482f30c4905b60b6865e81bf096c06f42bd8a7211ac282850f01c2166c13e838308b6040a026c04d057a0f0c1b7804d06f90f0e02682bd0e790dbe3ab836f0e290df6070871a857b002c29c846b09720af4189c14709d90be6385862f0cd605dc4378a9e822b1ccc31c8713022a19d215ec31301c21d6439f836f0e2d01360268774845303642db409d895e002c0708883052e0a6c5628415082e183a02fc521080d013600582bd009a051c1e8853900be08a41d5809d01f21bca114c6e90e9a0be424a852107ea0f0c339409d8e0e0bcc1df404d8a72002c02f82bd0e7e013404e83ab10c20f442068123061a079606683fc813b05b4377404d8e7e002c07c809d0a4218f402687030dba0f4411485e4813b1cfc1f9851300160274066840701f218a41d580f903ca218420683fc83cb0eac36283ff03ca05c40bb82730cc10be631b804d0e910af629c805f06fa0af417c875487a30fa421842f98c82013417c43c3850a2b4215ec0e1052e0a9415382bc86fb0a843ac42bd80160384562807906ce105442242a180160384186814102010a56318870d0dce05dc1788618845b0bcc2194227875618ba105c3ab0e79013624384bd07ad002e026837d154a002c15e804d8416143c02684c1153608b2026c2a1009a0a5411386650c6618fc28e83ab07850a860268435052a082c12d82510cda147411387a30d05089e113820a82eb09440ba4295954a08b6116863b0542013421a820b0a1e0a52150c20b04b60a821d6c50b076616f21c6c44310510d8e257845684db05dc13640d1888a03421afc29907660ae2161ca9905230bfc104420b8ec2082c1ef8a9b041708b4148820b05410a461488273045a0dec0c5817f05722a64104829905f60fc215cc17f03160062148caa5009906fe1588225044211fa026c3dd045a06fc321804d0cca1a220dfc1bf045a18ea0dfc04d037e08b412881750d2d06fe1e8804d045a06fc14842a1845a19fa0dfc0e1053606fc2b8867e85231a5c3608782844f143c14841e3895e0e32026c3ad009a077e12d828303f901361168653045a0f441af84230a9a072c06681bf04b603bc37087830586211c1b1861d081e089c150827302e2078c0ef861900fe00a40264227832212ec1fd817103be089c15c442386be096c14e83fb081603641588225042e0ae63708783057213943cc43fb84b609ca1afc25b01c20a6c18681bf0b6e09fc1af856a87bb002c15ec22d0ecd0ae611482bd04520eac09982b907ba136a15cc1330756108c30e83fb09b2033425182b902050f761df844b0a4e041a1ebc44f09ae075c0c843d3831609ca0e1c1ff03850f46116873c84db18641de826c8777082c33f40df8cd6037c2d843ad845a1d7a1bec00b0eb50dee00985e286f30f3c56543618706041217cc8310efd08b60058769045a18f4332868085cf1904332868485870d8425441e586be08a40f280450c320bac1c442b9808a15f2148c0e106f6166a133c49509dd08b612d85d6832310d4253417582ee09a20b6c2f30b110586179865c822b05dc40840f7815a198a04ec53908a20a6c009801707761aba02ac5390a55002e04e800b01c201542db80f7061a143c310827c81ef01540ba80e10b6e107c03b839f158e040413e82c30a062b4204ec00b01c2096c205827280b3027405a400b8a360454292800b00b208b407b8161022a1494005825b0e861e140b687230db105b6322822906fa033415c854c82c3146c07b81150a4a002c12d81610e820f4c2c987230da5058607b81150a4a002c12d819102c21c441b0844102da0de20b0c25b0e460f4c2134115822a1e0c0b082670ce9045608a82910016096c3914291822a0584340825b050a07f208ac51b00b203dc148800b0dc2194c3a78567019a153408a829d0c2e1e62148c1610d02099e12d8266845b096c0c88441095a0454402822d0545099e1438578845b0374554416d85d605960c6827080b305840b28059084a0c040b6868b02ca0164212830102da058407b867302ca0164212830102da0bac0b08685045a0584330416d896605b412d829b01ba2a9c2cc41658e2e03dc39f80f706ea05840b2825b07ba1bd20c8c19104e5))))) (q (q (q (ReplayFast.packedGroup 6 0x143c1d983b5057209ca003c00705310d5e094839f15b600541ab45758a0a143423e4507871620941c3414b80e201d40a5448587c608c2239c04f0b222cfa060c0c1124d061e283848482fb05f40c3426595ae0994238444f889e02ac054867085eb27fc26a8a0e855301d403b85c9055108ae03f822a809b1124026411387c60bd2000c11300010d961d0885c839309840e4426d817a09b2066c36501990e0616c84728637042c1c542db8402153210fc03705b60e0418d4125843e15d2025c07f024a012a08dc11b0f35150e2588542890716dc0054143848e050c167445d8a42120c0d187dc86bb0d7422e835a8933148421e8483093216f22dbc4b70fb116ce28a87fe8b4f0f942e74245830209121e3c599152a054a0bcc317063a00dc1c540a58f2e12f43cc400582ae0774013857b000a2d3c1e483c700a202940bc459b87b61cfa1b2c3e107b61b92022c04506ca259a172c25705c91666110819e8b2f091c167459388420384159458581c21082114c3a7045115f626e853e808b01141b289dd03ba27822bcc2e506611506037854084d7004c00b86a304d60c722b6c37714dd125e4bc837714090ebe1d781fc89230b9419a42518ada1e2c128849709221e22128c78b0f1e11243c58250848b091413842438962090a13ac43d04e911362bc83db089915be2b7898d12fe075c4c345798ebe0f5439e43d1938202ec4a640c387a2030c4cf80c91269030e06180bd12590026004890e8ae3089434f456f8ade28f40ed8a1c8adf07740ec8a168adb1a4434d86f90e0911ce171820888e311cc23c8510870711c41c1456b802a02d219cc3a50671159e1d284ca821f043c10184048a9b119c0cb45338db60a7c35d45318c460a7c30d452b81860324065899c86cb0d940ed81d712d10d964b281d913bd0c7e4e6837712c505a600b816906ca0c7a293c91711e611b4442445b806e145428b82db08b5148e291846508ce23da291c88908c621ea22bc03708ad049e14d812702a5141e05680ab0b9913ce356829f0d9913be358829f0da1023e273808f09db00cc02144eb801e005c18e44e987c610c226dc3e3053113660ed81d9136903ce1a2881e81e303c407944ab8956136448f81d7124513660ec81db128d135e0d584808983141440a44ab924225140ee894884d712cc2cc4257802e0054132406181160182052c257014a09aa254c08d0061129e29e84e6888b020c45640af815e02b4289851907b619fa057c0af0a26145c32c40af8a2e1cd405784450a26146406388c710a6051c14540af8a2e146405783db090b179c054866a88eb055c235c201032d116e1c0831e815f144c28c867f0a26145c39e80af0be9115e28a85170835113e2f580ad0b95111628985170a32111433f80ad0e7911161ed83cf0a2a145c39b84930e761114226c3df0e69111629e84e70b4e10c2221c2830cdd10de0078484886b12d4151431382520c4a176c5150a7e0e1425a86b2810f005c0078666805f00bc0434189896a0622004c3a7086900160ee8009000a15ec5a783c9009e05ec21b82ed0899074e10f81d288830f9456540f392c226b407989a6886b089426640e987e603a2115c1d903fe08aa219c285155500f6233803c884f08342024425801a1092096c12d016d109600a831a8847178424a8608881f02340a8c11f02a1102e2e3811f02010ffe0468150873b02dc05a806d001a010a170c39d05c20ce21fec3f50db204dc2ef43f5827a04d430043dd844613220d0c03903250636143818d075e06821ecc08d02990f5e01c82be85030c24402425984b20a7c1404267881a099a027c07f009d06260c4848287a7067423e4097960e025a1e8c9c3129e02ec4f242398472131427243c3895a1eca1ddc5070545021e0438062835f051c2ca400180fe0002098c1af035a04c4274438388ea14421bec147020d0dee037886686f30474076420b84161b821b7c7f1127e1fdc49640d7910e035a1b2c4ad05450d8651b87bf14210d7e37f8a39130607745094313825e0a5a16fc213039d0b5e01c827682bf057c0e842bf85b60062150c2a1136224c405f89a2854309b449c80c513b509b605c80bb1285099e1c98544843b08740e94229844a1342105c29f0d8507960fe81cb84ba097c00c417586e214a204ec09d0d9d03ee1528532813b0f6c365404d809a0f3c1af809c81cf0e8c1ad40cd8e7a0f64378409d809a0f3c00580cd095e03ec218842d09fa050404e830d01fe0e2c16b83651565033631e804d079e03340738175079e0bd40e540e7819a039c02641cb87c2199432f416d87b618ba073c3db0f561cea066c04d02da03341e780e705ea099c34b40e7879e002c216840d0452072c210875700ee082c0f280e6839714e4070830d0a1e13f417383610a7d033602683cf019a206c1bc40cd84da013415081cb0016101c4308505081a0afc06686370c3a1902150c00b0542141420381cb839618ba136c04d079e20740b6804d0e7e0b7c13683d90cbd0b7e005840707a221842828141081a0afc15080cd01fe10841cf838905d613ac30e868482db01341e7816c83970f64312416d801610c412d800b02820c3413980e102da01dc210842c82db0ac42ba81ca809b2a6c16f800b009a05b418981470862002c1f183e50de218ec0bb861905e21c52133c2670e11) (ReplayFast.packedGroup 6 0x37e0c68247011a0b3a06bc8a1059102ae0f380ab02ca110c12480df01ae06ec124844302fe14642cc82ad04b616641c184e482cb0614055826b007207f428481cb02ca1bec18184b884d71794055c573015609ac0d8826f89521652135c28304d602ac12481bb09ca09bc37e86f284df11dc34e426b81560fbc14287bb01f902ae0558525019a0fbc003828314cd08b60dd8599059103ce079833e8437068c2de418d8062079a0b2c2ff02c900160ab800508d503e614283ae815702ac1e78433019902ae07c86f1015603e410d818d092a1d9a0c6c73d0fae1d9a055c0f907de0a0c3a5860d0156270a07cc285045a03e43dd84c70e0229a414287bb031a1bac24386ec81f308b41428831031a131c13580f9092a123c3b140f994d203e425e876284d7131c39b849510ca29a2116c6ef0e7620c40c6876b045a1d92134c077100d097e31b8a6284bb04dc214425393f22cac4fd417d802e09040be84b10c4905960b281fc849704dc30f423f826a07e2118cab3008d047e05b812d023e10ba0fcc5db027a17f20b0c161026a21e436a41658a1e05920f4c5390a8505a60ae8168819f10fc06741b987660a4209dc53b03f604ec0fc403d868a00f2087c00f04d50216042810e82d3003c0b44171847e1db2044c08905d905862ec813d0bf5052610d828302e205840a441b5816a097c0fe418b824e07a20bac1d308fd05c61398291031505b616f81b482cb0c440e540f5879e10c422640e389ae0d6206fc2830a1e0ed41d980de81b7001c3d4409d8a7617842884007800e124c3b4809d01b60f8204ec09d0539036e18485e901b502761f080f501c60594003851d0b4214a41e781890a4a05b4564809d05f220820b2c3e10b42001c246823f153503d61f080f50c9105261418147168e167c0c5823d048e005400884b900c61bec57b810281eb143412e825f05fa0592003c0070ee5038e1f0814901ea038c2d0851d10ea19aa07ac0e30462092c071c0e302ea124c246825302920f8400385250b42121430182eb060a1e842f6872107520ec43bc871f01ea2a7a071c25302920f841f1830b0a4a12142f685b101c62a640b8834f033606e40db828b058e10c20bac00702e9094e54d87a707b6179a0c7c18f04e908a61ed873a8293052428e85ae82930a741f08149061208a20a4c14909261e9c2f8414982922a6a125c0070cf908c6249867884532a6c12983cf0c6209a20bac7a70be50526003861a82271dac244876481c7140c0688a98800f18240034095952a07d2032c0e300ca09fc287831280cb038c13e4007812a001c256806507c2001c159828106122062003c007012a0f840ba824b0452044c41b83e302920c2c2e5840d0c2e018c1bc82c501c2136c11883a909121c94551877a84630ae43264229800e05d404a83e100160a7c1e78363049608c20a4c147106a0924166822909c9001e04a832f000e12b4032c26f09bd001e19783e102ea20dc1f185cb06160254032824b090a0bec2688249029213941d3883b0cce001c20a842085731e34332869282eb02540ba823f09120ae2197c09506e20f7c294424b8222092a159c525089a0a7e04a817481fb09240de81bb09920884164409587c20254159829f07c603f2162c30d0a1e18642e4429f87be2a6a118c2310d660de20f2c6c9053e1a9a0c5c1e703160792159c095053a0f8454d83cf01fb08e430e84c3065e03f2156c2490cde0b3c090823905650a76292844d1535077e1968358822b0e342404095812a0f8454d859b07c60ab204ac115012a0b140ef825b07fa0aec14e815307f605fc42a42c5822a077c1fe82bb053e2a9435b411b8736046a0efc115154a1b6208ac095022a110c090823903be0aca04ac681058a10e404a42c5858a1a022d7c6110a510b163d385f10f4e19942df42ad8b5e13a441b85cb09b600ac15685030a160b121b1c30506c616d431443e187c21bca079c0f3101e255231bc94d068a297220ac3b1105a09f420a885087c30f8454d4541871a11f2229c51508a61502180c02f020d093e038824e819f0c040674035806a041a319c43d0fba0b642de45a186120f8c06dc5a101b60852318c1710b4118b611e8b468c531ca41aa45a184e2142c10a426f86e209bc1d385a08a830f14288417382e6011a268c4e907c6172c0a5822f09d213942a084d085730f6c39b423f87b61ce2032c065095e08fc15c414989d2052441b447b806e041a162c4c308f505260a482c50a5e1392185c30b046118960e381f48c4300e434c461d8afe10c21efc3df0ec1186e1ef875c8c330bec3d745978292165a30bc2730531174e21285d28c1312c434345438a86002a051c0a3062200621bcc5af05320ed41bc46079026254a1bcc3790209102e04c840a84af095c2bc46018802041a11bc247046d17fe2db804c830b0a0c0c245f78f9a08221bcc379020d17be05f80b90f3917ae22083e510350dae1f9836a8bcb082428781fc8bc70ec454e433f92ba0cfc5424307860e033a2f0c0a10dc5177e565850104e101ae03587e28bbb263c03f8a468baf0d3c15e4377933629f41bb8a74892f125c50545d3953208222e6c7bd13d1172e218812308590026004802486db0e841b645c782ae153226cc4d912c516463cb8799090e1e421cfc64b0c9e121c32342b989ce0e2c045850684e7)) (q (ReplayFast.packedGroup 6 0x21ac102847281eb016c0af87cb0f82075c3e340cd8a46149a05dc7f508ce1f9202dc05b04161ed202dc0bb00b614f408580cd01ea0c6a066c5150a2e016c18b80cc8177016c37985130a2e090447983430175090628b805b0de6144c1a5834507de23ba066c05b0de6144c28b80cd07de23841a48910841706cc46040f588ae0e1a05fc3490f6902ee1f7891080b7144c28b851900b603d40d980bb02ce1f7c3ce80bf0196082c3fe83ed025a10ba05dc05b01ea06cc05d87a5048202642f7879e8483016c080422b88ce1dba05dc05b04561f7c08080bb01322022115c05b017e031408080990fb503d602d822b118e13e427a81a9145603d445d846709021dba07ac5130a2e0d4407a88c48457210c29e87ad018a09d202dc8c10a26016a105c5130a2e14640b387da814b082c05288d683fb14e429083030b92086c22982ae83d7274c0f5895c8383070414941db846e0b320e0c25908ca118c51841af8b9e0f3c214402b851200aa0cfc1ab02e505fe0ec81dd1429057e0af81db03ba22320afc85b03b2217a011c0230ab105361a486f28223116402c40fd94ca135452340fb870a041a06bc0ad0e6900ae12480d70b2a19bc153802b0786090c272800b029a0f6408881bb037a066c23b81a104be0d64379402b81ae00ac2cb859504921eec568840901fa141414e402b81ae06bc0158167138100ae12484e50056092427285970cde0a9c152829502be010c07d800f0986067a0afc24909ca165c33782a701fa130c07d40d7849213940af8249098a035a0afc0fd02be09242ca84e505920104140415f849a05fc13784010486057c1268249056a0c84115800704820d840fe848b03821a92115ca49132229043e4822b0b1a2d3c51080db00a2185405489c4849b1eec124824d0b4a0b3c164828184d215c20afc82702bd009629c802482db0a040b6401f803e295a043c087001509d63f687ef0a7d016602c82310a2109360378071049a0122131c3810661092e0218033041100ae274883709b60f8c13a83b100550906313848b0c8d04d609a824b0b7508ee5038391141107fe01c816283c707fc0ac855e82e710f40f14047808e05ca11ac2dd054108c604d80b4842310f421a41f7802608ea0fac479042107ae05d89ea83c714843198270838f071c2118602838f122c2478604830b097c379417d8c2a02b431a4047808e08c20b5c3e90b9d054e0a9839307362a020a9ca7f072a2a2209ec2ef0de504c61a286f280cb0b5c1514057895a139c098805680b70b1c1454057895a0a0a00fca5314aa26fc00f894a808f016c02b8537095e1bec02384030a7e13f414d4057895e016c02b8537080614fc28c804680af12bc02d836710ae015c20b813c80af015c02d84af10ae17541b3816b0309016e25786b5095e0e2c27d82e700ae12bc095850680af12bc02d817d00ca09040a981fb03ea015c41d84e282a705f425785370a7e016c0a981eb0715054e12084fd095e07dc0a980570a5e13820bec05b095e14dc201836702fa14fc27e824106260a5c14d860f00ae071a0bec05b06ce098c18982350b55016e15c83b904f20edc3e1805b02f9071e25781f703f6078c0e383d6857306d40234277889e258a10cc2190afa1332097c12f0b25064e21e82770ac6117200bc0170022064a159c52106321f42156c73707aa1d6a149ca33152611b45424259946a119c543421d85260872042c413010a162a122c3f306e508fe0ee820509aa012a117c385062d01ae03583888447001c24e41999006200429f418b88fa12041d2885c82d314841f7416781b6113a073c0e7085901f603e8167036a05a20b3c22f036a08fc0d1819502ce1a4c32d86570a3e09620b3ca9502ce0f1c28682630665059e0cc8167031505a63498695090e1a3a03ec23f034e16ac0d5824509ca088c03e8169033d0916122823f034e06ac1f384e500fa0d6a11fc1a7055a06d4190867b036a08fc245868e855b06d434a8693091e1982150c3c5063905a60b48358848b0a2c117c0db054101160228245045d0a860da82890cfd0a7e1f98418843710f4290821a853b2adc00783c7052908fe0da865e83f30e5c01e413783f204dc11f86d68523002c0e7428b836a0a2a012c2ab0049095e12b833081a71454069403d8106080401e426d868a126a00fc01f007d0636147818d10ce133a060c2a10a56030413680c71265030629580c11255030e00680c282db26bc4a080bb13b1057e0af816c850f0bd4506428583b628ea132c2bf071509164b184d903ba26ea0bec17d0031021e0e380868477003c1224211836a0992051c1b90145058e0da81628237084408d40fb847603ec16442838a2a0eea047c08f036d039e073835c85031f9c3f4427d88961d9a117c4d9136504f611785aa826b04f409a85c084eb0e9c2164273835a1392093c073039a049a0dac1b5050e05920bacb6702e909ae06d879084b7037c30380bb0b9908a61148770849f066c0db4045808a02ec25542478efa290a0fec6b90382191a0f3c07710ed072e2b68992836b0ebc0b2418d80de01c426741858626107a0bfc0db0f2d059606d87748227044c2c8414980ee093a089c113091a124c3c640f98c8e125432740df863e2722061c015063902ae14180df01f202ac14181b5018502ae05583ef02920fc2055c2830156) (ReplayFast.packedGroup 6 0x29e2078c16501e22b44281820881e3059414481650b9e0f9c3dd814309da0af40c240bf817e114206ac10b04c9034e0398ad281831434282847d074a130205fc12701d102e608e80e8814b27d454883f71519022e49789cf049a274a029c92f13a604c44e5404d92ae0fdc4ad401d81c208fa004c01d036a00243d08210806b01fc4df401d85122704004c009036a02e40c34009828e10bc0298147020207f41be80b9025200742cf82cd03b60a240d9808b15920e8c1f7800906b20294359401d828e040458280bb003a02640fe837d009a00bc06080bf01720fbc0178101006a0a94097807107461acc1ac4035805e2b7459c8063044200d40db404d817600740da81fd017205f4069804d04d608440bb80ad0ca2086205fc14702022c1405d801d013204a40fe837d046e0b04134836f009a00ba00ec1fd06fa0a242e7816b028607c420080630d6607d2004cb2d06ae002406a84a30039014e1be8147106a09241678b57017e014c2978acc817f0df40fe8147020220d41248b57017e059c031807115ba04a42c240bf82520b4205cc0b90b4e06d405f40b9885e04b405c40db940e283409889408173036c0b6840106fa02e206dc3e3159202e205fc147017d02e62d381b5017d02764c78a4703ba287a04dc9c113c602e45004067813a170c21e8521061e0c0c18a830903121f340c180e30312148431985c900ce066c00c809b013e20c43dd821b0356069c06d83310b720aa4022814f026a14c414386bf0b89036e0a780f101b616fa0c1c53b093102760c485c3061e02744188199087a14840c180e2833309540124183813a0c0c18a85c90a1220c4290830306120cc4319828f0aba066204ec521061e0c0c18a830901a2006404e809f0305027621e8521013a126206dc4ab0262036a072c0e5022504de0b08243026d03c6405813101e1093e0c0824e84db02543b7416987de05a45684265841607fa12fc33b05ed08b619d822c84530cec114425986760c9212bc33b0651088e19d822284a30cf4379424d86961bca121c4950de503b61f980ec847f09fc3ac40e581ca1d62070c0e10eb108d6013823e805706d4015409d801a02720bfc4670469036e06d817f130a075c4c5417f82fe0a12120c2f10de5011e02387c283b308241f540db942a25f40ec8a1a817f036c05f417d81b605f211ac0db04d908b606d849a8453036c24f421981b61aaa108c0db0d2d013606d804d0a361d9a105c3b10eb1081625c80fa83ff09e43ac41f18de614ec0a380a50c0207c20a9c5450722054a0fec62d051205920fdc0130ba507c6217816d06762de400a81f082c718840db823502c500e618b8039018612dc13241c7838e1bca079c0f30de507d61f486f3002207c627b80f280cb12d421e82110fa201940fe84a108b9001e00381fe80b3001c02c41ef800e0b920f0c007043106f600382568377001c248409d800e02720b1c00702c5066600381f482e3001c2bc4167800e14d20afc00708e105760038aa080ab001c02a40a7800e029a089c00703dd03f6003882a81f7001c3ec40f9800e0dfa07ac00703e1038e0038510819b001c24140bf8cfe02a42fa40bb800e14fa057c007094a058a052c0070a7e051c07d4095891e1bca047c0070bfd016e17986f2808316dc003c007012a023c02d85130a2e14f427180bb079e113421685cb0082029428a8355074601e405f80ae814b001c04a808f069e111c02d853d09c202ec2898517045205c406681ab01fa231a04ac095011e001c27c84f5014a06ac23e40958de602ec04a88bb0682231a04ac6f30176025445c8347118d02ee047805b0a7a138404780070a2a13e427a851301c602ec48888c5035611f408940bb8176001a071c5130a2e0fbc04780070a2a13e427a85131222094423e81ab118902fe04784f909ea0f4a052c08f00b614f427185150a260944484408f800e23040d8808f000e029402d853d09ce02ee28a8513118213e41a984f506a2038c057c1131211029605280af122202ec460805b0a2a13e427a85130a7a139c05f8481022502fe0d580068177029404780db000e0d3c48288dd10d614542898517077a112c3a240a58a26036c28a80a50fe602ec13e87e0817714f40cc40a58a7a066400388c10356023c06d84f909ea144c1a7848101761db2047c0bf0de6036c460800700b6145428985170a7a14640d884010c0207ec22782770fc21fac0ee81ab014a066404780f8817f036c460800700b6144c28b853d0a3202340d880430802003c01981fb014a05f456080f4814b14f402d81fb0a2a144c0cc87e10fd61fcc4b1844b03ba191a003c00700b6129a003c7b5000e1fe4062884c800f001c28985170ff202941f6844d1209029628985170a320a2c0a38166800f016c00381ba812b145c28a83170a7a115c18d4007817e016c456815f000e075c54a889a800f016c05f8909014a068c29e80950a2a144c003839e814b029402d81bc814b068c0ae80bf00b613f428983dd0b320f1c11680db014902fe484805b115a11843da80bf09aa243423b88eb068a1bcc1ac805b088a057c0108547007e154447d8b4f0742116c3ea804f06ea078205fc7b508c202fc19d822300b611141fc85550a8e057e43581a3118102fe28a85170de602fc1a288eb11ba106c23b831708ae00e448683750faa))) (q (q (ReplayFast.packedGroup 6 0xaaa017c0090561008e004814e80430024311401787ca0592001c9d302ca008c00080031396005c0d88035069e26dc1a8882f1392177c22582ad139d005e00480031396008c4978017029a00fa00bc0090006272c0118021137e00bc00b835d071e0e9414781e713aa26bc4e384d50109005e0b2802f004226fc4978003139600042968069069a27242b0854f0aa6160c58483cd007a005c4dc81a30162112c4db4017804226fc49785610aa22d3c00189cb05c227340da87fb032a11940db89d50672005c0ea854b01ea258a01ec003139600844df81b50ff608b4111844b09a613544db807d13aa26e41d28339040e07bc00b89bd038a132a017c165001200844df892f0106000c4e580010ff61184290832d005a0d344e485610a9e154c58483cd045a088c22584d5136e27540d1846f13720164100846b040e26840aa89bd04f6271c20e89d102321a844e6836d024a01040e9402d827e0592001c021137e0c8c016800300a500b60118021137e00040d581b1006a26e44db820108ce171c2c085a307f2088c26984d513aa095c1c78397099a034c4e8402382ca000401181ab13a626e401a805f005a08ac4e5402d82ca008c01a805f000206ac4dc81b1136e055c4e982e10bae27344e4844b05aa00b401e857b07960f2412f817b06ea0c7c0ea802e807b0594011803500be00040d589b9036226dc4e98021041e275419c83a50ad6268413d89c7044a012422f4035800206ac4dc81b1136e055c01089bf0402274c2008963006a077423489d5004e11d416d84610d3a272a013c02703ba15ec35e83c90b1e05ec1218b3e804705940048021137e24bc041802307d2274c029814d13920af416c8839097e11842dc89d103ce27544e384d50235008e01e81648043059400081b30042008c01ec08b027e039a011c1650012000401085eb036624bc4e9806907d2014c0a6810b13920b6425f831702f201dc03884af102d00860b280090002069c4dc81ad136e00842a78b09007a055c0d9892f0ff6008c05b80b5025a2cbc084801313a2271c213820d00860e4c0cb852d00d204444e6846105d1008e00081a7137206cc4d0827b138e05b4048804a8043002401e8001036624bc0d689b70042274c5d1802300a600fe4e484bf00ea0a3c05b816c807b00040d389b9036624bc03d8081135e0144025803f1341000e00489d3139624bc00189b903f200f44e88399025a27544d0841d007f09ec4e3400393a6272c00180830002068c4db80211746153c2c180b100fa1184111803f09aa2bc203ec001034601f44db40b18002068c4db89d3045a118403ec07d152a2d740f189bc80d3015c03489bf0892274c49780c51396014c001822d08c2118c0584003810600042d483f9161215545d1800300420b6c4db81a3137103160b2892f0002274c29680c5029a042c4e489cd057a18cc0c48477104e275425189bc818b015c03489bf0892274c497834d139215842a983cd045a08a423084d50163131c4ea4043939e02c4021406982ca274c00080690a42031406481b3125e053431989c88193069c00040c580d20004055c1650a42069c0d681890fba0da4063834d065a1042034c44913a6000405580bd125e069c0d689b9136e00840ab80c5018e1ee44ea846500d208b2063c0090291031600081a7137206b44db815700420754119817b0aee0fe4116817f08ca272c2b389d4817b06cc00040ab800206cc06b409d82ca06c40cf409b82ca069c0d68172812f03840ad4051801202440a8404b80121522021c0cb019226ba014c42f03fe00a40858a6c8063000453881b3080200c45258993046a288a014ca7104a204c453580eb12a1006e1c280ba800300044a6801b13c6270406280b11401006e1e880018002026c0b28009036a27040008a0100360e7420481390155006e0b2801b07ce0e7200dc0011402297c06389c0800305940468001081202c402184ed13c627040088a5b017a297c1f2801b14ba05a419a401b84a2298a000c009011a053c147837b07fe103c07786a9024604844f189f114c229640008401138202f452f80eb06a2296c52e82d3072e0964277859d051a025a000c165011a263c000801b0052009c0218a5b143e0d4c1a781a514c60abc52e822b14550006004898f07fe048452c812314c20a3c046837b0d5227c4084814f01de035451581a50352298c50f8a470bba0274028823504060004025855714ca28fc2698405031a11dc1b2826681ab002420789e307fe048413d8a58817313fc06a40a580121b42015c5eb02c9005625f810b066200441718ab7002a07fa004c1650512059401585cf079e10ec05280b90bce059405280090e6a173c1e7825c81af014c4e9892f057a05344e440b982ca035c05c8133035d035e05c81470ec1033608781f681730404167823d013202e4180836e8173059416582cf042e02e40b580cd16720402015c165005605940da867d01ae1dbc25e8289098e299206bc83102c902e60b280a50b9e00241f540ab81ae19da034c5a907f22c242aa819700d22e8a052c16505120292033c16500ae019a052c1651062173c05283e7015600ac4e080b904da298a05cc67d015217ca00ac10b0662013400a80b880ab142c02a40a582ca0a24078404d814a049c094814d009a24f2094ca7707ee27ca093c95b029a) (ReplayFast.packedGroup 6 0x760da8680802f0014080800d007e0244012802101e2001406e8017003a0302010c0050202002c104800d007e010c01280dd002e143404c80050ac6120400ec00f02d9005e006803f004a00140058539041211ec07e400d800a007400b80bd0056038c00b8021001a10040168337000a00bc4fb89ff140e25dc0078026805f0014506402793fa08040ab80270a9900b60108017001601c4125402b802e0014012887d005600cc016803d10fe010c13080870a0202f404280e7001a003c0e4816f020601cc0f68290805b005c00286008057002c10a803d03b1008e0058208802f0014012816d165e08c404c8296802b00a4002c023004a005401e80170056001407881e90ede1dcc04a81ea8047002c14c8017004500ae010808d0037092c005c0250a72140c28780590122010c01e801b000a008c0dd806901b2022c005401b8056006c105850301220a7c021803d076a016428780250a72002c085817101420342015c01b0a060244078816c8037140c021803d0802041c0178503008600f4015800f075a01cc03a80bd0092133c1058091053e009429c850f02e20ecc016836b02a604242858059001a09c420081c71452006c5198a57038213c2017c02b00ea140c021803d00b2082c1d9802d06d610040da86810e2e02a406f402d8766082c02c824500d500ae2818043007a100408385e30a1e014c012402981c6036a012c02501ae2b3c052402580561d82010c03d0029007600b84308037125c38b40198ade046a00ac2990a06010a000c065000100460658000801f06ac000400d83620002005c35901e500160028023007e02440da818700050016000800b005a00fc23080150122020400d8019101a182400e8401035606cc0d88ab703e600440c5850b000a042c1b6847e800b00042008105156e003c0d981b103e6087400681ab0c12203421581450282047c07781ff01da07142bf838f004a0e940178021145200a45178999000a2942010c0210e2e09441bb402f805e29ac1288a6c804b00040d881b303561004012803114e500be5168995144a00145264025804a00a638b813d04821cda012ca7b0043008439285cd022e293c4cb8a2f005e289a010c2430ee5007600c802d007e0054040842b0036047c1e780f30216034407f803f010203cc0858021003a203404880e8804300d401c8a6b12a205345384019800200b401f8015010210ac00d811f036a002c00c80350042009401480f3037a0e9403b81cf01a202ec07f8039071229ac25c81cb04e618ac123814d12a100e61c4825b024900a60008021002a006400d8141005a10ac01f80810122002c20081ab036606c455b8389001e003400881d10b7a142c0ff80ed0052049a017c07f065500a601a805b03960d7c31540218002005400c8035003600b4215803f01020244005810b016203cc0ba81ab036606c455b847f090200441d0850b048a008402d8028804300d40148a45144e293c0eb80b48033000400d8015028200fc0408019021603cc03e81ab08fe120426080548033006c0168015085600fc040801d0042006455b804c8043000400a80fb007e006c00580ff01ba0e2425c82390afe130c42584e504e6069c01d85408037005401f80810122002c00d84eb062e057402e80390275006e01f80150122002c0408317004200bc00d4021808a00fc00a80910102002c06184eb005a03ac0a08adb0042209c0e6821302c50086000803f002a02440058081062e030c0a08adb02ce00b407c80eb023e10ac0998021034e031c0f085d08043030c0da831709d6068417583cf00be0074010405f81da16240478736808b00fc00a809100160204022822f0209011605d8105005f087c0124019966e013200ac02d079e04cc214876080170004016803f087a0624005805f060e063c0118083023214ec00a86e30032047404540198002063c02b80ab049e0bf40ef8018802b027c371400b80ae00b421e803f001610ac01780d3002a184a017c001005a00fc0058091019e14ec04e809b023e062421e83cf0282051406280630b7a043c0ce882706d200bc04b82eb01120112031c0010966027404d81890022018c37180e1019a0da409082eb104e01160228227077e18ba066c001096602740d18455019a042c074c25b0e2206d41d580f70781033e08880cf02450316000800b007e0244062818903a2051404e809b023e04cc29d80e9019a03cc0d18089004103a6000853b018a06240e881b5013a026c01f81ef021e0da43058021808a02d415d8020801700040c481b5087a015c016803f0046020c08c853b001606f430940e387ea0292068c04d047d028603a80e8813f028404f80e2819b00fc3ee40c583020332058c03f01a1016e058805b0189040e081856503e6002a093c12914f10026004813680cb01940b2412580120792012c0090049048e24c8164824305cc0b2411b801204d208cc19302c904461598164821f086c0b240f18012102a073c00903cd035e00484ee81ab00240b040d38012052a065c45d02c903160048532816b002429840b1801213ca048c44102c9022e00483fe810b0024161408380120a3a040c40702c9017e02f816480fb00240df4069801217e202cc5c302c9014e004830c80a315a40b2404b856e0592021cacb02c900fe2908164807b0f9c0b240358012)) (q (ReplayFast.packedGroup 4 0x10400383110096005c0dc8021000a01dc03880c7022613b4412801301b6073400c401180160004104800d007e16b4012853900820c44021804b0372008425f8071018e1724276815f02c50006006804b007e002c01285390412000416c80110c660c542e4815e80230034025800b0412000425f807109da001421280b302d9000600582090042005c006803f009602442308005004a14e41468011080217dc01b83270002036c0ea80f503f601841c6807b043e035400480b300a227ac25d810d03222bc45428a29003e05641c881c28023002c1048017001a00fc0258091000a009429c80110b6610940118028802300440158027001a012c41381208023002c104800d007e009429c80af08aa0042015c00b0412009c00b800d007e012c04880050242019c064856f001e046c06d4027804208140124023801a00fc00580250a7200cc07e800d001e130200cc017001a00fc048804b00120062010c0210046015c006803f0096001400580250412029c2128437004e00ac27284c3098a098c03c80930066003c08a402b801a012c00b802509ba032423f8575017e02e2013c00d0042008c02580570016082421280b3000a139c05e816c804706d401281b9008d008600b800b004a00840208209095e04ac4124021802e009401180a70f99) (q (ReplayFast.packedGroup 3 0x16b40058209007e009429c8041000e012c0048401017a06e41888113002613b403781cd003200144ff400f8042003400085ad0016082401f80250a720104003804b0012100405e81b90622044c00984ed00de073400c8375000a0a34007855b0b0e013c0f18970801f0044010800d000216b40058209007e009429c8041000e012c0048401017a06e4188811300261724276806f039a0064002801f016e028c07282450476003c2308b350d7a11d412940098022002c0008209001a00fc2d680250a7201040038021002e0244025800501b6035400e8009023605dc514401f8022002c0008209001a00fc2d680250a72) (ReplayFast.packedGroup 2 0x36a00040018681015a1cfa000c00d0096000403a8263000a005c006803f0122012c00a4005800201b4006804b00350006006803f0096002c0008209001213b40378401017a16b401285390082001c18881b9004200140898013039a0064008800f13ed0046010800d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18509 : (runProg 6 (evenMask 217) (s18509,get4 s18509 0) p18509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h43 h46 h54 h58 h61 h63 h64 h74 h76 h84 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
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
  have u3 := (R (R (R (R Z4617 u43 43) u63 63) u107 107) u127 127)
  have u67 := (R (R (R (R Z4618 u43 43) u63 63) u107 107) u127 127)
  have u5 := (R (R (R (R Z4619 u43 43) u63 63) u107 107) u127 127)
  have u69 := (R (R (R (R Z4620 u43 43) u63 63) u107 107) u127 127)
  have u12 := (R (R (R (R (R Z4875 u43 43) u63 63) u76 76) u107 107) u127 127)
  have u27 := (R (R (R (R (R Z5480 u43 43) u63 63) u91 91) u107 107) u127 127)
  have u53 := (R (R (R (R (R Z5813 u43 43) u63 63) u107 107) u117 117) u127 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s18509 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6162 u74 74) u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z7448 u28 28) u40 40) u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2334,(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u7 Z339 7),(R (R Z6432 u40 40) u104 104),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u155 155),Z7822,(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R (R u27 Z1363 27) u28 28) u155 155)⟩,(R Z2663 u116 116),(R (R (R (R Z5389 u43 43) u63 63) u107 107) u127 127)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z6668 u116 116),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,Z1744,(R u121 Z2955 121),Z5700⟩,⟨⟨(R u84 Z894 84),(R Z6972 u28 28),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1957,Z3506,(R (R Z5836 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6224,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1172 71),(R (R Z7529 u28 28) u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2453 u107 107) u127 127),Z5245⟩,⟨⟨(R u65 Z431 65),(R Z6488 u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u27 Z1558 27),(R u53 Z2732 53),(R (R Z5523 u43 43) u107 107)⟩,⟨⟨(R u71 Z739 71),Z6719,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1764,(R u121 Z3046 121),Z5740⟩,⟨⟨(R u84 Z997 84),(R (R (R Z7048 u40 40) u74 74) u104 104),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u71 Z2019 71),Z3649,Z5964⟩⟩,⟨⟨⟨(R u84 Z186 84),Z6308,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1221 84),(R (R Z7650 u28 28) u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u121 Z2542 121),(R (R Z5291 u63 63) u127 127)⟩,⟨⟨(R u12 Z553 12),(R (R (R Z6550 u28 28) u40 40) u104 104),(R u12 Z553 12),(R u12 Z553 12)⟩,Z1637,(R Z2850 u63 63),(R (R Z5585 u63 63) u127 127)⟩,⟨⟨Z788,(R (R Z6788 u40 40) u104 104),Z788,Z788⟩,Z1826,Z3317,(R (R Z5767 u63 63) u127 127)⟩,⟨⟨(R u53 Z1032 53),(R (R (R (R Z7132 u28 28) u40 40) u74 74) u104 104),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z4930,Z6046⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6360,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u121 Z1279 121),(R (R (R Z7760 u28 28) u40 40) u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2613,(R (R Z5362 u63 63) u127 127)⟩,⟨⟨Z635,Z6614,Z635,Z635⟩,(R u65 Z1698 65),(R (R Z2926 u116 116) u128 128),(R (R Z5652 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z6894 u74 74),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u53 Z1879 53),Z3382,(R (R (R (R Z5801 u43 43) u63 63) u107 107) u127 127)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z7227,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u12 Z2262 12),Z4997,(R Z6114 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6174,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1143 7),(R (R Z7474 u40 40) u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2345 u110 110),Z5048⟩,⟨⟨(R u71 Z362 71),Z6446,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1438 84),Z7831,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2668,Z5401⟩,⟨⟨Z705,(R (R (R Z6682 u40 40) u104 104) u116 116),Z705,Z705⟩,Z1752,(R u121 Z2960 121),(R (R Z5707 u63 63) u127 127)⟩,⟨⟨(R u84 Z903 84),Z6983,(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R Z1972 u104 104) u110 110),Z3524,Z5854⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6244,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1197,(R (R (R Z7559 u40 40) u104 104) u116 116),Z1197,Z1197⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R Z5257 u63 63) u127 127)⟩,⟨⟨(R u12 Z452 12),Z6508,(R u12 Z452 12),(R u12 Z452 12)⟩,(R Z1600 u91 91),(R (R (R (R u53 Z2743 53) u54 54) u61 61) u181 181),Z5544⟩,⟨⟨(R u71 Z746 71),(R Z6732 u74 74),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1790 u3 3) u43 43),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5745⟩,⟨⟨(R u84 Z1002 84),(R (R Z7072 u28 28) u74 74),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2083,Z3793,Z5984⟩⟩,⟨⟨⟨Z267,Z6324,Z267,Z267⟩,⟨(R u84 Z1226 84),(R (R Z7695 u28 28) u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2560,(R (R Z5302 u63 63) u127 127)⟩,⟨⟨(R u12 Z561 12),(R (R Z6564 u28 28) u116 116),(R u12 Z561 12),(R u12 Z561 12)⟩,(R (R Z1654 u94 94) u128 128),(R (R Z2873 u117 117) u127 127),(R (R Z5607 u63 63) u127 127)⟩,⟨⟨Z804,Z6818,Z804,Z804⟩,Z1834,Z3322,(R (R Z5782 u63 63) u127 127)⟩,⟨⟨Z1060,(R (R (R Z7147 u40 40) u74 74) u104 104),Z1060,Z1060⟩,(R (R Z2185 u74 74) u110 110),Z4946,Z6056⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6380,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z7768 u28 28) u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2626,(R (R Z5372 u63 63) u127 127)⟩,⟨⟨(R Z647 u69 69),Z6632,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u65 Z1704 65),(R u57 Z2940 57),(R (R Z5671 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),Z6906,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1902,Z3388,(R (R (R (R Z5806 u43 43) u63 63) u107 107) u127 127)⟩,⟨⟨Z1105,(R (R Z7278 u40 40) u104 104),Z1105,Z1105⟩,Z2285,Z5015,(R Z6124 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6188,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1149 7),(R Z7502 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2425 u63 63),Z5197⟩,⟨⟨(R u71 Z368 71),(R Z6456 u28 28),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z7846 u40 40) u104 104) u116 116),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2674,Z5409⟩,⟨⟨(R u7 Z716 7),(R Z6694 u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1756,(R u121 Z2964 121),(R (R Z5716 u63 63) u127 127)⟩,⟨⟨Z910,(R (R Z6999 u28 28) u116 116),Z910,Z910⟩,(R u7 Z1990 7),Z3550,(R (R Z5862 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6264,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1207 u20 20),(R (R Z7613 u40 40) u104 104),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R (R Z2506 u104 104) u110 110) u128 128),Z5269⟩,⟨⟨Z493,Z6524,Z493,Z493⟩,(R (R Z1604 u91 91) u127 127),(R u126 Z2813 126),(R (R (R (R Z5558 u43 43) u63 63) u107 107) u127 127)⟩,⟨⟨Z754,(R Z6744 u74 74),Z754,Z754⟩,(R (R Z1813 u67 67) u107 107),(R (R Z3119 u116 116) u128 128),(R (R Z5752 u63 63) u127 127)⟩,⟨⟨(R u84 Z1010 84),(R Z7078 u74 74),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u121 Z2115 121),Z3824,Z5996⟩⟩,⟨⟨⟨(R Z271 u5 5),Z6340,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1235,(R Z7710 u116 116),Z1235,Z1235⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z5311 u63 63) u127 127)⟩,⟨⟨(R Z620 u5 5),(R (R Z6584 u40 40) u104 104),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1659,(R (R Z2877 u117 117) u127 127),(R (R (R (R Z5624 u43 43) u63 63) u107 107) u127 127)⟩,⟨⟨(R Z809 u76 76),(R (R Z6851 u40 40) u104 104),(R Z809 u76 76),(R Z809 u76 76)⟩,Z1853,Z3352,(R (R Z5789 u43 43) u107 107)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z7164 u40 40) u74 74) u104 104),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2253,Z4972,Z6068⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6396 u116 116),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R (R Z7789 u40 40) u104 104) u116 116),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,Z2652,Z5380⟩,⟨⟨Z653,Z6644,Z653,Z653⟩,Z1724,(R u57 Z2947 57),(R (R Z5678 u43 43) u107 107)⟩,⟨⟨Z864,Z6934,Z864,Z864⟩,(R (R Z1922 u69 69) u117 117),Z3488,(R (R Z5814 u43 43) u107 107)⟩,⟨⟨Z1121,(R (R (R Z7357 u28 28) u40 40) u104 104),Z1121,Z1121⟩,(R (R Z2293 u76 76) u107 107),(R (R Z5023 u43 43) u107 107),(R Z6136 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6204,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1165 71),Z7513,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2448 u107 107) u127 127),Z5227⟩,⟨⟨(R u65 Z424 65),Z6472,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1497 u94 94),Z2683,Z5511⟩,⟨⟨(R u7 Z723 7),(R Z6713 u74 74),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1760,(R u126 (R u121 Z2998 121) 126),(R (R Z5731 u63 63) u127 127)⟩,⟨⟨(R u84 Z944 84),(R Z7014 u116 116),(R u84 Z944 84),(R u84 Z944 84)⟩,(R u7 Z1996 7),Z3633,(R (R Z5872 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6292,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1215 84),Z7634,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u57 (R u53 Z2518 53) 57),(R (R Z5277 u43 43) u107 107)⟩,⟨⟨(R u12 Z547 12),(R Z6538 u28 28),(R u12 Z547 12),(R u12 Z547 12)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2821 u117 117),Z5575⟩,⟨⟨Z774,Z6760,Z774,Z774⟩,(R (R Z1817 u67 67) u107 107),(R u126 (R u121 Z3157 121) 126),(R (R Z5756 u43 43) u107 107)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z7102 u40 40) u74 74) u104 104),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u121 Z2128 121),Z4921,Z6020⟩⟩,⟨⟨⟨Z291,Z6352,Z291,Z291⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R Z7736 u28 28) u40 40) u104 104),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R Z2608 u116 116),Z5350⟩,⟨⟨Z628,Z6600,Z628,Z628⟩,(R u65 Z1689 65),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R Z5637 u63 63) u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R Z6874 u40 40) u104 104),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1867 u104 104) u116 116),Z3373,(R (R (R (R Z5795 u43 43) u63 63) u107 107) u127 127)⟩,⟨⟨Z1079,(R (R Z7197 u40 40) u104 104),Z1079,Z1079⟩,(R u12 Z2257 12),Z4985,Z6092⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6416,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u27 Z1353 27),(R (R Z7809 u40 40) u104 104),(R u27 Z1353 27),(R u27 Z1353 27)⟩,Z2659,(R (R Z5384 u43 43) u107 107)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z6652,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,Z1736,(R u121 Z2951 121),Z5693⟩,⟨⟨(R Z885 u20 20),(R Z6944 u116 116),(R Z885 u20 20),(R Z885 u20 20)⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z3498,Z5823⟩,⟨⟨(R Z1127 u94 94),Z7416,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2313,(R (R Z5035 u63 63) u127 127),(R (R (R Z6150 u40 40) u74 74) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6164 u74 74) u116 116),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1137 7),(R (R Z7463 u40 40) u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2336,Z5042⟩,⟨⟨(R u7 Z340 7),Z6440,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1431 84),(R (R Z7823 u40 40) u104 104),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2664 u116 116),Z5390⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6672,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1746,(R u121 Z2956 121),(R (R Z5701 u63 63) u127 127)⟩,⟨⟨Z899,Z6973,Z899,Z899⟩,Z1960,Z3517,(R (R Z5837 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6228 u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1174 71),(R (R Z7534 u40 40) u104 104),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2461,(R (R Z5246 u63 63) u127 127)⟩,⟨⟨(R Z436 u74 74),Z6492,(R Z436 u74 74),(R Z436 u74 74)⟩,(R Z1577 u63 63),(R u53 Z2735 53),Z5527⟩,⟨⟨(R u71 Z740 71),Z6720,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1765,(R (R (R Z3069 u91 91) u107 107) u127 127),Z5741⟩,⟨⟨(R u84 Z998 84),(R Z7049 u74 74),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u71 Z2021 71),Z3651,Z5968⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z6310 u28 28),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1223,(R Z7658 u116 116),Z1223,Z1223⟩,(R u121 Z2547 121),Z5296⟩,⟨⟨(R u12 Z555 12),(R (R (R Z6552 u28 28) u40 40) u104 104),(R u12 Z555 12),(R u12 Z555 12)⟩,Z1638,Z2857,(R (R Z5586 u63 63) u127 127)⟩,⟨⟨Z798,Z6789,Z798,Z798⟩,Z1827,Z3318,(R (R Z5773 u63 63) u127 127)⟩,⟨⟨(R Z1044 u5 5),(R (R Z7133 u28 28) u74 74),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z4931,Z6048⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6364 u28 28),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z7761 u28 28) u40 40) u104 104) u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2619,(R (R Z5364 u43 43) u107 107)⟩,⟨⟨Z641,Z6616,Z641,Z641⟩,(R u65 Z1700 65),(R (R Z2928 u104 104) u128 128),(R (R Z5662 u63 63) u127 127)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z6896 u40 40) u74 74) u104 104),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u53 Z1885 53),Z3384,(R (R Z5802 u43 43) u107 107)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z7252 u28 28) u40 40) u104 104),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,Z2279,Z5006,(R Z6116 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6176,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1145 7),(R Z7477 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2346 u110 110),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u71 Z363 71),Z6448,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z7834 u40 40) u104 104),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,Z2669,(R (R Z5402 u63 63) u127 127)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z6684 u40 40) u104 104) u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1753,(R u121 Z2961 121),(R (R Z5708 u43 43) u107 107)⟩,⟨⟨(R u84 Z904 84),Z6985,(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R Z1974 u104 104) u110 110),Z3545,Z5855⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6248,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1203 u20 20),(R (R (R Z7592 u28 28) u40 40) u104 104),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2487,(R (R Z5259 u43 43) u107 107)⟩,⟨⟨(R u12 Z453 12),Z6512,(R u12 Z453 12),(R u12 Z453 12)⟩,(R (R Z1601 u91 91) u127 127),(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181),Z5549⟩,⟨⟨(R u71 Z748 71),(R Z6733 u74 74),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1791 u3 3) u43 43),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z5746 u63 63) u127 127)⟩,⟨⟨(R u84 Z1004 84),(R Z7073 u74 74),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u57 Z2089 57),Z3799,Z5988⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6328,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u84 Z1227 84),(R (R Z7700 u40 40) u104 104),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2576,Z5305⟩,⟨⟨(R u12 Z564 12),Z6572,(R u12 Z564 12),(R u12 Z564 12)⟩,(R (R Z1655 u94 94) u128 128),(R Z2874 u117 117),(R (R Z5608 u43 43) u107 107)⟩,⟨⟨(R Z805 u76 76),(R (R Z6834 u40 40) u104 104),(R Z805 u76 76),(R Z805 u76 76)⟩,Z1838,Z3323,Z5786⟩,⟨⟨(R Z1070 u69 69),(R (R (R Z7153 u40 40) u74 74) u104 104),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R (R Z2187 u74 74) u110 110),Z4950,Z6058⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z6382 u40 40) u104 104),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z7771 u40 40) u104 104),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2631,(R (R Z5373 u43 43) u107 107)⟩,⟨⟨(R Z649 u69 69),(R (R Z6634 u40 40) u104 104),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1712,(R u57 Z2941 57),(R (R Z5674 u43 43) u107 107)⟩,⟨⟨(R u65 Z854 65),(R (R Z6912 u40 40) u104 104),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1919 u69 69),Z3443,(R (R Z5808 u43 43) u107 107)⟩,⟨⟨Z1108,(R (R (R Z7285 u40 40) u104 104) u116 116),Z1108,Z1108⟩,(R (R Z2290 u76 76) u107 107),Z5019,(R Z6126 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6192,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1158 71),Z7503,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2427 u43 43) u63 63),Z5202⟩,⟨⟨(R Z386 u104 104),Z6460,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1487,(R (R (R Z7848 u40 40) u104 104) u116 116),Z1487,Z1487⟩,Z2677,(R (R Z5411 u63 63) u127 127)⟩,⟨⟨(R u7 Z719 7),(R Z6704 u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1757,(R u126 (R u121 Z2992 121) 126),(R (R Z5717 u43 43) u107 107)⟩,⟨⟨Z915,(R (R Z7004 u40 40) u104 104),Z915,Z915⟩,(R u7 Z1992 7),Z3610,Z5866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6268,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1209 84),(R (R (R Z7625 u40 40) u104 104) u116 116),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u57 Z2509 57),Z5270⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z6528 u116 116),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,(R (R Z1605 u91 91) u127 127),(R u126 Z2815 126),(R (R Z5565 u63 63) u127 127)⟩,⟨⟨Z758,Z6749,Z758,Z758⟩,(R Z1814 u67 67),(R Z3121 u116 116),(R (R Z5753 u43 43) u107 107)⟩,⟨⟨(R u84 Z1013 84),(R Z7083 u74 74),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u121 Z2117 121),Z3854,Z6008⟩⟩,⟨⟨⟨Z284,(R Z6342 u116 116),Z284,Z284⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z7713 u40 40) u104 104),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2596,(R (R Z5312 u63 63) u127 127)⟩,⟨⟨(R Z621 u5 5),Z6592,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u1 Z1663 1),Z2878,(R (R Z5631 u63 63) u127 127)⟩,⟨⟨(R Z810 u76 76),(R (R Z6858 u40 40) u104 104),(R Z810 u76 76),(R Z810 u76 76)⟩,Z1859,Z3357,(R (R Z5790 u43 43) u107 107)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),(R (R (R (R Z7165 u40 40) u74 74) u104 104) u116 116),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,Z2254,Z4973,Z6080⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6404,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z7790 u40 40) u104 104),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,Z2655,(R (R Z5381 u63 63) u127 127)⟩,⟨⟨Z654,(R Z6646 u116 116),Z654,Z654⟩,Z1726,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R Z5679 u43 43) u63 63) u107 107) u127 127)⟩,⟨⟨Z869,Z6937,Z869,Z869⟩,(R (R Z1923 u69 69) u117 117),Z3489,(R (R (R (R Z5815 u43 43) u63 63) u107 107) u127 127)⟩,⟨⟨(R Z1123 u94 94),(R (R Z7372 u40 40) u104 104),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2295,(R (R Z5026 u43 43) u107 107),(R Z6138 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6208,Z35,Z35⟩,⟨(R u71 Z1167 71),Z7515,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2450 u107 107) u127 127),(R (R Z5234 u63 63) u127 127)⟩,⟨⟨(R u65 Z427 65),(R (R Z6474 u40 40) u104 104),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1498 u94 94),(R Z2690 u20 20),(R (R Z5512 u43 43) u107 107)⟩,⟨⟨(R u7 Z725 7),Z6715,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1761,(R u57 Z3020 57),Z5736⟩,⟨⟨(R u84 Z947 84),(R (R Z7017 u40 40) u104 104),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u7 Z1997 7),Z3642,Z5956⟩⟩,⟨⟨⟨(R Z87 u74 74),Z6296,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1217,Z7636,Z1217,Z1217⟩,(R u57 (R u53 Z2524 53) 57),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨(R u12 Z548 12),(R Z6542 u28 28),(R u12 Z548 12),(R u12 Z548 12)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2825,(R (R Z5576 u63 63) u127 127)⟩,⟨⟨(R u12 Z775 12),Z6764,(R u12 Z775 12),(R u12 Z775 12)⟩,Z1818,(R u126 Z3197 126),(R (R Z5758 u43 43) u107 107)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z7107 u74 74),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R Z2131 u107 107),Z4924,Z6036⟩⟩,⟨⟨⟨Z292,Z6354,Z292,Z292⟩,⟨(R u121 Z1268 121),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2610 u116 116),(R (R Z5351 u63 63) u127 127)⟩,⟨⟨Z629,Z6608,Z629,Z629⟩,(R u65 Z1692 65),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R Z5642 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),(R (R Z6875 u40 40) u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1869 u104 104) u116 116),Z3375,(R (R Z5796 u43 43) u107 107)⟩,⟨⟨Z1082,Z7198,Z1082,Z1082⟩,(R u12 Z2258 12),Z4988,(R Z6102 u74 74)⟩⟩,⟨⟨⟨Z334,Z6422,Z334,Z334⟩,⟨(R u27 Z1358 27),(R (R (R Z7810 u40 40) u104 104) u116 116),(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R Z2660 u116 116),(R (R Z5385 u43 43) u107 107)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z6654 u40 40) u104 104),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,Z1740,(R u121 Z2952 121),Z5695⟩,⟨⟨(R Z887 u20 20),Z6950,(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z3500,(R (R Z5827 u63 63) u127 127)⟩,⟨⟨(R Z1128 u94 94),Z7417,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z5036,(R (R (R Z6152 u40 40) u74 74) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6168 u74 74),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1139 7),(R Z7466 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2342 u110 110),Z5044⟩,⟨⟨(R u7 Z342 7),(R Z6442 u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1433,(R (R (R Z7825 u40 40) u104 104) u116 116),Z1433,Z1433⟩,Z2665,(R (R Z5396 u63 63) u127 127)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z6674 u40 40) u104 104),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,Z1749,(R u121 Z2957 121),Z5705⟩,⟨⟨(R u84 Z901 84),Z6975,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1969,Z3519,(R (R Z5851 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6232,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1175 71),(R Z7537 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R Z5249 u43 43) u107 107)⟩,⟨⟨Z446,(R Z6496 u28 28),Z446,Z446⟩,Z1581,(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),Z5530⟩,⟨⟨(R u71 Z742 71),(R (R Z6726 u40 40) u104 104),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1787 u3 3) u43 43),Z3071,(R (R Z5742 u63 63) u127 127)⟩,⟨⟨(R u84 Z999 84),(R Z7059 u74 74),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u71 Z2022 71),Z3754,Z5970⟩⟩,⟨⟨⟨Z247,(R Z6312 u28 28),Z247,Z247⟩,⟨Z1224,(R (R Z7662 u40 40) u104 104),Z1224,Z1224⟩,(R u121 Z2548 121),(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R u12 Z557 12),(R Z6554 u28 28),(R u12 Z557 12),(R u12 Z557 12)⟩,Z1640,Z2858,(R (R Z5597 u63 63) u127 127)⟩,⟨⟨Z799,Z6794,Z799,Z799⟩,Z1828,Z3319,Z5777⟩,⟨⟨Z1051,(R (R (R Z7135 u28 28) u74 74) u116 116),Z1051,Z1051⟩,Z2164,Z4934,Z6052⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6368,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1282 u91 91),(R (R (R Z7762 u28 28) u40 40) u104 104),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2620,Z5367⟩,⟨⟨Z644,Z6620,Z644,Z644⟩,(R u65 Z1701 65),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z5663 u43 43) u107 107)⟩,⟨⟨(R u65 Z849 65),Z6903,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1898,Z3385,(R (R Z5804 u43 43) u107 107)⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z7253 u28 28),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,Z2280,(R (R Z5011 u63 63) u127 127),(R Z6118 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6180,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z7481 u40 40) u104 104) u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2401,Z5054⟩,⟨⟨(R u71 Z365 71),Z6450,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1447,(R (R (R Z7835 u40 40) u104 104) u116 116),Z1447,Z1447⟩,Z2671,Z5406⟩,⟨⟨(R u7 Z710 7),(R (R Z6686 u40 40) u104 104),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1754,(R u121 Z2962 121),Z5709⟩,⟨⟨(R u84 Z905 84),(R Z6990 u116 116),(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R Z1976 u104 104) u110 110),Z3546,(R (R Z5856 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6252,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1205 u20 20),(R Z7603 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R u12 Z456 12),(R (R Z6514 u40 40) u104 104),(R u12 Z456 12),(R u12 Z456 12)⟩,(R (R Z1602 u91 91) u127 127),(R u126 Z2809 126),(R (R Z5550 u63 63) u127 127)⟩,⟨⟨(R u71 Z749 71),(R (R Z6738 u28 28) u74 74),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1794,Z3107,Z5750⟩,⟨⟨(R u84 Z1007 84),(R Z7075 u74 74),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u57 Z2100 57),Z3800,(R Z5990 u28 28)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z6330 u40 40) u104 104),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1228,(R Z7703 u116 116),Z1228,Z1228⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z5306 u63 63) u127 127)⟩,⟨⟨Z599,Z6576,Z599,Z599⟩,(R (R Z1656 u94 94) u128 128),(R (R Z2875 u117 117) u127 127),(R (R Z5616 u63 63) u127 127)⟩,⟨⟨(R Z806 u76 76),(R (R (R Z6843 u28 28) u40 40) u104 104),(R Z806 u76 76),(R Z806 u76 76)⟩,Z1846,Z3326,(R (R Z5787 u63 63) u127 127)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R (R (R Z7158 u40 40) u74 74) u104 104),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R (R Z2188 u74 74) u110 110),(R (R Z4951 u63 63) u127 127),Z6060⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z6384 u40 40) u104 104),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z7777 u40 40) u104 104),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2632,Z5375⟩,⟨⟨(R Z651 u69 69),(R (R Z6636 u40 40) u104 104),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1718,(R u57 Z2945 57),(R (R Z5675 u43 43) u107 107)⟩,⟨⟨(R u65 Z856 65),Z6923,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1920 u69 69) u117 117),Z3446,(R (R Z5809 u43 43) u107 107)⟩,⟨⟨Z1112,Z7298,Z1112,Z1112⟩,(R (R Z2291 u76 76) u107 107),(R (R Z5020 u63 63) u127 127),(R (R Z6130 u28 28) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6196 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1161 71),Z7505,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2429,Z5206⟩,⟨⟨(R u1 Z392 1),Z6464,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1495 u94 94),Z2678,(R (R Z5416 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),Z6708,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1758,(R u126 (R u121 Z2996 121) 126),(R (R Z5723 u43 43) u107 107)⟩,⟨⟨Z917,(R Z7007 u116 116),Z917,Z917⟩,(R u7 Z1993 7),Z3613,(R (R Z5867 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6272,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1212,(R (R Z7626 u40 40) u104 104),Z1212,Z1212⟩,(R u57 (R u53 Z2512 53) 57),Z5275⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),Z6532,(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,Z1606,(R u126 Z2816 126),Z5566⟩,⟨⟨(R u12 Z770 12),(R Z6754 u28 28),(R u12 Z770 12),(R u12 Z770 12)⟩,(R (R Z1815 u67 67) u107 107),(R (R Z3123 u116 116) u128 128),(R (R Z5754 u43 43) u107 107)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z7084 u74 74),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u121 Z2119 121),Z3866,(R (R Z6010 u40 40) u104 104)⟩⟩,⟨⟨⟨Z288,(R Z6344 u116 116),Z288,Z288⟩,⟨(R u57 Z1242 57),(R (R Z7718 u40 40) u104 104),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2605,Z5334⟩,⟨⟨(R Z623 u5 5),(R Z6596 u116 116),(R Z623 u5 5),(R Z623 u5 5)⟩,(R u1 Z1666 1),Z2885,Z5632⟩,⟨⟨Z811,(R (R Z6864 u40 40) u104 104),Z811,Z811⟩,(R (R Z1865 u104 104) u116 116),Z3359,(R (R Z5793 u43 43) u107 107)⟩,⟨⟨Z1076,(R (R (R Z7166 u40 40) u74 74) u104 104),Z1076,Z1076⟩,(R u12 Z2255 12),(R (R Z4978 u63 63) u127 127),(R (R Z6082 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6408,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z7798 u40 40) u104 104),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,Z2657,(R (R Z5382 u43 43) u107 107)⟩,⟨⟨Z657,(R Z6648 u116 116),Z657,Z657⟩,Z1729,(R u121 Z2949 121),(R (R Z5686 u63 63) u127 127)⟩,⟨⟨Z881,Z6939,Z881,Z881⟩,Z1924,Z3491,(R (R (R (R Z5816 u43 43) u63 63) u107 107) u127 127)⟩,⟨⟨(R Z1124 u94 94),(R (R (R Z7390 u40 40) u104 104) u116 116),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2308,(R (R Z5027 u43 43) u107 107),(R Z6142 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6212,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1169 71),(R Z7520 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2451 u127 127),Z5239⟩,⟨⟨(R u65 Z428 65),(R (R Z6476 u40 40) u104 104),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1553,(R Z2691 u20 20),Z5513⟩,⟨⟨(R u71 Z733 71),Z6716,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1762,(R u57 (R u27 Z3022 27) 57),(R (R Z5737 u63 63) u127 127)⟩,⟨⟨(R u84 Z950 84),(R Z7038 u74 74),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u71 Z2016 71),Z3644,(R Z5958 u74 74)⟩⟩,⟨⟨⟨Z141,Z6300,Z141,Z141⟩,⟨(R u84 Z1219 84),(R Z7641 u116 116),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u121 Z2535 121),(R (R (R (R Z5284 u43 43) u63 63) u107 107) u127 127)⟩,⟨⟨(R u12 Z550 12),(R Z6544 u28 28),(R u12 Z550 12),(R u12 Z550 12)⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u53 Z2826 53),Z5578⟩,⟨⟨(R u12 Z777 12),(R (R Z6774 u40 40) u104 104),(R u12 Z777 12),(R u12 Z777 12)⟩,Z1821,(R u126 Z3204 126),(R (R Z5759 u43 43) u107 107)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z7113 u40 40) u74 74) u104 104),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2151,Z4926,Z6040⟩⟩,⟨⟨⟨Z293,Z6356,Z293,Z293⟩,⟨(R u121 Z1270 121),(R (R (R Z7749 u28 28) u40 40) u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2611,Z5352⟩,⟨⟨Z631,(R (R Z6610 u40 40) u104 104),Z631,Z631⟩,(R u65 Z1694 65),Z2908,(R (R Z5646 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z6876 u40 40) u104 104) u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1870 u104 104) u116 116),Z3376,(R (R Z5799 u43 43) u107 107)⟩,⟨⟨Z1088,Z7203,Z1088,Z1088⟩,Z2259,Z4989,(R Z6104 u74 74)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6424,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u27 Z1359 27),(R (R Z7818 u40 40) u104 104),(R u27 Z1359 27),(R u27 Z1359 27)⟩,(R Z2661 u116 116),(R (R Z5387 u43 43) u107 107)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z6656 u40 40) u104 104),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,Z1741,(R u121 Z2953 121),Z5696⟩,⟨⟨(R u84 Z891 84),Z6952,(R u84 Z891 84),(R u84 Z891 84)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3501,Z5829⟩,⟨⟨Z1129,(R (R Z7418 u40 40) u104 104),Z1129,Z1129⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z5039,(R Z6154 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6172,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1141 7),(R (R Z7469 u40 40) u104 104),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2344 u110 110),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R u71 Z361 71),(R Z6444 u116 116),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1435 84),(R (R Z7826 u40 40) u104 104),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2667,Z5397⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R (R Z6680 u40 40) u104 104),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,Z1750,(R u121 Z2958 121),(R (R Z5706 u63 63) u127 127)⟩,⟨⟨(R u84 Z902 84),(R Z6980 u116 116),(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R Z1971 u104 104) u110 110),Z3521,(R (R Z5852 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6236,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1182,(R (R Z7541 u40 40) u104 104),Z1182,Z1182⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z5256⟩,⟨⟨Z450,Z6500,Z450,Z450⟩,Z1582,(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),(R (R Z5541 u63 63) u127 127)⟩,⟨⟨(R u71 Z745 71),(R Z6731 u74 74),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1788 u3 3),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5744⟩,⟨⟨(R u84 Z1001 84),(R Z7061 u74 74),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u71 Z2023 71),Z3756,Z5972⟩⟩,⟨⟨⟨Z265,Z6316,Z265,Z265⟩,⟨(R u84 Z1225 84),(R (R (R Z7692 u28 28) u40 40) u104 104),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R Z2556 u117 117),Z5301⟩,⟨⟨(R u12 Z559 12),(R (R Z6562 u28 28) u116 116),(R u12 Z559 12),(R u12 Z559 12)⟩,Z1649,(R (R Z2872 u117 117) u127 127),Z5606⟩,⟨⟨Z800,Z6795,Z800,Z800⟩,Z1832,Z3320,(R (R Z5778 u63 63) u127 127)⟩,⟨⟨Z1054,(R (R (R Z7140 u40 40) u74 74) u104 104),Z1054,Z1054⟩,(R Z2183 u110 110),Z4935,Z6054⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6376,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1288,(R (R Z7764 u28 28) u116 116),Z1288,Z1288⟩,Z2623,Z5371⟩,⟨⟨(R Z646 u69 69),Z6628,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u65 Z1703 65),(R (R (R Z2930 u104 104) u116 116) u128 128),Z5664⟩,⟨⟨(R u65 Z851 65),Z6905,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1899,Z3386,(R (R Z5805 u43 43) u107 107)⟩,⟨⟨Z1103,(R (R Z7267 u40 40) u104 104),Z1103,Z1103⟩,Z2282,(R (R Z5012 u43 43) u107 107),(R Z6120 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6184,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1148 7),(R (R Z7482 u40 40) u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2405,(R (R Z5055 u63 63) u127 127)⟩,⟨⟨(R u71 Z366 71),Z6452,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1461,(R (R (R Z7844 u40 40) u104 104) u116 116),Z1461,Z1461⟩,Z2672,(R (R Z5407 u63 63) u127 127)⟩,⟨⟨(R u7 Z713 7),(R (R Z6688 u40 40) u104 104),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1755,(R u121 Z2963 121),Z5710⟩,⟨⟨(R u84 Z906 84),(R (R (R Z6996 u28 28) u40 40) u104 104),(R u84 Z906 84),(R u84 Z906 84)⟩,Z1977,Z3547,Z5860⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6260,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1206,(R (R Z7607 u40 40) u104 104),Z1206,Z1206⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R Z5268 u43 43) u107 107)⟩,⟨⟨Z459,(R (R Z6516 u40 40) u104 104),Z459,Z459⟩,(R Z1603 u127 127),(R u126 Z2812 126),(R (R Z5551 u43 43) u107 107)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z6743 u40 40) u74 74) u104 104),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1797,(R (R Z3118 u116 116) u128 128),(R (R Z5751 u63 63) u127 127)⟩,⟨⟨(R u84 Z1008 84),(R (R (R Z7077 u40 40) u74 74) u104 104),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u57 Z2102 57),Z3823,(R Z5992 u28 28)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z6332 u40 40) u104 104),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1232,(R (R Z7707 u40 40) u104 104),Z1232,Z1232⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z5310⟩,⟨⟨Z609,Z6580,Z609,Z609⟩,(R (R Z1658 u94 94) u128 128),(R Z2876 u127 127),(R (R Z5623 u43 43) u107 107)⟩,⟨⟨(R Z807 u76 76),(R Z6844 u28 28),(R Z807 u76 76),(R Z807 u76 76)⟩,Z1848,Z3351,(R (R Z5788 u63 63) u127 127)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R (R (R Z7163 u40 40) u74 74) u104 104),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,Z2242,Z4971,(R Z6064 u28 28)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6392,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1336 u94 94),(R (R Z7782 u40 40) u104 104),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2651,Z5376⟩,⟨⟨Z652,Z6638,Z652,Z652⟩,Z1723,(R u57 Z2946 57),(R (R Z5677 u43 43) u107 107)⟩,⟨⟨Z859,Z6925,Z859,Z859⟩,(R (R Z1921 u69 69) u117 117),Z3447,(R (R (R (R Z5810 u43 43) u63 63) u107 107) u127 127)⟩,⟨⟨Z1114,Z7300,Z1114,Z1114⟩,(R (R Z2292 u76 76) u107 107),(R (R Z5022 u43 43) u107 107),(R (R Z6132 u28 28) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6200,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1163 71),(R Z7510 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2431,Z5222⟩,⟨⟨(R u1 Z398 1),Z6468,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1496 u94 94),Z2680,(R (R Z5417 u63 63) u127 127)⟩,⟨⟨(R u7 Z722 7),(R Z6710 u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1759,(R u126 (R u121 Z2997 121) 126),(R (R (R (R Z5724 u43 43) u63 63) u107 107) u127 127)⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R Z7011 u40 40) u104 104),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u7 Z1995 7),Z3632,(R (R Z5868 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6276 u40 40) u104 104),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1213 84),(R Z7633 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u57 Z2515 57),(R (R Z5276 u63 63) u127 127)⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R Z6536 u28 28),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,Z1614,(R u126 Z2818 126),(R (R Z5571 u63 63) u127 127)⟩,⟨⟨(R u12 Z771 12),(R (R Z6759 u40 40) u104 104),(R u12 Z771 12),(R u12 Z771 12)⟩,(R (R Z1816 u67 67) u107 107),(R u126 (R u121 Z3156 121) 126),(R (R Z5755 u43 43) u107 107)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z7090 u40 40) u74 74) u104 104),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u121 Z2126 121),Z3868,(R (R Z6012 u40 40) u104 104)⟩⟩,⟨⟨⟨Z289,Z6348,Z289,Z289⟩,⟨(R u57 Z1245 57),(R (R (R Z7725 u40 40) u104 104) u116 116),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2607 u116 116),(R (R Z5339 u63 63) u127 127)⟩,⟨⟨(R Z625 u5 5),Z6598,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u1 Z1672 1),(R (R (R Z2900 u54 54) u64 64) u184 184),Z5635⟩,⟨⟨(R u1 Z814 1),(R (R Z6869 u40 40) u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1866 u104 104),Z3372,(R (R Z5794 u43 43) u107 107)⟩,⟨⟨Z1077,(R Z7192 u28 28),Z1077,Z1077⟩,Z2256,Z4983,(R (R Z6084 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6412 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u27 Z1352 27),(R (R Z7803 u40 40) u104 104),(R u27 Z1352 27),(R u27 Z1352 27)⟩,Z2658,(R (R Z5383 u43 43) u107 107)⟩,⟨⟨Z663,Z6650,Z663,Z663⟩,Z1735,(R u121 Z2950 121),(R (R Z5692 u63 63) u127 127)⟩,⟨⟨Z882,(R (R Z6941 u40 40) u104 104),Z882,Z882⟩,Z1931,Z3496,(R (R Z5822 u63 63) u127 127)⟩,⟨⟨(R Z1126 u94 94),(R (R Z7406 u40 40) u104 104),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2310,Z5034,(R Z6144 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6216 u40 40) u104 104),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1171 71),(R (R (R Z7526 u28 28) u40 40) u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2452 u107 107) u127 127),Z5240⟩,⟨⟨(R u65 Z430 65),Z6484,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u27 Z1554 27),(R Z2692 u20 20),(R (R Z5520 u63 63) u127 127)⟩,⟨⟨(R u71 Z736 71),Z6717,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1763,(R u57 (R u27 Z3033 27) 57),Z5738⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R Z7043 u28 28) u74 74),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R u71 Z2018 71),Z3645,Z5962⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z6304,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u84 Z1220 84),(R (R (R Z7647 u28 28) u40 40) u104 104),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u121 Z2541 121),Z5285⟩,⟨⟨(R u12 Z551 12),(R Z6548 u28 28),(R u12 Z551 12),(R u12 Z551 12)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u53 Z2828 53),(R (R Z5580 u63 63) u127 127)⟩,⟨⟨Z787,(R Z6783 u28 28),Z787,Z787⟩,Z1822,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R (R (R Z5760 u43 43) u63 63) u107 107) u127 127)⟩,⟨⟨Z1023,(R (R (R Z7123 u40 40) u74 74) u104 104),Z1023,Z1023⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z4928 u43 43) u107 107),Z6044⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6358,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 Z1271 121),(R (R (R Z7759 u28 28) u40 40) u104 104),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2612 u116 116),(R (R Z5354 u43 43) u107 107)⟩,⟨⟨Z632,(R (R Z6612 u40 40) u104 104),Z632,Z632⟩,(R u65 Z1695 65),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z5651 u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),(R Z6892 u74 74),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1871,Z3378,(R (R Z5800 u43 43) u107 107)⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z7204,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u12 Z2261 12),(R (R Z4990 u63 63) u127 127),(R Z6110 u74 74)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6428,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u27 Z1360 27),Z7820,(R u27 Z1360 27),(R u27 Z1360 27)⟩,(R Z2662 u116 116),(R (R Z5388 u43 43) u107 107)⟩,⟨⟨Z680,Z6664,Z680,Z680⟩,Z1743,(R u121 Z2954 121),Z5699⟩,⟨⟨(R u84 Z892 84),(R Z6957 u116 116),(R u84 Z892 84),(R u84 Z892 84)⟩,Z1956,Z3505,(R (R Z5831 u63 63) u127 127)⟩,⟨⟨(R u7 Z1132 7),(R (R Z7439 u40 40) u104 104),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z5040,(R Z6160 u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18509 ok18509)
