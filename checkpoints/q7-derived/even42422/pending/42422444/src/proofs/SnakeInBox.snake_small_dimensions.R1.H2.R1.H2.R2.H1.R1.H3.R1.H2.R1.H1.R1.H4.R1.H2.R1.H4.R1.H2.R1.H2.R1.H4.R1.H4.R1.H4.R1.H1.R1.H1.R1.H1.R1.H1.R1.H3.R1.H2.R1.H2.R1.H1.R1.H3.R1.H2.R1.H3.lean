import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s34147 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060286475) (lf 90117) (lf 90117)) (node (lf 125355869642884) (lf 116559775957036) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027448523) (lf 9150593983432754987092) (lf 14027448523) (lf 14027448523)) (node (lf 2007219) (lf 8191120063133374562326) (lf 2007219) (lf 2007219))) (node (node (lf 774704907278172292) (lf 1138746) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702695) (lf 123157516910646) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151174) (lf 1103496267982045206) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 936839987327189024) (lf 3187075) (lf 3187075))) (node (node (lf 5704425477) (lf 1008926172627337306) (lf 5704425477) (lf 5704425477)) (node (lf 12953526455) (lf 119852807929914) (lf 12953526455) (lf 12953526455)) (node (lf 69825364418639) (lf 6124985642184786214924) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244331) (lf 999900283486847014) (lf 3244331) (lf 3244331))) (node (node (lf 990895282651873428) (lf 119857237147676) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14161600707) (lf 15435874376) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012120989734) (lf 7969876222341210996748) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3408215) (lf 8191327250706466537534) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597575) (lf 85767678558219) (lf 1597575) (lf 1597575)) (node (lf 162730942447652) (lf 1026915279752052780) (lf 162730942447652) (lf 162730942447652)) (node (lf 12396644407632502259728) (lf 1035953265466703958) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800679) (lf 738675003700281370) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695889) (lf 1026926274868150283) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 1116992771199778870) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930389) (lf 1103489671851704356) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260681) (lf 936857579513495584) (lf 3260681) (lf 3260681))) (node (node (lf 10256777044239291965458) (lf 774704901707366428) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 69823350956091) (lf 1144040757645852730) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690018385) (lf 6125012663782550487052) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522869) (lf 882806693846089776) (lf 3522869) (lf 3522869))) (node (node (lf 12819095707) (lf 8265123215508996046876) (lf 12819095707) (lf 12819095707)) (node (lf 125357547602052) (lf 1117012562409111624) (lf 125357547602052) (lf 125357547602052)) (node (lf 16644882660) (lf 765693303332274196) (lf 16644882660) (lf 16644882660)) (node (lf 3514795) (lf 8191291226307494019142) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 11543863340) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 100060390441014) (lf 59926403915789) (lf 59926403915789)) (node (lf 981901281160872082) (lf 9371972933313251541088) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 206716307161176) (lf 6494019610548032061466) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 270353) (lf 704523) (lf 270353) (lf 270353)) (node (lf 20669939748) (lf 105557948629050) (lf 20669939748) (lf 20669939748)) (node (lf 121510733373595) (lf 134702523875376) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227925) (lf 7010555471708161441828) (lf 3227925) (lf 3227925))) (node (node (lf 50031738724379) (lf 9371765730346996776988) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551833759) (lf 126456722931776) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709823844560) (lf 882782497342226444) (lf 123709823844560) (lf 123709823844560)) (node (lf 3375425) (lf 882809992917844030) (lf 3375425) (lf 3375425))) (node (node (lf 1335331) (lf 100067101294636) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 139652204838996) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503584176538181550126) (lf 882806691967041556) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3342703))) (node (node (node (lf 614411) (lf 954863185889493046) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 8412580088802280210486) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307415701) (lf 1103496267310956556) (lf 119311307415701) (lf 119311307415701)) (node (lf 16376365244) (lf 7969849208440028119066) (lf 16376365244) (lf 16376365244))) (node (node (lf 5570224147) (lf 981901276328181844) (lf 5570224147) (lf 5570224147)) (node (lf 135802505339063) (lf 139646433034298) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241820701) (lf 1103500669115629636) (lf 6241820701) (lf 6241820701)) (node (lf 3178785) (lf 7674737337554715590692) (lf 3178785) (lf 3178785))) (node (node (lf 15944730714125) (lf 8265006121918684200988) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194305118384) (lf 8486484164185122619456) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930162274341) (lf 7969741114352389636108) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244363) (lf 999907981276201030) (lf 3244363) (lf 3244363))) (node (node (lf 3020202019) (lf 1035922479140782124) (lf 3020202019) (lf 3020202019)) (node (lf 12175256455500754599946) (lf 126459138850916) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1712305) (lf 747680004065984534) (lf 1712305) (lf 1712305)) (lf 3187075)))) (node (node (node (node (lf 286731) (lf 774704907143184412) (lf 286731) (lf 286731)) (node (lf 6912663591) (lf 125355869110316) (lf 6912663591) (lf 6912663591)) (node (lf 13893198023) (lf 9371972926716181774420) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 8191147084731138834454) (lf 1859795) (lf 1859795))) (node (node (lf 647185) (lf 119856096297018) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 139650191573046) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348821) (lf 1103489671180615706) (lf 53332287348821) (lf 53332287348821)) (node (lf 3252619) (lf 972874282441244704) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670547) (lf 1026943867054456843) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261814) (lf 139646433148986) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195679) (lf 7010429357724455305228) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391789) (lf 7674728331454972461094) (lf 3391789) (lf 3391789))) (node (node (lf 1302559) (lf 136349911810076) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 1008922871206674504) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577847527) (lf 8191327223218675843084) (lf 16577847527) (lf 16577847527)) (node (lf 3277145) (lf 8191246189211708604484) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335443) (lf 1026906483658555403) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 8265123224305089069100) (lf 11745468587) (lf 11745468587)) (node (lf 1728595) (lf 1144050653250650198) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 855768595756744730) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302663) (lf 116553870278667) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 8486484158687564480566) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136354476007636) (lf 1103478676869480486) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244301) (lf 999917870841004064) (lf 3244301) (lf 3244301))) (node (node (lf 819742003734659206) (lf 9150359765465805717532) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576148527) (lf 105558888218688) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287299617) (lf 7010456379322219577356) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473719) (lf 999900284157935664) (lf 3473719) (lf 3473719))) (node (node (lf 14966841503) (lf 8412724189696705167388) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 1117015860944044104) (lf 1630279) (lf 1630279)) (node (lf 15235375275) (lf 891794094777696276) (lf 15235375275) (lf 15235375275)) (lf 3457381))) (node (node (node (lf 11074183301) (lf 981879286095626284) (lf 11074183301) (lf 11074183301)) (node (lf 11068532859376786243596) (lf 981884780365168694) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48933972254741) (lf 9371981942711529554020) (lf 48933972254741) (lf 48933972254741)) (node (lf 16711884985) (lf 7453250302382673575962) (lf 16711884985) (lf 16711884985))) (node (node (lf 5436088337) (lf 15033171979) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 1008911876090232890) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1103503966308384816) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 7969786163542802956324) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 954848888547131420) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019871287591070) (lf 8043735284817523802176) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6913024035) (lf 6125057699778824273932) (lf 6913024035) (lf 6913024035)) (node (lf 3522881) (lf 972881985465417790) (lf 3522881) (lf 3522881))) (node (node (lf 6644097059) (lf 8412535047308448284716) (lf 6644097059) (lf 6644097059)) (node (lf 44535120453701) (lf 15435874390) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958063) (lf 7305793440084505690132) (lf 1958063) (lf 1958063)) (lf 3424627))) (node (node (node (lf 1663115) (lf 981884783653765174) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 12214403126) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 134700106776596) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902529086) (lf 7969885237237047148570) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14161191059) (lf 1117009263874179083) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 15033172026) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305045) (lf 1103500669249847366) (lf 15101305045) (lf 15101305045)) (node (lf 3293473) (lf 8191327236412815376420) (lf 3293473) (lf 3293473))) (node (node (lf 10478164982626875817996) (lf 9371810766343270563868) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115490054320) (lf 8486511185782886891584) (lf 106115490054320) (lf 106115490054320)) (node (lf 13134568224772871192612) (lf 7453250294686092181516) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211601) (lf 999913478834339920) (lf 3211601) (lf 3211601))) (node (node (lf 303109) (lf 8265006130714777223212) (lf 303109) (lf 303109)) (node (lf 981897982089117834) (lf 139653412798566) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974931) (lf 999881586956828694) (lf 974931) (lf 974931)) (lf 3416479)))) (node (node (node (node (lf 9518817198302440800260) (lf 864776894657298443) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1035923583015338118) (lf 954857684774584364) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714439) (lf 1026940568519524438) (lf 16040714439) (lf 16040714439)) (node (lf 2040053) (lf 7969849206241004863510) (lf 2040053) (lf 2040053))) (node (node (lf 385055) (lf 139646432919563) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 8412670160794827784246) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769431) (lf 134701985955872) (lf 66526963769431) (lf 66526963769431)) (node (lf 3350935) (lf 122058139484192) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670533) (lf 1117015861950873696) (lf 117108525670533) (lf 117108525670533)) (node (lf 11585104751532957843482) (lf 1117012562409111610) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202699612319) (lf 7674512144379207122956) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522861) (lf 7969885243834116915238) (lf 3522861) (lf 3522861))) (node (node (lf 6375612447) (lf 8412670146501176623132) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 1144030862041055304) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781927) (lf 828747003763834900) (lf 16577781927) (lf 16577781927)) (node (lf 3490139) (lf 7969930296323065118788) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 1144000075715018763) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 8486511174787770613804) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 8486529214475047567450) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 972862187813208090) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695903) (lf 125353386082376) (lf 1695903) (lf 1695903)) (node (lf 417827) (lf 8486511180285328752694) (lf 417827) (lf 417827)) (node (lf 104576584825608357357961242) (lf 1103490771497566246) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162383) (lf 7010510435711887654948) (lf 3162383) (lf 3162383))) (node (node (lf 14564139157) (lf 100066027552796) (lf 14564139157) (lf 14564139157)) (node (lf 96111964126363120197550110) (lf 1035933474257174592) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025212121) (lf 7674539165976971395084) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440955) (lf 7674728336952530599984) (lf 3440955) (lf 3440955))) (node (node (lf 53328528777233) (lf 8486529180390187106332) (lf 53328528777233) (lf 53328528777233)) (node (lf 56630687899719) (lf 1144040757645852744) (lf 56630687899719) (lf 56630687899719)) (node (lf 15168258218) (lf 7305649324896429572116) (lf 15168258218) (lf 15168258218)) (lf 3424615))) (node (node (node (lf 1368199) (lf 1026915279751708683) (lf 1368199) (lf 1368199)) (node (lf 103915460059301) (lf 1116992771199549494) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544200348022960848916) (lf 1103466580496564236) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007675) (lf 8781442897289941483546) (lf 1007675) (lf 1007675))) (node (node (lf 14027202705) (lf 16644104312) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 589882) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990912328639266970) (lf 134704134553680) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195163) (lf 909828290805055524) (lf 3195163) (lf 3195163))) (node (node (lf 711654513434574986) (lf 1026906483658801180) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35738356162593) (lf 9371900858127027437632) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 7010501415318493364236) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 909834889216999492) (lf 3211591) (lf 3211591))) (node (node (lf 15235063971) (lf 864785690750566444) (lf 15235063971) (lf 15235063971)) (node (lf 5436416071) (lf 125358956118106) (lf 5436416071) (lf 5436416071)) (node (lf 17114718439) (lf 7674737328758622568468) (lf 17114718439) (lf 17114718439)) (lf 3252619))) (node (node (node (lf 9887652990688889487364) (lf 1026920777309929483) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449485359) (lf 1008906378532159542) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 1103490770289606676) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204310388927) (lf 101166075904032) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013756563) (lf 123154362794070) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 17046683706) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 1103512764146368586) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 7674638259462424887334) (lf 3227943) (lf 3227943))) (node (node (lf 103914386186389) (lf 981870486714122268) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033746499) (lf 9150620994035402981440) (lf 5033746499) (lf 5033746499)) (node (lf 15369543845) (lf 7969786150348663422988) (lf 15369543845) (lf 15369543845)) (node (lf 3342673) (lf 7305793463174249873470) (lf 3342673) (lf 3342673))) (node (node (lf 6778298373) (lf 11543314476) (lf 6778298373) (lf 6778298373)) (node (lf 6376005711) (lf 1026937269984608340) (lf 6376005711) (lf 6376005711)) (node (lf 1007667) (lf 7305649325995941199894) (lf 1007667) (lf 1007667)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 954848891969896476) (lf 1335429) (lf 1335429)) (node (lf 3288653861) (lf 8486457131592242069548) (lf 3288653861) (lf 3288653861)) (node (lf 53331750363153) (lf 1026943867054456918) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523817079) (lf 8781532967083465801750) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187979) (lf 954868679756480523) (lf 1187979) (lf 1187979)) (node (lf 4362477613) (lf 981884780365398070) (lf 4362477613) (lf 4362477613)) (node (lf 66526426865737) (lf 134704133701664) (lf 66526426865737) (lf 66526426865737)) (node (lf 3383707) (lf 891820483057057824) (lf 3383707) (lf 3383707))) (node (node (lf 47832446984211) (lf 1035953267681312868) (lf 47832446984211) (lf 47832446984211)) (node (lf 12684992669) (lf 1117015860944044090) (lf 12684992669) (lf 12684992669)) (node (lf 9371954918371161129118) (lf 7231799293808627335180) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391797) (lf 972878685991010346) (lf 3391797) (lf 3391797))) (node (node (lf 4228112407) (lf 981870486714236956) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 136347495612488) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892581) (lf 7674539170375017906196) (lf 1892581) (lf 1892581)) (node (lf 3375457) (lf 8781623064364780814404) (lf 3375457) (lf 3375457)))) (node (node (node (lf 565253) (lf 864785690750451723) (lf 565253) (lf 565253)) (node (lf 59926403964965) (lf 9150611975841031946284) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295916739) (lf 9371981937213971415130) (lf 14295916739) (lf 14295916739)) (node (lf 1144050661371723958) (lf 6272640667264605274138) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 139277) (lf 139646433034251) (lf 139277) (lf 139277)) (node (lf 3959840787) (lf 9371972910223507357750) (lf 3959840787) (lf 3959840787)) (node (lf 122610379350227) (lf 1103503965637296166) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293455) (lf 7969741127546529169444) (lf 3293455) (lf 3293455))) (node (node (lf 118759605059732) (lf 8264961085922410414108) (lf 118759605059732) (lf 118759605059732)) (node (lf 140200686117047) (lf 12885606464) (lf 140200686117047) (lf 140200686117047)) (node (lf 1013431976714764496) (lf 747674506507845644) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162431) (lf 7969885249331675054128) (lf 3162431) (lf 3162431))) (node (node (lf 10625756950164884652048) (lf 9372062967922403770396) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027736546106405347394) (lf 123159530176596) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 69826438291535) (lf 7305658332095684329492) (lf 69826438291535) (lf 69826438291535)) (lf 3244399))) (node (node (node (lf 1138699) (lf 864791188308672523) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 7822284278442500816950) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330785941) (lf 134702523580428) (lf 121510330785941) (lf 121510330785941)) (node (lf 208915397443676) (lf 909828290133966874) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1812111379) (lf 116557292945492) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 123151745351738) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869909) (lf 1103500668712976446) (lf 6241869909) (lf 6241869909)) (node (lf 3375389) (lf 1071957877390688292) (lf 3375389) (lf 3375389))) (node (node (lf 981871590588432522) (lf 864776895194464284) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691421881) (lf 1116998268757917760) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859747) (lf 828753600296828940) (lf 1859747) (lf 1859747)) (node (lf 3424585) (lf 1071964475802632260) (lf 3424585) (lf 3424585))) (node (node (lf 12013887651) (lf 94563771826220) (lf 12013887651) (lf 12013887651)) (node (lf 5973352521) (lf 125359358771296) (lf 5973352521) (lf 5973352521)) (node (lf 140203773452463) (lf 693636808134836246) (lf 140203773452463) (lf 140203773452463)) (lf 3449251))) (node (node (node (lf 6346382602072256233604) (lf 9060286522) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 1144014369366540342) (lf 4228243495) (lf 4228243495)) (node (lf 52232641470535) (lf 1103478675795738646) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204243271870) (lf 101166210138144) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1946329107) (lf 126452897726550) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 1026937269984591930) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701911) (lf 5534689831825006821388) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457321) (lf 891813892429758502) (lf 3457321) (lf 3457321))) (node (node (lf 103914386137229) (lf 1116978477548503068) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624713411) (lf 704584) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 999900281742016524) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 7969885257028256448574) (lf 3473749) (lf 3473749))) (node (node (lf 125355869642914) (lf 1026915279751938092) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731147) (lf 8486484175180238897236) (lf 7449731147) (lf 7449731147)) (node (lf 13651140118577370775602) (lf 7305658333195195957270) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 1105931) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 11543429164) (lf 1368103) (lf 1368103)) (node (lf 14027448519) (lf 9371954912317672259668) (lf 14027448519) (lf 14027448519)) (node (lf 2023651) (lf 7231916392896497319958) (lf 2023651) (lf 2023651))) (node (node (lf 139275) (lf 116553870163979) (lf 139275) (lf 139275)) (node (lf 12819243183) (lf 125356540198966) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151126) (lf 1103500666028621846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 101166881308704) (lf 3195139) (lf 3195139))) (node (node (lf 10182981046450943836164) (lf 1117012563684425818) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184567) (lf 123151745466426) (lf 136902151184567) (lf 136902151184567)) (node (lf 105785658228184424664121374) (lf 6272559594774731063308) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260715) (lf 1071957877524906022) (lf 3260715) (lf 3260715))) (node (node (lf 990895282651873420) (lf 123155772080156) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15235342531) (lf 16643981384) (lf 15235342531) (lf 15235342531)) (node (lf 16040911075) (lf 7674737324360576057356) (lf 16040911075) (lf 16040911075)) (node (lf 3424599) (lf 7453376426261984362564) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1204363) (lf 981870486713761803) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 1035922479141011500) (lf 1400875) (lf 1400875)) (node (lf 15101206735) (lf 1144039658134208598) (lf 15101206735) (lf 15101206735)) (node (lf 8523800663) (lf 747682203089240090) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302667) (lf 1144019866924613643) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 1144014369366655030) (lf 12953460909) (lf 12953460909)) (node (lf 15101272277) (lf 1103490771363348516) (lf 15101272277) (lf 15101272277)) (node (lf 3326217) (lf 972886377069330464) (lf 3326217) (lf 3326217))) (node (node (lf 10671546515) (lf 94568469331996) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956087) (lf 1144050653250650170) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018337) (lf 6272586616372495335436) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359031) (lf 891813893100847152) (lf 3359031) (lf 3359031))) (node (node (lf 14966579355) (lf 8412697168098940895260) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276495052932) (lf 1144034160575987784) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040878283) (lf 101165002129428) (lf 16040878283) (lf 16040878283)) (node (lf 3539297) (lf 8191327255104513048646) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10000375941) (lf 954857684640038923) (lf 10000375941) (lf 10000375941)) (node (lf 11068262641749675245580) (lf 12214288438) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1744981) (lf 9150621011627589025888) (lf 1744981) (lf 1744981)) (node (lf 25233924184) (lf 828755800259641370) (lf 25233924184) (lf 25233924184))) (node (node (lf 401425) (lf 1138774) (lf 401425) (lf 401425)) (node (lf 20669939732) (lf 12885426234) (lf 20669939732) (lf 20669939732)) (node (lf 122610245066955) (lf 1103489672657010736) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 7231916400593078714404) (lf 3162391) (lf 3162391))) (node (node (lf 50031738740763) (lf 864776894657544220) (lf 50031738740763) (lf 50031738740763)) (node (lf 864796144030826654) (lf 136352327729216) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859683) (lf 891789696731185164) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 891817192172601406) (lf 3408193) (lf 3408193))) (node (node (lf 2885984291) (lf 7822239236948668891180) (lf 2885984291) (lf 2885984291)) (node (lf 126457193447558) (lf 14630469718) (lf 126457193447558) (lf 126457193447558)) (node (lf 1958119) (lf 891813891221798932) (lf 1958119) (lf 1958119)) (lf 3482023))) (node (node (node (lf 1155211) (lf 100064618528822) (lf 1155211) (lf 1155211)) (node (lf 846773498580123788) (lf 8486367065097252634678) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121510330671253) (lf 1103500665357533196) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089087) (lf 8191210137324945391642) (lf 2089087) (lf 2089087))) (node (node (lf 10134659219) (lf 1008922874092453972) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 14227767354) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 1103503967650562116) (lf 15101305051) (lf 15101305051)) (node (lf 3211553) (lf 7969885242734605287460) (lf 3211553) (lf 3211553))) (node (node (lf 51129237069845) (lf 8412580074508629049372) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115624304824) (lf 9150566950839874437184) (lf 106115624304824) (lf 106115624304824)) (node (lf 1603340847750594628) (lf 828755799320117260) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3293515) (lf 1071965575314260038) (lf 3293515) (lf 3293515))) (node (node (lf 6778298403) (lf 1116987273641410604) (lf 6778298403) (lf 6778298403)) (node (lf 13893198019) (lf 136354743648356) (lf 13893198019) (lf 13893198019)) (node (lf 15973613744) (lf 792716001010778134) (lf 15973613744) (lf 15973613744)) (lf 3219847)))) (node (node (node (node (lf 548875) (lf 819740897712504843) (lf 548875) (lf 548875)) (node (lf 10847144912193109418018) (lf 126455380754476) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14966972619) (lf 9371981933915436531796) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 891813891356016662) (lf 1859763) (lf 1859763))) (node (node (lf 253963) (lf 123151745237003) (lf 253963) (lf 253963)) (node (lf 16040452267) (lf 954863182332723254) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603593) (lf 1103500666297057306) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260675) (lf 107764488110112) (lf 3260675) (lf 3260675))) (node (node (lf 10537312389) (lf 1026943869671735392) (lf 10537312389) (lf 10537312389)) (node (lf 34638576050203) (lf 1008926169741606970) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862863) (lf 7231790286609372577804) (lf 140202833862863) (lf 140202833862863)) (node (lf 3440941) (lf 7969876236634862157862) (lf 3440941) (lf 3440941))) (node (node (lf 2214846491) (lf 139648446742556) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1026937269984591944) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 6051225691885624573972) (lf 16040911047) (lf 16040911047)) (node (lf 3359067) (lf 8781541999571487998020) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597587) (lf 1035913685262712860) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 8412697176895033917484) (lf 11611234467) (lf 11611234467)) (node (lf 5839167571) (lf 8412724223781565628506) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 882790193923620890) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433735) (lf 9060401224) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 9150566945342316298294) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 134702523793446) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 6272640672762163413028) (lf 3260685) (lf 3260685))) (node (node (lf 12416376981) (lf 9371720694350722990108) (lf 12416376981) (lf 12416376981)) (node (lf 69823216705591) (lf 981890277923422272) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 7231817308207136849932) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522871) (lf 1071957878195994672) (lf 3522871) (lf 3522871))) (node (node (lf 999903581552459926) (lf 8486511165991677591580) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 47833655337027) (lf 1144037459110920264) (lf 47833655337027) (lf 47833655337027)) (node (lf 15973761226) (lf 936830091722489876) (lf 15973761226) (lf 15973761226)) (lf 3506533))) (node (node (node (lf 13221666949) (lf 1008900883591462956) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 1008906378532044854) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132995510293) (lf 9372063008604333998182) (lf 51132995510293) (lf 51132995510293)) (node (lf 1121531563521802424) (lf 7674611231267590848538) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5436219409) (lf 15033524320) (lf 5436219409) (lf 5436219409)) (node (lf 30239992635415) (lf 1026926274868150330) (lf 30239992635415) (lf 30239992635415)) (node (lf 999920078253867210) (lf 1103512762401538096) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293463) (lf 855785095276511268) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 85767678803996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9371810785588483047582) (lf 8265096213702441074752) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15504023779) (lf 6272631652368769122316) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 999903583229689918) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 8486322023603420708908) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 16643981398) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114718439) (lf 7674728321559367811092) (lf 17114718439) (lf 17114718439)) (lf 3473779))) (node (node (node (lf 1155085) (lf 1008906381149601846) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 954863182198407222) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 1103472078591655956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902398014) (lf 747687700647411744) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403111059) (lf 1144030862041055243) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 15301640250) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101304989) (lf 1103503967784779846) (lf 15101304989) (lf 15101304989)) (node (lf 3326241) (lf 828755801064947750) (lf 3326241) (lf 3326241))) (node (node (lf 10478164980977407000588) (lf 10469572636) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 9150593972437638709312) (lf 1597507) (lf 1597507)) (node (lf 1603340847750348836) (lf 8191120057635816423436) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3244369) (lf 999917876880851032) (lf 3244369) (lf 3244369))) (node (node (lf 827429) (lf 8412580083304722071596) (lf 827429) (lf 827429)) (node (lf 1695823) (lf 139654620758136) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 6125057705276382412822) (lf 974899) (lf 974899)) (lf 3441021)))) (node (node (node (node (lf 1106053) (lf 10470088732) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 8043735273822407524396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040845519) (lf 1035947767908483158) (lf 16040845519) (lf 16040845519)) (node (lf 2007269) (lf 8191210135125922136086) (lf 2007269) (lf 2007269))) (node (node (lf 647199) (lf 105562176553024) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 8486457137089800208438) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 16443179040) (lf 66526426882121) (lf 66526426882121)) (node (lf 3449251) (lf 936853181466918944) (lf 3449251) (lf 3449251))) (node (node (lf 954848892909928580) (lf 1117015860944044043) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104749883086422042) (lf 1144034160575987770) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1144037465621479630) (lf 7969660049559096819724) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3260721) (lf 8191246172719034187814) (lf 3260721) (lf 3260721))) (node (node (lf 2080595991) (lf 8486457122796149047324) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021381) (lf 119852807929928) (lf 55531042021381) (lf 55531042021381)) (node (lf 15503777959) (lf 7010456383720266088468) (lf 15503777959) (lf 15503777959)) (node (lf 3539291) (lf 8191291225207982391364) (lf 3539291) (lf 3539291)))) (node (node (node (lf 106501) (lf 1144000076588236828) (lf 106501) (lf 106501)) (node (lf 26941055131685) (lf 9150593961442522431532) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151171) (lf 9150612001129799385178) (lf 5839151171) (lf 5839151171)) (node (lf 17114783975) (lf 999883785980084250) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695919) (lf 126452897726536) (lf 1695919) (lf 1695919)) (node (lf 417811) (lf 9150593966940080570422) (lf 417811) (lf 417811)) (node (lf 104576584825608357357895706) (lf 1103492970520854566) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211535) (lf 7231871364596804927524) (lf 3211535) (lf 3211535))) (node (node (lf 12349259924) (lf 7822239228152575868956) (lf 12349259924) (lf 12349259924)) (node (lf 96114251522628260181950494) (lf 1116998268757803072) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025212113) (lf 7969687071156861091852) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473723) (lf 7969876242132420296752) (lf 3473723) (lf 3473723))) (node (node (lf 53330676293661) (lf 9371972895929856196636) (lf 53330676293661) (lf 53330676293661)) (node (lf 47834057990211) (lf 1144050653250650184) (lf 47834057990211) (lf 47834057990211)) (node (lf 130857051963562) (lf 7674584206371291693076) (lf 130857051963562) (lf 130857051963562)) (lf 3457383))) (node (node (node (lf 1630343) (lf 1116987273641295883) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 1144014369366425654) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544200349672429617172) (lf 134699569905676) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1007725) (lf 855785094605422618) (lf 1007725) (lf 1007725))) (node (node (lf 114361021636748) (lf 16643981323) (lf 114361021636748) (lf 114361021636748)) (node (lf 11437512784544503578646) (lf 116553870278714) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999919527894007962) (lf 134704671424600) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244315) (lf 936849888569327652) (lf 3244315) (lf 3244315))) (node (node (lf 8043492070650799079562) (lf 1035913683047759900) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028272) (lf 981890277923536960) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892579) (lf 7305649320498383061004) (lf 1892579) (lf 1892579)) (node (lf 3227975) (lf 936856486981271620) (lf 3227975) (lf 3227975))) (node (node (lf 11476983971) (lf 94562832302124) (lf 11476983971) (lf 11476983971)) (node (lf 5973286983) (lf 126458467762266) (lf 5973286983) (lf 5973286983)) (node (lf 16040911055) (lf 7969885233938512265236) (lf 16040911055) (lf 16040911055)) (lf 3375481))) (node (node (node (lf 9887652997286160605194) (lf 1026920779927552054) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3154468903) (lf 1026920777310076982) (lf 3154468903) (lf 3154468903)) (node (lf 65427317923927) (lf 1103496267847827476) (lf 65427317923927) (lf 65427317923927)) (node (lf 140204310257855) (lf 891802890870751264) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14161240211) (lf 123151745466379) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 116554004594746) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034775) (lf 1103500669920936016) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 7969786164642314584102) (lf 3260711) (lf 3260711))) (node (node (lf 121506572230805) (lf 1008892084880998428) (lf 121506572230805) (lf 121506572230805)) (node (lf 5570617411) (lf 9371981922920320254016) (lf 5570617411) (lf 5570617411)) (node (lf 1099004218327990436) (lf 855785093665898508) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375445) (lf 7674728344649111994430) (lf 3375445) (lf 3375445))) (node (node (lf 125905692565667) (lf 954857684640268332) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747535) (lf 1117009263874195540) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 7674584207470803320854) (lf 811091) (lf 811091)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 954848888546885643) (lf 1597573) (lf 1597573)) (node (lf 319525) (lf 9150539918246993887276) (lf 319525) (lf 319525)) (node (lf 12396644407632502259728) (lf 1035951066443415638) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 7674737329858134196246) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187975) (lf 105558888153099) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 1008906378532274230) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769417) (lf 1103478676735262756) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 936856480001851424) (lf 3178761) (lf 3178761))) (node (node (lf 1252030385236402194) (lf 1117018059967332363) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 105565801250972) (lf 1144037459110920250) (lf 105565801250972) (lf 105565801250972)) (node (lf 1144037465621381278) (lf 7305586270103599759372) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3424565) (lf 999900283755282474) (lf 3424565) (lf 3424565))) (node (node (lf 6375596055) (lf 1008892084881113116) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182341) (lf 139646433149000) (lf 125908377182341) (lf 125908377182341)) (node (lf 16711999717) (lf 7969687075554907602964) (lf 16711999717) (lf 16711999717)) (node (lf 3408225) (lf 7674755370644922777670) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 94567060275244) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 9371972904725949218860) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 9372063002007264231514) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 828753601236353050) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 14227767307) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 9150620988537844842550) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350219) (lf 1103512761730449446) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326223) (lf 8191102056431446442020) (lf 3326223) (lf 3326223))) (node (node (lf 14497022102) (lf 8412535038512355262492) (lf 14497022102) (lf 14497022102)) (node (lf 140200686117039) (lf 119859653066816) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709958095064) (lf 765688905285763084) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277119) (lf 8191246178216592326704) (lf 3277119) (lf 3277119))) (node (node (lf 10625756967207516225564) (lf 819749694074175532) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12027736550504854519879) (lf 125358553464916) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 69826438291503) (lf 7674593213570546450452) (lf 69826438291503) (lf 69826438291503)) (lf 3260783))) (node (node (node (lf 106507) (lf 100064618414134) (lf 106507) (lf 106507)) (node (lf 103915728511117) (lf 864791189785149494) (lf 103915728511117) (lf 103915728511117)) (node (lf 117112149942421) (lf 1103490769752735756) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 936849887898239002) (lf 2007261) (lf 2007261))) (node (node (lf 3422724115) (lf 116554004594699) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 125351037042746) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241869853) (lf 1103490773510832196) (lf 6241869853) (lf 6241869853)) (node (lf 3440925) (lf 7305766427282834440228) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 105563585773596) (lf 1286173) (lf 1286173)) (node (lf 106115691421873) (lf 1144019866924793920) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876069) (lf 7231871351402665394188) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 909835988728627270) (lf 3457353) (lf 3457353))) (node (node (lf 15235113123) (lf 981879282807029804) (lf 15235113123) (lf 15235113123)) (node (lf 12101460473106039095364) (lf 126458870415456) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1958097) (lf 6272586621870053474326) (lf 1958097) (lf 1958097)) (lf 3473785))) (node (node (node (lf 702640716170477700) (lf 4832313355) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449468967) (lf 116560447045686) (lf 7449468967) (lf 7449468967)) (node (lf 52232641470487) (lf 134702523662358) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204243140798) (lf 855775192826560544) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5704425491) (lf 136348502523990) (lf 5704425491) (lf 5704425491)) (node (lf 9076626847213796245654) (lf 1035944469373550650) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690001951) (lf 5682263784414951669772) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522857) (lf 909828290939273254) (lf 3522857) (lf 3522857))) (node (node (lf 121506572181645) (lf 1144000075715379228) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161584323) (lf 14630469704) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219142) (lf 7453340366678639755276) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490133) (lf 8191246185913173721150) (lf 3490133) (lf 3490133))) (node (node (lf 1026915284114751620) (lf 1035922479140896812) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989319) (lf 9150566961834990714964) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 7674593214670058078230) (lf 2023669) (lf 2023669)) (lf 3506559))))) (node (node (node (node (node (lf 548869) (lf 123154362793995) (lf 548869) (lf 548869)) (node (lf 3691307043) (lf 119858310889516) (lf 3691307043) (lf 3691307043)) (node (lf 14966989007) (lf 8486529211176512684116) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 7305703369191469744150) (lf 2023635) (lf 2023635))) (node (node (lf 253969) (lf 5771837451) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 126456051843126) (lf 16040468655) (lf 16040468655)) (node (lf 103367511405016791359471638) (lf 1103472078994309146) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3219847) (lf 882802288551657504) (lf 3219847) (lf 3219847))) (node (node (lf 10537312403) (lf 1144034160575987723) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 125351037157434) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195727) (lf 6493920523659648335884) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309867) (lf 7969849215037097885734) (lf 3309867) (lf 3309867))) (node (node (lf 8117414155484147122316) (lf 125354795368476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161633475) (lf 17046683720) (lf 14161633475) (lf 14161633475)) (node (lf 15504007367) (lf 7969885229540465754124) (lf 15504007367) (lf 15504007367)) (node (lf 3490135) (lf 7674737355146901635140) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335435) (lf 1008892087498440732) (lf 1335435) (lf 1335435)) (node (lf 10994466657705893576714) (lf 1116987273641639980) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15101206673) (lf 1117019159478976598) (lf 15101206673) (lf 15101206673)) (node (lf 8523800631) (lf 765696601867157530) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433739) (lf 1105992) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 8265123229802647207990) (lf 11879686289) (lf 11879686289)) (node (lf 16711885013) (lf 1103496268921569316) (lf 16711885013) (lf 16711885013)) (node (lf 3178765) (lf 999907975236206624) (lf 3178765) (lf 3178765))) (node (node (lf 12282159251) (lf 8264916049926136627228) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956079) (lf 12885491776) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332689952801) (lf 6493947545257412608012) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 936849889374634032) (lf 3408183) (lf 3408183))) (node (node (lf 12819095703) (lf 8486484144393913319452) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276495052932) (lf 1026943867054456904) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040878251) (lf 855765297221861396) (lf 16040878251) (lf 16040878251)) (node (lf 3391845) (lf 8191291228506517274698) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074117765) (lf 94563771711499) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786292772) (lf 954863182198292534) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132995624981) (lf 9371981940512506298464) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130777) (lf 7010528444612839030810) (lf 16712130777) (lf 16712130777))) (node (node (lf 663569) (lf 14630469643) (lf 663569) (lf 663569)) (node (lf 169328146415636) (lf 954868679756480570) (lf 169328146415636) (lf 169328146415636)) (node (lf 122610245066907) (lf 1103490772168654896) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 7305703376888051138596) (lf 3211543) (lf 3211543))) (node (node (lf 50031738707987) (lf 85766739279900) (lf 50031738707987) (lf 50031738707987)) (node (lf 1144019871287656622) (lf 139650862661696) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6913040483) (lf 936825693675978764) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 909831590682116158) (lf 3440961) (lf 3440961))) (node (node (lf 2886000675) (lf 819749695953223724) (lf 2886000675) (lf 2886000675)) (node (lf 126457663250566) (lf 15033172054) (lf 126457663250566) (lf 126457663250566)) (node (lf 2089199) (lf 936849887495585812) (lf 2089199) (lf 2089199)) (lf 3359091))) (node (node (node (lf 1269899) (lf 100064886964278) (lf 1269899) (lf 1269899)) (node (lf 846771849111306380) (lf 9150449851752004452406) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834406084) (lf 1103503963892465676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826438225983) (lf 7674728324857902694426) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403094675) (lf 1026937269984591883) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 704570) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853205) (lf 1103512763743715396) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 8191246171619522560036) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 8486367050803601473564) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624304816) (lf 9371927879724791709760) (lf 106115624304816) (lf 106115624304816)) (node (lf 1603340847750594596) (lf 7010528436916257636364) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3342667) (lf 936859785516154954) (lf 3342667) (lf 3342667))) (node (node (lf 368677) (lf 1144008871808286764) (lf 368677) (lf 368677)) (node (lf 14698537163) (lf 139653278580836) (lf 14698537163) (lf 14698537163)) (node (lf 1007735) (lf 855766396733489174) (lf 1007735) (lf 1007735)) (lf 3375485)))) (node (node (node (node (lf 286739) (lf 819740903416971292) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 136350985551916) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 9372062998708729348180) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 999900282413105174) (lf 1728691) (lf 1728691))) (node (node (lf 385035) (lf 125351036928011) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 8043735279319965663286) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882133) (lf 134701180551200) (lf 66526426882133) (lf 66526426882133)) (node (lf 3285391) (lf 108863999754272) (lf 3285391) (lf 3285391))) (node (node (lf 14295474325) (lf 1035951068658057312) (lf 14295474325) (lf 14295474325)) (node (lf 11585104751532957909034) (lf 1026940568519524410) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202833862815) (lf 7305577262904345001996) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457325) (lf 8191237165519779430438) (lf 3457325) (lf 3457325))) (node (node (lf 2214846487) (lf 954848888681562140) (lf 2214846487) (lf 2214846487)) (node (lf 46734143692867) (lf 1035944469373550664) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040911015) (lf 6125012668180596998164) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 7674755369545411149892) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597603) (lf 1116978478555529244) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 9371927868729675431980) (lf 11745452195) (lf 11745452195)) (node (lf 6107603027) (lf 8486511200076538052698) (lf 6107603027) (lf 6107603027)) (node (lf 17114800375) (lf 891797393312579610) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695879) (lf 123154362794056) (lf 1695879) (lf 1695879)) (node (lf 450611) (lf 9371927874227233570870) (lf 450611) (lf 450611)) (node (lf 52232909840411) (lf 101166210834470) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 6494001601647080685604) (lf 3293453) (lf 3293453))) (node (node (lf 14563860629) (lf 819740897981153308) (lf 14563860629) (lf 14563860629)) (node (lf 69823216705583) (lf 1008911876090298432) (lf 69823216705583) (lf 69823216705583)) (node (lf 12986944728738600517664) (lf 7305604284502109274124) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3359035) (lf 7969849220534656024624) (lf 3359035) (lf 3359035))) (node (node (lf 35736342749213) (lf 9150593952646429409308) (lf 35736342749213) (lf 35736342749213)) (node (lf 56629748359235) (lf 1035953265466703944) (lf 56629748359235) (lf 56629748359235)) (node (lf 15973761194) (lf 972858889278324756) (lf 15973761194) (lf 15973761194)) (lf 3539301))) (node (node (node (lf 13221798021) (lf 1008900880973791243) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511147) (lf 1026920777309962294) (lf 103915728511147) (lf 103915728511147)) (node (lf 12544200349672429731908) (lf 1103463281961631756) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1040507) (lf 8191120065332397817882) (lf 1040507) (lf 1040507))) (node (node (lf 11879456909) (lf 15301959780) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 1035933474257109050) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867162) (lf 134703329247300) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326231) (lf 882806693040783396) (lf 3326231) (lf 3326231))) (node (node (lf 120407194837147) (lf 981870486714007580) (lf 120407194837147) (lf 120407194837147)) (node (lf 1144019320927797406) (lf 8486457142587358347328) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1876195) (lf 6493992581253686394892) (lf 1876195) (lf 1876195)) (node (lf 3195205) (lf 1071961177267748926) (lf 3195205) (lf 3195205))) (node (node (lf 11476967587) (lf 9150404810258172526636) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 17046683734) (lf 4899528773) (lf 4899528773)) (node (lf 17114718415) (lf 7969876226739257507860) (lf 17114718415) (lf 17114718415)) (lf 3506547))) (node (node (node (lf 80999653353768227677749252) (lf 1008906378532012043) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 100061330079798) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 1103473178103300116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093884496544365527102) (lf 765702099425329184) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013723795) (lf 119855827861590) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 15435874362) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803997) (lf 1103512763877933126) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 828759099599880230) (lf 3162407) (lf 3162407))) (node (node (lf 10478164982626875768844) (lf 954848888547246108) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4765294659) (lf 9371954901322555981888) (lf 4765294659) (lf 4765294659)) (node (lf 15369789637) (lf 7231916387398939181068) (lf 15369789637) (lf 15369789637)) (node (lf 3260753) (lf 1071975470918910040) (lf 3260753) (lf 3260753))) (node (node (lf 3020201989) (lf 9150449846254446313516) (lf 3020201989) (lf 3020201989)) (node (lf 5436465227) (lf 981901273039814740) (lf 5436465227) (lf 5436465227)) (node (lf 1007715) (lf 6272631657866327261206) (lf 1007715) (lf 1007715)) (lf 3473789)))) (node (node (node (node (lf 1138821) (lf 10469212171) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 8265096202707324796972) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1712209) (lf 1117012562409111638) (lf 1712209) (lf 1712209)) (node (lf 2007253) (lf 7305793441184017317910) (lf 2007253) (lf 2007253))) (node (node (lf 647215) (lf 105557948629003) (lf 647215) (lf 647215)) (node (lf 3288719405) (lf 9150539923744552026166) (lf 3288719405) (lf 3288719405)) (node (lf 53332287332425) (lf 134703328296992) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 972881979022753824) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 1144037459110920203) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 1026943867054456890) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708908190) (lf 8191020978444014092300) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309873) (lf 7969930279830390702118) (lf 3309873) (lf 3309873))) (node (node (lf 4228112411) (lf 9150539909450900865052) (lf 4228112411) (lf 4228112411)) (node (lf 11953868501719538221060) (lf 123151745466440) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407143297191) (lf 7231817312605183361044) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277151) (lf 8781587035567761784900) (lf 3277151) (lf 3277151)))) (node (node (node (lf 172037) (lf 819749693805658123) (lf 172037) (lf 172037)) (node (lf 26941055131661) (lf 9371954890327439704108) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151123) (lf 9371972930014716657754) (lf 5839151123) (lf 5839151123)) (node (lf 17114783927) (lf 6272631660065350516762) (lf 17114783927) (lf 17114783927))) (node (node (lf 7600842271574581133446) (lf 136348502523976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 9371954895824997842998) (lf 3959873587) (lf 3959873587)) (node (lf 104576584816600607743361050) (lf 1103496269055787046) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244303) (lf 7305658340891777351716) (lf 3244303) (lf 3244303))) (node (node (lf 14496743572) (lf 819740899860201500) (lf 14496743572) (lf 14496743572)) (node (lf 106115691372719) (lf 1144019866924679232) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025179345) (lf 8191048000041778364428) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506491) (lf 8191237171017337569328) (lf 3506491) (lf 3506491))) (node (node (lf 53330676293649) (lf 9150620974244193681436) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630687883331) (lf 14227783764) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315693613) (lf 828753600833699860) (lf 7315693613) (lf 7315693613)) (lf 3539303))) (node (node (node (lf 598033) (lf 1144008871808172043) (lf 598033) (lf 598033)) (node (lf 103915460059277) (lf 864791188845625398) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311307530437) (lf 1103472078054785036) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007709) (lf 882806692369694746) (lf 1007709) (lf 1007709))) (node (node (lf 1204243) (lf 16644137080) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 5771952186) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810525) (lf 118759604838488) (lf 1810525) (lf 1810525)) (node (lf 3277083) (lf 972878685588357156) (lf 3277083) (lf 3277083))) (node (node (lf 981871590655615114) (lf 1116978477548388380) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 175926223028256) (lf 1008911876090413120) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 7674584201973245181964) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 972885284000301124) (lf 3260743) (lf 3260743))) (node (node (lf 12013854883) (lf 11543199788) (lf 12013854883) (lf 12013854883)) (node (lf 5436416069) (lf 136354072559706) (lf 5436416069) (lf 5436416069)) (node (lf 17114718415) (lf 7969930269934786052116) (lf 17114718415) (lf 17114718415)) (lf 3408249))) (node (node (node (lf 95118293082253) (lf 1144014369366392843) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 1035927976699035702) (lf 4228243499) (lf 4228243499)) (node (lf 52232775720983) (lf 1103472078725873686) (lf 52232775720983) (lf 52232775720983)) (node (lf 140203773386943) (lf 936838887815544864) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7748434236364146507923) (lf 125351037157387) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 981901273039798330) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034767) (lf 1103503968455868496) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 855785095410728998) (lf 3309863) (lf 3309863))) (node (node (lf 103914386186381) (lf 1026906483658915868) (lf 103914386186381) (lf 103914386186381)) (node (lf 6644359235) (lf 9372062987713613070400) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 909828289194442764) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 7969876249829001691198) (lf 3391829) (lf 3391829))) (node (node (lf 125905692565637) (lf 94563771940908) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 1144030862041071700) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 6494001593950499291158) (lf 811059) (lf 811059)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 954848892238331932) (lf 1204359) (lf 1204359)) (node (lf 401447) (lf 981879282807259180) (lf 401447) (lf 401447)) (node (lf 1513254010252492816) (lf 1117015860944044118) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147479) (lf 8191246163922941165590) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302673) (lf 981890277923356683) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 1026920777310191670) (lf 11879702701) (lf 11879702701)) (node (lf 12691792317210438565960) (lf 134702523777060) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3211529) (lf 972885277557686304) (lf 3211529) (lf 3211529))) (node (node (lf 1252047977422446610) (lf 1144039659006836836) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1564735) (lf 1144039658134208570) (lf 1564735) (lf 1564735)) (node (lf 1144036915530023070) (lf 693631310576697356) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3473717) (lf 7674737340853250474026) (lf 3473717) (lf 3473717))) (node (node (lf 6375858207) (lf 1026906483659030556) (lf 6375858207) (lf 6375858207)) (node (lf 125358554259650) (lf 1008926169741606984) (lf 125358554259650) (lf 125358554259650)) (node (lf 2040039) (lf 738671705165398036) (lf 2040039) (lf 2040039)) (node (lf 3440993) (lf 8191264204709729747014) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630618117) (lf 11543830572) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 9150620983040286703660) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569923) (lf 8486529217773582450784) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161176) (lf 7305658335394219212826) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3288473613) (lf 14228217940) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 9371981917422762115126) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350171) (lf 1103478677137915946) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178773) (lf 7010528450110397169700) (lf 3178773) (lf 3178773))) (node (node (lf 14497022100) (lf 8486322014807327686684) (lf 14497022100) (lf 14497022100)) (node (lf 140200686117023) (lf 123158187999296) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709958095056) (lf 101164465258508) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309887) (lf 7969930285327948841008) (lf 3309887) (lf 3309887))) (node (node (lf 10625756967207516225552) (lf 7084369473998944649260) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12027736550504854511682) (lf 126458065109076) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1648378493358686254) (lf 7231916391796985692180) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3285391))) (node (node (node (lf 221195) (lf 12214951990) (lf 221195) (lf 221195)) (node (lf 103915460010125) (lf 8043645207327418089526) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510599237829) (lf 891789700288266252) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007229) (lf 999900282681540634) (lf 2007229) (lf 2007229))) (node (node (lf 5570207763) (lf 116557561380948) (lf 5570207763) (lf 5570207763)) (node (lf 105015777091751) (lf 126450682888250) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321749) (lf 1103496271069052996) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 7305793448880598712356) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236565) (lf 7822284264148849655836) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 8265123235300205346880) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930162520133) (lf 7305658327697637818380) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162443) (lf 936857586492899398) (lf 3162443) (lf 3162443))) (node (node (lf 1351717) (lf 1008900880973905964) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 136354475212896) (lf 1663051) (lf 1663051)) (node (lf 1958065) (lf 7010456384819777716246) (lf 1958065) (lf 1958065)) (lf 3506553))) (node (node (node (lf 774698310208405636) (lf 1105978) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449600047) (lf 12214517814) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 1103489670912180246) (lf 47834326425623) (lf 47834326425623)) (node (lf 140203706269886) (lf 882796790993436704) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1946329093) (lf 139646433148939) (lf 1946329093) (lf 1946329093)) (node (lf 9076653869361651826838) (lf 1117009263874179130) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909938767) (lf 666609712812425228) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162411) (lf 936849888703545382) (lf 3162411) (lf 3162411))) (node (node (lf 846763051944411276) (lf 116558702215196) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235326147) (lf 15033172040) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219110) (lf 7305793435686459179020) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539285) (lf 7969930293024530235454) (lf 3539285) (lf 3539285))) (node (node (lf 125355399856260) (lf 1116987273641525292) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731143) (lf 9371927890719907987540) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 8191102048734865047574) (lf 2007267) (lf 2007267)) (lf 3539327))))) (node (node (node (node (node (lf 155659) (lf 774704900767711243) (lf 155659) (lf 155659)) (node (lf 3691372583) (lf 123156845821996) (lf 3691372583) (lf 3691372583)) (node (lf 16040730831) (lf 9150611997831264501844) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 7969786155846221561878) (lf 2023603) (lf 2023603))) (node (node (lf 385041) (lf 119852807700491) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 136351656640566) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 134702523695130) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 891809487940616224) (lf 3227907) (lf 3227907))) (node (node (lf 14295408787) (lf 1144034161448697946) (lf 14295408787) (lf 14295408787)) (node (lf 16711688377) (lf 136347495612474) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862875) (lf 828743704692031500) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326251) (lf 7305793449980110340134) (lf 3326251) (lf 3326251))) (node (node (lf 990895282651824268) (lf 126454307012636) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 15235375299) (lf 116554004594760) (lf 15235375299) (lf 15235375299)) (node (lf 15504007335) (lf 8191246158425383026700) (lf 15504007335) (lf 15504007335)) (node (lf 3178841) (lf 7969885260326791331908) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597579) (lf 1008892084880637963) (lf 1597579) (lf 1597579)) (node (lf 10994520702000933650442) (lf 1144008871808516140) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 123159329751184) (lf 1144040757645852758) (lf 123159329751184) (lf 123159329751184)) (node (lf 7986798679) (lf 101165404782618) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695883) (lf 116557292929096) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 8412697182392592056374) (lf 12953460881) (lf 12953460881)) (node (lf 16711950553) (lf 1103500666968145956) (lf 16711950553) (lf 16711950553)) (node (lf 3195149) (lf 1071965570347876384) (lf 3195149) (lf 3195149))) (node (node (lf 12282224791) (lf 8412490002516081475612) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956063) (lf 954868679756546112) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332555735073) (lf 828747003226963980) (lf 53332555735073) (lf 53332555735073)) (node (lf 3424567) (lf 972878686393663536) (lf 3424567) (lf 3424567))) (node (node (lf 14966579351) (lf 9150566931048665137180) (lf 14966579351) (lf 14966579351)) (node (lf 125358554259588) (lf 1035951066443415624) (lf 125358554259588) (lf 125358554259588)) (node (lf 16040681643) (lf 882786895388737556) (lf 16040681643) (lf 16040681643)) (node (lf 3424613) (lf 8191327260602071187536) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221601413) (lf 981879282806915083) (lf 13221601413) (lf 13221601413)) (node (lf 11068532857727317475340) (lf 100061329965110) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 46734814781461) (lf 9372063005305799114848) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130745) (lf 7305676349792728727578) (lf 16712130745) (lf 16712130745))) (node (node (lf 3288604689) (lf 14630871130) (lf 3288604689) (lf 3288604689)) (node (lf 20669825044) (lf 981890277923356730) (lf 20669825044) (lf 20669825044)) (node (lf 122610245001371) (lf 1103500667773452336) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 7674638258362913259556) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 10469457948) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1144019871287656606) (lf 954868679890862144) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6913024067) (lf 972854491231813644) (lf 6913024067) (lf 6913024067)) (node (lf 3506497) (lf 936853188446388286) (lf 3506497) (lf 3506497))) (node (node (lf 3422871587) (lf 8264961094718503436332) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177349128326) (lf 15301640278) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958095) (lf 999900282278887444) (lf 1958095) (lf 1958095)) (lf 3391859))) (node (node (node (lf 1400971) (lf 981884780365135883) (lf 1400971) (lf 1400971)) (node (lf 846773498580074636) (lf 9371810780636921724982) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9003002018649834406036) (lf 1103512759985618956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902529118) (lf 7674737332057157451802) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013707411) (lf 1035944471588290644) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 14630469690) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853149) (lf 1103496271203270726) (lf 14832853149) (lf 14832853149)) (node (lf 3277089) (lf 7969930278730879074340) (lf 3277089) (lf 3277089))) (node (node (lf 51129505521685) (lf 9150449837458353291292) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115624272048) (lf 8412724209487914467392) (lf 106115624272048) (lf 106115624272048)) (node (lf 1603336999258325028) (lf 7305676342096147333132) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178833) (lf 972891881070067792) (lf 3178833) (lf 3178833))) (node (node (lf 6778363941) (lf 105564659515436) (lf 6778363941) (lf 6778363941)) (node (lf 14698504387) (lf 136354877866086) (lf 14698504387) (lf 14698504387)) (node (lf 974947) (lf 891795194289324054) (lf 974947) (lf 974947)) (lf 3391869)))) (node (node (node (node (lf 548883) (lf 85765799510027) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 139649520484396) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972615) (lf 1008926169741606998) (lf 14966972615) (lf 14966972615)) (node (lf 1108019663920054450) (lf 7305766419586253045782) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 647179) (lf 136347495383051) (lf 647179) (lf 647179)) (node (lf 16040452263) (lf 8265096208204882935862) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348809) (lf 134701314785312) (lf 53332287348809) (lf 53332287348809)) (node (lf 3318163) (lf 114361557975072) (lf 3318163) (lf 3318163))) (node (node (lf 14295408773) (lf 1035951068926492768) (lf 14295408773) (lf 14295408773)) (node (lf 11585104751532957909018) (lf 1035947767908483130) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699612367) (lf 7453151215494289850380) (lf 140202699612367) (lf 140202699612367)) (node (lf 3506477) (lf 7674737338654227218470) (lf 3506477) (lf 3506477))) (node (node (lf 4228128799) (lf 8043735265026314502172) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021443) (lf 1117009263874179144) (lf 55531042021443) (lf 55531042021443)) (node (lf 16577781959) (lf 6272586620770541846548) (lf 16577781959) (lf 16577781959)) (node (lf 3440987) (lf 7969903274725300846660) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7158066364012550996100) (lf 1116978477548142603) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 8412724198492798189612) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704933443) (lf 9150593986731289870426) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 936833390257373210) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433759) (lf 123154631229512) (lf 1433759) (lf 1433759)) (node (lf 483379) (lf 8412724203990356328502) (lf 483379) (lf 483379)) (node (lf 104576584825608357357961290) (lf 1103489671985922086) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326221) (lf 828753601907441700) (lf 3326221) (lf 3326221))) (node (node (lf 14564139159) (lf 7084369465202851627036) (lf 14564139159) (lf 14564139159)) (node (lf 69823216705567) (lf 1026926274868215872) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944727638820388896) (lf 7453178237092054122508) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391803) (lf 7305793455477668479024) (lf 3391803) (lf 3391803))) (node (node (lf 35736342732817) (lf 9371954881531346681884) (lf 35736342732817) (lf 35736342732817)) (node (lf 47834058006599) (lf 1117018059967332424) (lf 47834058006599) (lf 47834058006599)) (node (lf 15973564586) (lf 828752501322055700) (lf 15973564586) (lf 15973564586)) (lf 3359079))) (node (node (node (lf 1237127) (lf 1008900883859898412) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 1035927976698921014) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544200349672429731860) (lf 1103464381473275916) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1007707) (lf 8781415875692177211418) (lf 1007707) (lf 1007707))) (node (node (lf 14026940557) (lf 15435874315) (lf 14026940557) (lf 14026940557)) (node (lf 65424633159703) (lf 1116998268757737530) (lf 65424633159703) (lf 65424633159703)) (node (lf 999920078253801626) (lf 134703463465030) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162395) (lf 891813892295540772) (lf 3162395) (lf 3162395))) (node (node (lf 120407060603027) (lf 1008892084880883740) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 9150539929242110165056) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 828752500785184780) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 891820490707484740) (lf 3162439) (lf 3162439))) (node (node (lf 12013838499) (lf 9371765739143089799212) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 123159932829786) (lf 48933703852103) (lf 48933703852103)) (node (lf 17114718383) (lf 8191237155624174780436) (lf 17114718383) (lf 17114718383)) (lf 3539315))) (node (node (node (lf 9887580933094851559428) (lf 1008906381418037302) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228259887) (lf 981884780365283382) (lf 4228259887) (lf 4228259887)) (node (lf 48934106587207) (lf 1103489670777962516) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310388959) (lf 792723697592205344) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14161207443) (lf 119856096297046) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 16643981370) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008927827197329564) (lf 1103496271471706186) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3211559) (lf 7305703377987562766374) (lf 3211559) (lf 3211559))) (node (node (lf 86322065875085) (lf 85767678918684) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 9371972915721065496640) (lf 5033730115) (lf 5033730115)) (node (lf 15369789605) (lf 7305703363693911605260) (lf 15369789605) (lf 15369789605)) (node (lf 3293521) (lf 1071978769453793374) (lf 3293521) (lf 3293521))) (node (node (lf 6778363941) (lf 9371810775139363586092) (lf 6778363941) (lf 6778363941)) (node (lf 5436465223) (lf 1008922871206690900) (lf 5436465223) (lf 5436465223)) (node (lf 1007699) (lf 6493992586751244533782) (lf 1007699) (lf 1007699)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 10470121500) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 8412670155297269645356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412361) (lf 1144034160575987798) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 7674728322658879438870) (lf 2023543) (lf 2023543))) (node (node (lf 9961593105864873607178) (lf 12885426187) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 4362477615) (lf 9371900852629469298742) (lf 4362477615) (lf 4362477615)) (node (lf 66526963769429) (lf 134703462531104) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 999903577189629984) (lf 3547567) (lf 3547567))) (node (node (lf 47830836371475) (lf 1144037459983581280) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953559197) (lf 1035951066443415610) (lf 12953559197) (lf 12953559197)) (node (lf 1144037465621479582) (lf 8781316788803793485836) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3375413) (lf 8191327237512327004198) (lf 3375413) (lf 3375413))) (node (node (lf 6375596059) (lf 9371900838335818137628) (lf 6375596059) (lf 6375596059)) (node (lf 11953940559313576148996) (lf 125351037157448) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870067985174806694) (lf 7305604288900155785236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 8191327254005001420868) (lf 3318163) (lf 3318163)))) (node (node (node (lf 303109) (lf 94561892663307) (lf 303109) (lf 303109)) (node (lf 24741897609229) (lf 8486529189186280128556) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 9150621008329054142554) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 6493992588950267789338) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 139647037456456) (lf 1187857) (lf 1187857)) (node (lf 3691405347) (lf 8486529194683838267446) (lf 3691405347) (lf 3691405347)) (node (lf 104576584825607806998102042) (lf 1103500667102363686) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260687) (lf 7674593222366639472676) (lf 3260687) (lf 3260687))) (node (node (lf 118759605059732) (lf 8043600157037493141532) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115691372703) (lf 116561118134336) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709890961617) (lf 738667307118886924) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522875) (lf 7674737344151785357360) (lf 3522875) (lf 3522875))) (node (node (lf 10625612834976808796176) (lf 9371981903129110954012) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12027664488512367419458) (lf 119860995244116) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1957999) (lf 7231871355800711905300) (lf 1957999) (lf 1957999)) (lf 3162479))) (node (node (node (lf 145140366835716) (lf 100059450884107) (lf 145140366835716) (lf 145140366835716)) (node (lf 103915728511141) (lf 105565330604086) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510330785989) (lf 1103473177566429196) (lf 121510330785989) (lf 121510330785989)) (node (lf 893021) (lf 891813891624452122) (lf 893021) (lf 893021))) (node (node (lf 1543675923) (lf 17046790270) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091763) (lf 119852807815226) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510321755) (lf 134705074077790) (lf 6510321755) (lf 6510321755)) (node (lf 3326235) (lf 999900283352629284) (lf 3326235) (lf 3326235))) (node (node (lf 981870491076804746) (lf 1144000075715264540) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 175926222913568) (lf 1026926274868330560) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859779) (lf 6272640659568023879692) (lf 1859779) (lf 1859779)) (node (lf 3342663) (lf 999906881764573252) (lf 3342663) (lf 3342663))) (node (node (lf 15235080355) (lf 954857684640153644) (lf 15235080355) (lf 15235080355)) (node (lf 5973286981) (lf 139652607492186) (lf 5973286981) (lf 5973286981)) (node (lf 17114718383) (lf 8191327227616722354196) (lf 17114718383) (lf 17114718383)) (lf 3424633))) (node (node (node (lf 95118293049477) (lf 105557411708939) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 1116992771199664182) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 1103473178237517846) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204243271902) (lf 792724797103849504) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1220629) (lf 125353654517846) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1008922871206674490) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 1103512764549021776) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408169) (lf 882806693175001126) (lf 3408169) (lf 3408169))) (node (node (lf 121506572230797) (lf 1035913683047874588) (lf 121506572230797) (lf 121506572230797)) (node (lf 13356277955) (lf 14227767368) (lf 13356277955) (lf 13356277955)) (node (lf 61029808365639) (lf 972878683977744396) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424597) (lf 7674737351848366751806) (lf 3424597) (lf 3424597))) (node (node (lf 94569074278532) (lf 1008900880974020652) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989323) (lf 8412697198885266473044) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 828753600967917590) (lf 679987) (lf 679987)) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 85770967367708) (lf 1335431) (lf 1335431)) (node (lf 401445) (lf 1008900880974135340) (lf 401445) (lf 401445)) (node (lf 1513262256791076880) (lf 1144037459110920278) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8121147447) (lf 8781541974282720559126) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433745) (lf 1008911876090232843) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 1035927976699150390) (lf 12953460911) (lf 12953460911)) (node (lf 12691900407449987498056) (lf 101166076616740) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3227913) (lf 1071964470836232224) (lf 3227913) (lf 3227913))) (node (node (lf 1252047979033116695) (lf 1117019160485757030) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 35738356244535) (lf 1117019159478976570) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 6051225687487578062860) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 855785096081817648) (lf 3506485) (lf 3506485))) (node (node (lf 10671579287) (lf 1116978477548617756) (lf 10671579287) (lf 10671579287)) (node (lf 116561454579844) (lf 1026940568519524424) (lf 116561454579844) (lf 116561454579844)) (node (lf 2040037) (lf 747678904554356756) (lf 2040037) (lf 2040037)) (node (lf 3490145) (lf 7969930297422576746566) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483200005) (lf 11543085067) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416781) (lf 9372062976718496792620) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698569875) (lf 9150612004428334268512) (lf 14698569875) (lf 14698569875)) (node (lf 25233924214) (lf 8781397861293667696666) (lf 25233924214) (lf 25233924214))) (node (node (lf 5435957261) (lf 1106006) (lf 5435957261) (lf 5435957261)) (node (lf 100067571941522) (lf 9372062982216054931510) (lf 100067571941522) (lf 100067571941522)) (node (lf 121510733439179) (lf 1103512761998884906) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195157) (lf 828759099465662500) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 9150404801462079504412) (lf 1269787) (lf 1269787)) (node (lf 140200551833775) (lf 125357211287616) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709958062288) (lf 855760899175350284) (lf 123709958062288) (lf 123709958062288)) (node (lf 3350935) (lf 8191327243009885143088) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516209168) (lf 819749695013699628) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 113263053914246) (lf 136353669906516) (lf 113263053914246) (lf 113263053914246)) (node (lf 13503584176538181550126) (lf 7305703368091958116372) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3309935))) (node (node (node (lf 352267) (lf 954863182198259723) (lf 352267) (lf 352267)) (node (lf 846773498580123812) (lf 8265006136212335362102) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121510599237781) (lf 1103492968776024076) (lf 121510599237781) (lf 121510599237781)) (node (lf 1810621) (lf 7453340374375221149722) (lf 1810621) (lf 1810621))) (node (node (lf 1812127763) (lf 981901273039798283) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 136347495497786) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321693) (lf 936856482887630916) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 7674728330355460833316) (lf 3522845) (lf 3522845))) (node (node (lf 18143888236557) (lf 864776896133988380) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557171377) (lf 8412697187890150195264) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930162520101) (lf 7674593209172499939340) (lf 59930162520101) (lf 59930162520101)) (node (lf 3195211) (lf 972886383511928902) (lf 3195211) (lf 3195211))) (node (node (lf 303139) (lf 1026915279751823404) (lf 303139) (lf 303139)) (node (lf 1486230763019452426) (lf 139653010145376) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16040730801) (lf 8191048005539336503318) (lf 16040730801) (lf 16040730801)) (lf 3539321))) (node (node (node (lf 774704907479523466) (lf 475147) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702699) (lf 119858981978166) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 1103490770423824406) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 891803990382395424) (lf 3162371) (lf 3162371))) (node (node (lf 5704491029) (lf 1008926169741606923) (lf 5704491029) (lf 5704491029)) (node (lf 9076653868811560468630) (lf 1144030862041055290) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451415) (lf 6051198665889813790732) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 972878685722574886) (lf 3195179) (lf 3195179))) (node (node (lf 990878240020267148) (lf 10469687324) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624729795) (lf 15301640264) (lf 13624729795) (lf 13624729795)) (node (lf 13208400238163494748198) (lf 7674728317161321299980) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359063) (lf 8191291221909447508030) (lf 3359063) (lf 3359063))) (node (node (lf 1026915284114751620) (lf 1144008871808401452) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 8412724220483030745172) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 7305676347593705472022) (lf 2007251) (lf 2007251)) (lf 85770966892555))))))
set_option maxRecDepth 524288 in
private def p34147 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x448603281a320f9447e294841aa22b014488a511d805a0e9288dc1cb03f9446609280f4a0770274050851c8e9f40ec3a746ff8dfe089a35bc4050bc5025e35b8096a22f034420180b4a0fb034420280b4928741f4038492d925a0c8c4a151158b1a0842889c05f21194446834869a8d23018434890f6a1df0144877510fa16606f2886c37107c1442e0689106a2131d443afc7e30ebd441e033827f01691d4e15280b48e2b01341d046b5812e1c5408e46b1812e1ac435a87e10fa21a6c3a9910580ae00141db510385de0d32880c051050202d287fc3d5083543f6202851ca1f700cc03846b9812e1ae487cc7970f7e16fa87bc3ed06e243d61e883b8a1e7025c81d86b0a1e3033c13350ef8b260f12876c00500ad1aee35d8096a1d716640fe4fcf8a4a3f3a874c69f0ed5439e3588096a1cb16640fc473b8e76025a3e3c7e90f8e17e2871c51f084143861bb8461073d437e1518364a1bb147c21350db8a4a108239dc6b70f7a1cea86cc0df0326017c18582cd028e430c86bc6c70da5419e008809720ce1a0a86ac1cd04c51d5e39f8756a0fb41f404b50d3808a094c868c1cd03ed1ace35980969f9f025c2108fcf0d61433e8578356a19b033415450cb839641ba84ac0492129432605c806d218f015c862c69f0d51430e06f811aa183135c21884f3096142fe2798c40a0c3014483050bd85060d2237cd0a10df21f6a85dc29906ad42e61908352a16f1fdc397c7e90e5d42d6060818d036e046c859c6c70dc91c160d0828d06910efe029840306ee0efa356c7050f2e1ab2858c0cd04b20aa2840c063019a096484050af8fae1d12856c281041d42ae31f90a98cb21f543f487e68df31f0c37c8220a14f1c74852c7c30df1428e18383628d2b1a543bd5061850241827fdcffb0a59428630c863ea0531fdc3c6c7e90f191cb6814872c8faf1f643eb509f8d72025a3bac7e90ee9427615782c28cd7188c27c866aa1370abc160509983420d3284bc2b506560c3a3f9c7f50fe640fa825c2af209542560e581f6a1170abc8455093844a1bfe04b90670dfd1bf63f086fca12307142bc820a8de31f44378508f8dca1a7e3e8869ea11b025c38a8120a1170b0480f830ea1131fd4396508781620d32842c2c1210740f431f407d80c601f2353c7e30d4d3f162fc86591f8a1f12828d0510cd51a6634c87f3204542060228078a0ff1f8c37f507d8d621f8435246918eae025c34886baa0f71ad404b50798fa21d4a83bc37108fe0ef283ac069080202d2839c715012d1a3634680968d8f1f4436347158d8e1f4435a468d8d1a1ada347c0970d720a6c3478714a0e300141dc46c38fc21b0a837c28d00a20b7410746d58f7a1b52364c1eb18311a3634686c9023501ee031807aa0db064c08d46ed8fc21bb2835c30106d11b463f186d0a0d31f843a750678fc61aca344c6e10371055603281548d0b0274154468181be025c35886b30d6a1a0434286890dc21b4436381b9029213cc08e46f38d921ef437946f58d861f8434d46bf8dc61f8c35f42018d1e1bd20fcc1f9003208020acc06501d60562832c09d013e0d32831c051051a41860e5820ea0bf014414681cb04214176278853ca0b7186433490599f7a18f282bc05306ee0f0a82ac01b20a700b40fb50518fe61a643f2c7e50cb1413e03281589f7f18647df4347881e14e21a2c347015e0d12826c0b106911cae2e586788d2f1a5c395504b861e1cb434c87d30c7d407e80f872ca09307540eb860ea08f18b4822c4a520871844183864a8d2b1a543ee50418c3618f281fc6192045403e807872ca07b1f5438cc7e90e311a4e3eb86930e8a0d4a81dc6810ece107281cc6270762120281bc4150bc540d63188611060a192a819c1a9069202cc28d50318c621844181864aa05f3f6c017502d839a01140fd502b8c4a19aa814c6990e820d52813c7410e471fd4391502583660d52811c64d0cd51c6e38d83550d261d12810c7f3203f1fd438b501d85863f7632c8fdd0e35406e156901984120b423e4c7c90bf1405e36d87778fb21dda3c5c78b0fea1b6280ac62d0cf1404e3c887a10e6940463fa878aa01f1fd43e9500d8d261c9c169500b896240262fc878f0fb21f223b9c4810ee61dfe3fa877ea00f1f6438d5005854e0a7c05a5003862e1982800c289045d3ffe31e8ffd8a563fee3eb87d90f393fe6312832305a13fde2458ff5885611327f9c01700560e7a7f8c1cd04a208ba7f7c31513a93f361bf8fcc9fdb027405085149fd7103c0d385148e731f8439c4fe9862a19827f3c053077d3f963aa8fe38f7a1b222c2c5850b1e183a7f0c0a7015a00ba7efc6590f4e3f763ec87ea9fb7073c0e8860e9fb3014c20483be9faf18b42894fd5882602d27e9c3ed083d3f46308862d0c953f3e3f087669f9b01a420483e89f9701a41bc8fca8a2f100c1e0c05306ee0f02289c5170162144a7e5c40107d13f2620183be9f8f19641a987e70fd21d0a7e2c7f50fc93f0e0e9822e9f8318fc2b287d50f4b1fa43d24fbf8c7e19a47dec7d31f771fd43f94fb981e6054a320c61f0c813ede21c843b005d3ed632882b5063e0c327d9c1d3050e085a7d8c4d70c9e13cc21884ae9f5f3ebc248849316593ebe594849b16a93eb67d68a6d09362a6a7d6c491092629c25accb5916d6123c5994fab841208827d4c3b107b5) (ReplayFast.packedGroup 6 0x135c296521789ca10dc233521589fe12da909c43708d548461908310a41f13e4248852ca41b0ab419182d2a4171cc4803909ca4131234900844ea40f15342d552058f3614aa901c4f7096548063bd91ff8fba18f28fec777089d47ee30c863ca3f30a241a451d789be475a8fbc43709951d4e14e8752a3eb474c2f151d189b247428f9c5cf0b9a02d4212853ca3e3173c05a51efa15e0d528f6c10d08cd47ae07f816aa3d312348ec51e7863a0d528f2d0890db1478e0988180a3c319642f2863ca3bf0a8c2f151dd863a476e2e2867886270abc18951d9a15218f28ebc05d00b606cc0b451d5a1821e3c3eb863ca3a7101421280b4a3a310b425a5099851242628e7c01703ed1f162be87b30f8945b60db916d00d94736023807aa39701240fe4ddf9bbe064c8e54ddf9bbe37740cd8e629bbf06640ca819d1bbd472e0cb81951c253f9623f87f51fca04828e4c03b0176471c3f486c30d49471e0b2806ca38b184c0fe51c38aa616aa8e0c0bd007a250a8dfc4eb030d46f601c83cd077246ee8888056a37346dc79c83d71e5d46de1e683d31e6546d60cf80eb02a13ee62628fb8a36701b48b681b8a3630664166811aa35f15c41d051ad817e00f403851ab808e01f2861c55921853e9625585149f3b101428d4f9b9f3a0fc41fd8f9a9f3b3e941f78f9ca353096c33051a789da19828d2c6350ced0e0e1c183810c1d1bfe02f827506161bfa8d1c7bd0f1e12ba8d0c42d095d467e27981b8a33b0fc43d0519b809e069405a519986be19828cbc03307aa462a8cac3d900ae464e3518771084146462ea86768d131b0c344518f834a0a0c1ae82df068546362e285aea317457402b518984ee41ea8c3c0b3084d4616009807aa30706a41a15181808601ea8bfc31904c945f614181a920f93f560d48fd4a2f7154c2d8517986da0eda8bbc5c7016945d60718128a2e701341cf517180563f9a8b7c1b900de45b635386e2a2d70bcc175860ea2d3103c1e34fd585223f528b3c40f078945962a685b0a2c71b04354516186ee457e2078fe6a1cf1a7c36086c721ce015a356c03301721ab28aec69d0d4e01ba8adc2af0619438602590e0a2b30b0438c874306a5455e29481b8a2ab162c1e35153823a45467f18010a29f100c213514d84ba19828a5c59f03f145261bb8fe6a28f0b24184514586ee0e7a8a1c02d074145063088660a27f11fc090513d8f421a2289dc11d21ae0522898d131068544e633a8344a26f007c0fb5135808a01ea0ffcfdb03fd44ce20883c0a2630a4433b512f88060f1a896cfdf0ad1448e2b883a2a22f1e143e5510d808a43fe067807aa1f7037c0c586a90d561b1c373811b036e0b241a78342a1eb033c03e46ad80da1ab411250e78206122c08e50db86fa0dec30750c98dea41b284bc3f30839422e0ad807aa0ef0b4482dc7230e2d41463f5879f0a550bd617a860705f90cce0ce83328d03065c340494380b6250a825c64d20a140ae30f904a8d230fd43484fbf818a43fa7d7c3f121b52d66030910c8feb0fdc83b47f180b643223f7c64d1f7d1fb67d78b588fd3063489147e780a6445a3f1c18d02391f861f790f48fb3016c87d47d18ca2422a3e4c651212d1f0e02481f68f83193482d47bf8c9a40aa25bc64f096d12ce32784b2895f193c257414780ba051a038c05b00e1089602f8224829301740a4414b80ba052a036c05b00d90f7e03083de80df016c037407380b601ca113c05f044d0f8603083e08ccf1934333430d8ca20c3225ac64f096912c632784b08627194418943118ca20c42187c651061d19a632686688cdb193433647bd8fb21f223d8c7d90f611e0e3ec87828eb31f643ac47278fb21c9a3d3c7d90f4d1ede3f487e68e131fa438446878fa21a1a360c7d10d811e863f090e68cff1f8433f475d8fc21eda3a5c7e10eb91d263a587488e6f1d2c39b47218e961c82388c74b0e211bee3a586fa8dbf1d2c36f479f8f421e7a3c8c7a10f211e163d087848ef71e843bd46dd8f421b723d9c7c30f651d6e3e1875a8f531f0c3d4468b8fea1a2a3d7c7f50f5d1cfe39f87c08ee31cfc3b847978f2e1efa3cac7bd0f291e263de87888dcf1ef437346838fc61a0a3a6c7e30e9919663f886588fd71fbc32c47e78fce19623e7c7ed0cb11f363f586588bf31f3c2fc47cb8f9a17e23e2c7cb0bf11a2e3e285f880231a2c00846878d0e0042341c683002119fe33f801086630c2c0ca8275066141b606f906ca253062c89450ef880643ba856c0512159430632790c08cd71934335500180ce40027f8c0671fe13f260298fc887d301a41f4408180c60202107c051041d085e028821684270144109421180a2084210ac051042908be033822e9f87019c7e144678c2a119a094c04f025101e6031807880ff018c03f45738c2615ca236c61508d911a630a846888cb1854232446b8c2a11aa325c6110c953ee60328fb882a701940a9415180ca05420abc06502ad0f0e02983c2878b014c1e24fd986fe3f627d9c0511f6544ae11881f6a253017406c815d028d430e2ab802ea1671c74386c7c30e1905fe18a825e82fb05fc32f817c8e77065439d90b3036d1cee0ca82cd218513f63b3841e866713fc27e873b06650f1e02983c6a24f171433e473d8f2e1cf2892c4f914391d9639f87648d9f1f84367512381ae046a1d2c02b0749)) (q (ReplayFast.packedGroup 6 0x238c43788e09013349442e8869101221243258487014e028c28a884f119613e4432484f8c560ad495880631af221cc4278f0090e710ac328806900ce120c7008781046a1f1c70485430bba16ca427c0a50146019c1668f1b1e9608d41a68f290bba19da424c0a5004a083a404c0a701461454032884f10122124437c14109e63972434c85d1a4a01a403292b310de21cc26784d109e210a4420864b117a3af432888d709ba21a246bc4870c560ad4328806900ce22bc2ce890f20721e043e3854522ca242a439c8cb10823af426a92b30ca222f4434c7eb0ef621a2437c0a7014601a403286050c5a146c2694869a47e03fc40b4861a4b614b2406c4a70c95061642e92b11a4a21040c2880d0c3e218440b8ebd25664a4432886590f6e1c843ea909d0c7a03dc243813690cb34fc46b4861917a21040c2880d10ca205c27082b50c3e1944034806700ca16c4304854309a22182432c841030a232c27184d5056a187c328806900ce16c42a188619d7a22f47e2842d118d20366f6886110dd0616420806300ca21944068869062e0612434c865102d203640688611a4a203430f865100c6019c40e84dd092e18f43ea87190f6e426c12082391ac5218615a865100c6019418b818302fa135407b82c30e423af432c480d8a3e19440318065252e203418b88692526218426e87eb0ef6060c0be84e701ee4ae2434c3171c692196420865109be21cc46e929710c21f94959901110d20504860886491bb21cc26f88410ca223dc2da87b70faa4a7c320849111b94a7e42084df0ca223dc2da87b70faa196439b82b525664a7c18781410c821244477529fa5660c7494f8141257d4a7e18e92b3253e4afe954851f014e028c28a9126a53f210426f865111ee16d43f290112182230a48ec5150cf923de30f84df0ca201a40338ebd0f6e1f5431e849122ca23da439c4df108219440348067092e368c94f861f0c7a1f543e987b71f7616d469f85af123a21cc95ec5b70cd14a7e24b84df252e1edc3ea863d0c3a21926d1c06900ce45926c8cda31b22057c68352958faa1c6484e4d259a4a4a5294dc7210fbe18f294ace6d10814a4626d88c69d83018c00a8067004a07f41324eb18aca3aae3d4871c9cdb0c5403180670546098a71bc2ad0585349669288809c6b018c032818589da04340c24ded862e4a426d0c797213d363e6ce815f19fd354619587ee90e721cc195891c9a4b01a40338d250bba16ba692cd250cbe029405183651a7e0d326a5cfdd21353496958830711aa3ac46924d3b8faa34a638c909a9a4b4a54031806700ca0d7c6a58d291c6e018c032823704663492694c35906be35440a08d8f1a5234ea6a5c35906be35441188015004a07dc71a81411a96363c694c30b1a5135461188015004a07dc052820f00c6019c40681e51c6a37b41858d51046a3b026c7c231002a00940fb835f06b20294107929b25663aac4344d3b80ce363c69d815f02c2368269dcd8f00c6019c681815d1a75352e03180671a96057c736529580d2019c33085fd0b613af603480670b6a4a7a758c31700c60194948817d030603dc08684d509ce427438f877b252a22f495d88c69d57019c0f28e351bda0c2c758821d1d8137b675e8ded059a3aaa95dc42d089d4ae6227842d10d14ace034806509ca4aca95bc44f256b0b0c720c7210ef938de691823b1c8138d6031806700ca347c71a82351c6d4ace21b84d0a563028c01181288b07160c30752af862a018c00a8067004a3fa4956d1c504c94aae3e787a90ac5363e031806700ca348c71281651b1d4aa6483832b10d14a9e00a802503f94a96169929d0c7d4a7e8b288cca50f19443db4d3f80d2019c8c64d2980c6019469f8d289b4b187c94f4d3fa50e36940b08d3ea5471cbc39252a1a01a1fe2694cd291c514a7e169863d253b1a5c3ef529b80460054089529780d2019c2da9296a5330abc80e50c589ee12c23ecc03300ae43143ec5297a2ca21ca94ac8cb092e22f2949c861092e21ba948c06300ca13ac0c1528f82ca0574698528d8f7a1fe28fed1fd0f994a2e90e844ca513197c1b44d938b8a178a694cd9302ca34a2943c15d02be34226a3c1611a8d4a1614381d304214a0e1409278a503179c2f98480a4ff1c643db8241058d49f60ec81db0c1d49ee02f826b213d49e60e58210a4ef43d418c807aa4eb05d412a8080a4e7037c35a527180c20fdc3d0526f819a093c03e526d83420542935c6210cd149a620883c4a4cf09fc1259265839a08ba3f9c7f30fa546ee8dd83b6a05340a4258526387d216ca930c03300dd497e25683e0a4bb0a0c1a150e9a1d2107292dc79f0fd5496603382890169495e06b80df19f5435e341869c828f064c0a390d70239495602692538ae207f2928c04d005d493e31b860ea49b067c0758128a45310249145073831a41cc08f524b83420a241a15249819a01f2923d0070e89490e9218368a48b0c741b15243a2fa1502920c5450ac948fe2158489089d48e62159238a47b13e4335852d24771e7c3fd5239891219ac22787770ff148de253923589d614ea919c4e90cc148c62748464a45f03940a8522d886e1192915c28b1fe148a61bf83c6a44f17d42b452258c220e9e18c8660873b0e7400d83a6a44701341d35221808e0de41cf521f855a1c84160521d8ef61faa90dc4f72433) (ReplayFast.packedGroup 6 0x1784962c21d1e714a562138f9ea30b1c64163512383c202b404d80532246109c6e8512383c20f349608db39b96448c8c292c71b654616028821b1b75448e0288dbb0ae23a9610d8db29b8b0784056809b1d4a109c6e24ea5809e04ec08c84a908c2014c0f092c11be33d746d8c3cd1ea5361e10e8f2091a300840099122917f014c0288ef90bc24b320f0c11900a60f440f083d91ede3d7c45f8dc308c212a245fc1e110fb013c973483d8ae24b1a0f0c3d100a60144027802100260f540f08e151bf2086c8d78df083c30f4496281e1240a204e02980511b7200840098803843646bc6d8441980b600cc03786a90d4a1b1c3d0820702350ade04d918483c3046420c83d1252a12a4221809b00a6004c01a80d703c23a940c682b71b0e422c02880531e2600d405581030d821b940db821b043a0d3c77290b11e750ade0b282b683c300d408c83d1258a4a5425483d9015a02a428a843709ca11ac0f080210026458c1d041e18886234445f88030c8618743ea87d30e321dfc24084331026056c18c8103107a21f435e909b03c219fa409c0a90136014c00e801300f6204c716c1511a5b34b471681611a8534b60b2815d1a594a561ea83d900a64a52962c3d507b20f440298131252b3e1c02980511e22008400983a10ae2086c77152738bee17ac24051638c26198286bc6190ccd096e12d82a891f7126c24788fa91670c8481f48b1832649ca453c7d510c71c64160485b83d6426a400d2950c851f2e0f785b50ad50bf623092c4856f01bc8b1810282330bf44318649056e04621dac649056f014c0108013094a4b8208cc86325da216c455862b094a229c21588ad0c924ba440082fd00a601440278021002616742cf88b311620e8c10485451df237dc6568ef7076a031408c87cb00720adc86b8056a5db013c43186490c8a014417d82ab115a129445388ab25d21c7c02792e705854bae3ba879b09ba14b2974c4dd009e1dec91f92e781ee04ca972c42b20714b8e18a82a306d14b861e883d50b3e0e8c7a752c5809e04ca902c05307a20f546e44f6f87a20f547a7486390c60bf49628f6f060a014c0288013003e48141e88f110b3e086c0fe8ee2a40b167c0288013003e07f49028eb903d622c2962c86300a2004c00f8f1704364b147744863a06a218a8acc2ad22b1218e43182fd07b2481296ec4771bd546f61b691bc9c1b014c02888f99d6a087c777486385fa0f640298051115a14a473f8051009e22ac23b8de085fb383418282fd10c602b404d842700a601440278dfb11f23c3a75bc0511d6e087c778486b90d622b424588f090d7122424a88aa90c748142ce886b091e218a17ec2fd25b94b7e75582c0a5bb0144009801f0b3e07f496e8f151d72178410f8ef2a5bb004c00f859f03fa086c773821d0026007c2f0859f03fa3b22435c86b04122432902c85b0b3a48121cac74d0729383617e8f6f009e014c7b58f611c1a23e61e984771155218e47c820910c53dbe05680a90c9618b428d491984161bcc09042fd8c920bf405680a900a2146c78082fd123202a4056851b0c92014c7b485db1ec215e47b749198c920bf405680a9094a146c01080130b3a167c45988e712320e8c1c88f56a5b70c8c3df92d986a64b5e3a487fca5ab13b41cf52d384960aa2968c4e70cc14b26720909ca587087410d8ebea40b082445942fd8c5a121c252864925864b24316859d0b3e4b1c01080130746212417e88b311ce24641c8821b1d990bf601080130746082417e92049093014c10d8ece85fb15e40298051009e21241d8867505fa218a967c3b107223d3a966c05325970874791520580a2013c45588a7115a22cc458862708561374104854510b60bec43c82ab0ca21f1c90252c980a23bf42f0859f1dda4b1c10f8eaea58f004c00f81fca58b167c0fe52c38cee176c7b452c1815a4afe04d8426a55b197495651058d421d541e89104a573139c0c352b786da0f2c1db52b189da1192954cfe1078d4a7e20883c6a52f164c93c5103851a440a949c37907d14a4631a8678a4b709c405e907aa4731314827522ba092083a8bdc19301be048289dc3870c1d402e2638fcc9f8b09cc1054f6381de04a27acc19301be057489d4707844a1c1c39f85bc9b4336842de4e35873601242b94e01a3de190a692c171245d245e18c8183237e243e072904e9217014410880250169241e3ea87a50ac5240626d864f056a050480541698f1605a247bc5cb0c6619da471ceab058523862fa82c48bd317a42f592b691bb13ac29e48d78c6a0ce433d44478be6111c2b448d589ba48e2465c54d22ca48ac2d548c38a9a08a42d6487389ae13dc25743a5802e0e92437c5b503ce0a64124486986460d52432c4a3242d21760238080909f01a4033917a90933d641e68f6290673bdc1e68ef88df71eb437d8220903b1f3480382c09013129432540a3814622020c2c77f0905028e69280a3030a203403480670c0616c20c2c18511a91cae319872a8147061446a88c310120c5c69280a70146207431688330a2a19dc2ee836890670c5c031806509ce060a40ec3171a4a0294051834d06c5202642e8d25014e0294051806510d21454404862d069a207472e8f4b06564aa40a08832903b207448084f9120d207627984ff122d2026692864b094a349405380a310d214540328809103a))) (q (q (ReplayFast.packedGroup 6 0x2a400e8dbd03c205446e4c05100a63c3c055809b06320c5c10e82a91e6d36f60c680c10156026c8d9882504620c5c68dc2a91d4a22fa425c11900a6013c7058e1b1a3607844254c5d815200740ba8150909702ac029804f003e05944128319045e212c6ff8235046e31720e3c1c7031a013c02981911c3a046407b8dcf2581071e056809b038e109a6ddd1472391317632f865d00a63a946e88ec484b702ac04d825a917f4bec0298e0c838f04646e486e5038e36ec060803500a6014402788bf1bf232c406b90e718ba3c4245fc0f7009e086c45f813518bb14dc6eb48bf80a6004c00f91c51945071e08c80350dc61a9c20a80f700a6014402788bf237e36f43ff8135090e128c2538819103e20b4215861d0c7a1f6c3e9875b0efe0f6c242838d01ae36e43418d5d18ba071a45fc119018200d437186a700a6197432f8dcb238e08c445f8dd11d4a4bec706d2fd1c193a9600991369ba302ac04d91990551372e02980511aba08742f08d6e9b93147c08c80c10152014c00e81b902b636ec7164dbd8152056c00e8053023236ec696815309c605940298c5b0cc136ee0ad82b683c314940f04db982ca02ec0374db78cc60d2a369c6c10da536ce010801309d20e7a6c3c013003e45340fb4849817645ba17ec04f0269046608c805300a2361c17e8ef9026236e217ecd870232014c17e8db70a6e36cc6e18ccf0cc2212400e80130946044a424c013003e0c640fb88489b67014c0988db29b6f02b495f82fd85fa0f546c3811900a63d740988dd085fb361c17e811900a63d3c0988dc89b0f046417e83cd07a236dc09883d1079a0bf402980511b0d36de0288dcb1b6e178410e8dbc85fb04640108013073e11841d082fd015a026c2b884a3084e01441e88ea51b75204e055809b233246a415442fd85fa204a20fc771083d0bf617e81310231448e34a86429bab0b3c96042fd8042004c17e839e9b9b1c8416342fd85fa0462435c0210026200e22e839e8233200c010801d0026046427584e9073e3734089886a9ba7187431e4dcd803a004c089805307a60f5c6e44119a5820462435c0531ba60f346e64119900604642788053003e375429f92c5224621ac7cf83d5240a3e1a435c053009e21ac1eb83d91f0a386c231847511b14b161e98051003e0f341e88f911e2a4bbc10d8ee69007200c96680532602448c96283d92607087479b52c580a64b14891530180a20f4c1e88f15043a3cf2974c63f207a0b0a966d2c1023246de278853a9007200c2f08dd580a637546e983d91ba137561e983d11ba9200e00f91b70bc24b34028880307a60f44974480380a6200c89152ffa5fe0f4c1e88f66a5ff3d7c95dc3d91eb946de02986612596178447d8eef87a20f341e98f9091f7339c1bac3d519b504661ba811911f63bbc1e883cd07a64aec8db85e10a814aee95d8f970a663e428dbc8fb1dde0f4c1e6805125fe46dc78552ff86ea23ec77783d300a2007c97f8ef325de086c76452ff86ea23ec77783d300a2007c10e92ef1d73087c75c52f78b6a07bc1638eab0ad53bbe1ba811911f6014c77792ff07ae0f6497b8f84a5ff014c7cf83d525ee3e1a966c2570f853bbe47d80531dde01449664eef87ae0dd447d801f1dde4bfc0298051043a3c1a97fd2ef25f53bbe2f0805300a2007c8dc8eef25de4bf610d8ec4a5f70a4c10e8e0ca5f31fcc85052f7a57615026ebc09b0026375a979d0831c6d4b2e01080130c2a184c1d152bb8042004c231839e89fb1e8427e4f35a50215ea6f8c4d9257523ee08c837511f60f341ea838b00a637c429a8f349be3014c0988df091f704641ba805311f614d409884a311e23dbc7a94edf80a23c2410d8ede9d1f3a3c1e88e8ca52b3a641e88e9a9e6b04c47b048fb894623ea486c5e11e6923ee47881311ead23c60108013073d046647d8119252a23c4486529586ea046494a802100264b2c23092f18b320e8a976c21b1da54b2e1e683d100a601440988d879be23bdc2f08d86a52b04641ba83d107a64bc494a48f1876223c294ac3cd07a201447c88f0b0bc246de10e91b682330dd408c92ed00a601440988f6f1be23be42f092ca82334bb4056809b00a604647c383d525294bb69768374a5e3014400f92f0922317ac161411991f604649798910a5eb0b347bb52f3892623c2976c0ad0136109c0108013073e11848918053003e481697788038436200a891c05300a23c446dfc3d91e1d200e77183d91dc10dd602980510042004c1ba8db91b7e374440192049baf49dc3304dbf86ea014c0288db91b67178410e8dbe86eb0dd496083cd07a236ca1bac3cd07a60f4402883751bae36ec6e58dd5094623447524dd7809e373e29a813486eb375c6e782cf8042004c0e4c4a3073d071e0e481c70d150b2e2bc827b20f641e41de800f06ea0dcc84682cf0596371631e868b0fa523ee28f88fa923f1d5483c8fe320f6001c08e48fba24623ec0988dc491f7078447d83d3123e190c3ea871925da077416352ed80a24ba2970c75f0ddd3e662a28562923f23ec1e983cd2246078408c8051003e4bb448f92e11f324bc697492ef8ae2472a7cccf910bb63e62976c051003e16648e592e9a5d2086c10f8f150bc23bca974ceb91dce08742f08ec8a5c30f4c056809b00a215e42138f1491f7046447d81e100a601447cf92cd9e22) (ReplayFast.packedGroup 6 0x4b2c63e42cf8a6a014402782cf0d8a06446fe85e1043a3822362c04f00a21b12167c04f00a20b3c362cde10bc208746f142cf879a1b1404d804f002649dc1678d188d8b030432e80350a6e147c027805102ca46cc1188dd11d4a1b1410e821f1bd51b161e6804f059e380a360c1c700da0b3c35ec04f079a0f4470b468989b210b422645318eea1e6c2974485a0b2199a20fc6930c8510660dc841f0dd50ebe29a8fa48757131c0a9435f8a6e1982165c18d018e1ad212dc1f70ae5081e30a8611095108160b280bb22d902a62df835d1b6d01b6054806d038e0f3415b8051040a375473e420580da178403682b71baa02a40e383cd043a3a12054c06d038e0f3408c82b7015a026c054821d084e030406b80210026147c29a84a3040a0e7c0c680d704b61b1c37281b902ca17846b642058a3e0634060809b0026081c102825b84b22432103d2cb04b502a60c680c100da071c1e68119056e035c02892c10a6a128c054820704b232e412d8f0c840f147c060809b0026081636386e5211606e2054c2b70a6a147c0c6811901ae071c02888f11ab63c340b2868904b101b60e383d1079a046415b887d00a2121405482cb00da08147848813107a3ada102c3cd07a2121410e82050436204c7634205879a0f44242883d10260874798406d879a0f441af806d107a35fa036c3d1079a0144036883d1e1101b60b2805b018200d4009801f040a1b14353912b00d908160c680c1006a035c3f487e3040e08141d583af20cd0d7e1af83d100a2357c10d8d5486bf19241e683d1090a10641af8eb6883319241e683d1090a086c10e8ec706bf19841af8dd1046236ea165c3cd07a2014c02892951d0220f410d8e74815304640e3887d056e02a41e680530042004c165880325290b2e15b886b056e21f432484d5059613b425442cb856e21f40e383cd07a2192466f80511e12063406084870232026c009807b1afe016c0b28825105a190c3ee879f0a560fec23f821d05963cc42ee8f9481530f441e680ad0152008400e841909c636cc275853102a60fa474d8f931cca3e3423f84ad1eb1106625183cd07a2121420c86c10d7a23c439d92c71dbd1cee055809b0cc2166415483190e7603fc40f83b110551cee46c83b111cd1af602886bc8d83121402891990d7b3cc477888d104363b1a242d2cb19b9106625183d1079a0a4c028821d1d6e234478443b58882183a17ec16502ba34ca15bc11901ee0bf212dc0ad0136004c21392771b66198212cc19b08fe04720f0c6090b59071e08c805300a2071c73f81e11d0e096c15b8259043639ca15bc09b002601f212dc053006a350c05c825b056e1aa403742b784b6014c0278de701ae014473f80350d82086c0818e73088623442f08e9907aa3a8212dc053015200740ad8e2c83c3071c0298051043a39fa0e3c05300a2013c0e382b704b607840c68df9043a38120f0c05300a207849818f0e83c30464060803500a6014402783d503c206e437286c1117e106410e8df9076a3c1a20cc053009e3cbc70283b591a2035c221810284b721f424281e107b20f5420c82b704b60464060803500a60084009881901ae063435e835d03721b9436086c702061fa422182c9073e0c241da8f8683c3147c0f046bd84b6106424283d50ffe046440c80d7056e00d407b80ab00a61cec1a78805088613b408181870d7a42c436191b104363b6a402c119090a0f540e3825b08321ffc40c80d7031a03040298021002617741cf88fb1ee23e2c3308279059a0fcc275868d03c220123ffc05300a200840098cb10ffe3c1a40cc053009e00840098c7f1c2a1ffe96a86608e77030401a8053031a42d40db82cd0dca086c7b886c11db6040c22188d0890b106415b825b038e04640298051009e3d747878e1b01ae12141a7835d25ea42d2242c053090a399c0298ce70152007433084e7209d106615b825b038e046406080f700a601440278133026a317420c8f0f1c36399c242834f06ba1cec7bb4485806a013c0298e1b00a23c3c06080ab0152026c10d8ee10552096493382311b063c7403690d921f63dda20cc4870ffe046406083d51ade147c25184a71aa6206440f882d03220fc4215861d037218f437286e10fa61b1c3d0877f090a1fa4103805300a232c420c8f0698bb00740548150856f071c08c80a900a600740ad815d056e054473342b78232056c1ea83d902ca096c02982b71afa316c6c2841990d6198212dc1c70232014c04d80130cbe096c2a084191a36056c0ae8c5d07aa361c03d8d2c98bb014c6c18c5d1ccd346e12d81c70cbe150429e84f11aa60c5c18c80ab0136346a6c3c0530042004c62e81c91af910660e3865f04b614f42788541023203dc0548021003a004c03581651aa605f482784c71b920f540e484189abb0c8497c441982ca03040298051009e3c1c70a8f8301ae06341f684189aa7121c25184a71032207c416842b0c3a212e240878523fd096e0e38119006a096c0358165109636f40f0805100a63c3c6ae821d1d4a095c79b425b838e21f46a9811901ee014c12d817d1a5a360c6b7c1e11049096e32f865d1b0e22fc8cc825a9abb014c0288f0f04363b826a9c05300a231746e58d5d1aa608746b74d5380a2014c6ae865f0cba02ac04d91990552086c12b8d5290fb21f408c4dcb8232059462e884b006a)) (q (ReplayFast.packedGroup 6 0x3c9a9c4cbf3091e2e3a9c3c6190c3e186c55e425b805a006c2a7825aa70b102c2069314a707102c28d4e939d263dfc2948e969d27148c2908e929e7b149479e4e959d2a3df42928f8094b718f430f861d14b547863ef91e0a70302cc28a537f8922126c5cd537d821a061a9bdc4f916a54de60f282c0a6ef13fc86b52d9a3660c8c96c537583ba42129b9c1e526214d7e3a1835682db06cc9af816ca58b1224962537184760b1a9b7c7190f014db624087830f1d4dae85093699f821f542fa8862a6cf17ac96f4f939f260f347d0536581ee121c8458642a6c703dc9b0c4a5242d4d7e36d86df200e19642f882c2a4833aac920535da30a1fda9adc431095d496e27b925aa6b3135c5e85357864619aa470d00711c14d562aa860ea6a713fc27b8c1ca6a313b46ad534f8c32187460b4fc583663f129a6c4e5086e119490b934b86f24d2602583a0a68f18649a2c61b17d1287e4fb8493143d4d0e2498c18a683262426f8bdca67f2f6426f8984a67b139421b933b809a012423546938d2618fa99cc32322b14cde2188bf2a66b10ac60a5333892e4bea998c4d917a14cbe1078596a64f1c84993532d892a0e44226532b8f4e1d126e2c2ad1b894ca627f8c18a64f17ac16050fb836643ea992cd0d08fe345295ad2b508a54c8e27c8666a6430ec42499320a20b122c2159104a64318f43ed87b30af54c7e15686290d1546fe8df8bfea63b126424b8972a6371df46db531988564c5e8828e36914f229c32053158c5a19da989c4150b6e178a988c2ad05814c3e215844ea2770e1489d4dcd9b9a1962986c1ef058d0e1e016801b070d4c2e06882a8a06f0a4c81b521fa43e1962984c5ff09990e1e1c3837904b54c1e1cf8572a60b125c981c0ff0bd14c06980897d09be2ee2980c4dd09c2260a97aceab05891eae3d587ad0e421dec97a82c4a5fb0a4c12f4e73892e17a62f48e72a5f712345e250fb864643ea97ac5f708a14bbe30d863e9f5f10047d752eb83d6490296ac0ff25e54b3638f87210ef619642f78450a59718d433d4e679cce1142963c49717b14b1627c92eb1b6d487690e845290c313e443052c1885a10ac6084fdf9fbe1592453c2ad114d4afe12685e2a533422c31e527780d23edc232846706f20424017525b89f2304291fd00f062548e618f8eda916f01b445b48b580da22d290ac06d112548261918edaa40b05041894e1d8c3a3872901c1a1069147fe014904ea38f0ab416251bf89222fc2867d0cf0c7946ce31283230cd146be30f863ea3531d4c2f151a581fe45b280fd01f22b5465e3289298a2df0c84850900f22b545b684e903d2141451e31985969d8b3b143fc5137a04219a2895c19f01d6054a739c63d0faa1c643ba8e72a20b39042275103914e190a87dc71b1c6d3ade3268eb6a1cf1f5432149118f6e1f343ea9007122218fa86cc1b302d942d690e8450a1531c5c1604e839e4a3a0c2928f28a12313dc27c8bec970f124424d8b86a11746143ea50598c5a464260dc4ff183540ae61d8c4b176630a41d884f31f453f9627b92f89f8b0d5c857863e9dbf10ac76f4fc3803607f27dcc5fb0cc13ebe20685e29f4b249c09d4f958626407c84d47f38fe618f27c6c3b110053e2e27c852c9f0703fc6db4f1d87223fda298c48901fe06cc2988db6815702ac0174edf81fe3b7a786d0af20493bc6900844c9dbf1874904477d8efa1c8471b4edba3de1902763c1f50ae53b163eb90a09d6f1edc3ea90a09d370c843e84e99892a125c5d74e8581fe114c72082c69cfb18b433d4b99892a125c2448b989ceb42dc3344e73889e399e2fb82c29ccb193430c91d89c6342a43214e2d89f21212669c30919a5387624891d8922f13ac48b4e0d809a46ba705c0bb2365380e0d381288dff065437f4dff8ca240aa435c0c510d537f606291049bf7016c92d4df3818206e26f5c19b1fc91a4606286909bcf02fc037414781be051a6f1c03b238d378621892149baf135c9014dd5817e465a6e8c0c91f5d373e1fa8b589b9709dc84847f180661fc266fc1d519bd20f6026883c90330fb440c473b83461cea6e4c1a3075501e606680789b7300ec6dc4dbd834a440a6ddc3230f7d36de26e923e9b67033c93b487d834621f2167c587059d361e1448ff09b07068c7dc4d7f850e3f0a6bec05d00be0c4a6b7c4131adb0a2c05a4d5f886e356e086846a9aab07bc1234d538396083a6a3c3392521350e0f385b52481346e14082149a3300a400b81fc8d631ac4000800b2375337e16c82129963072c1094c5d87d245924a1c60d05f51bd637a8056924f45d409e490d819e01fa483c413035219d428c48f9838a3f12478c0490225239e26c84e113010bf617e8d471c612366274846691a3189c30e8623189522fe5c580ff12e921f6079923890d70f6488f483d849620b62b881cd03f520ae2718825886e133240fc0bf07e6250a242c619090920661b783e09027162c94f480581e61324827480391f2087497e47ff869246941a1473b8816131c28c46eb83ca07ac49346c589d60e9a360c1a506951af618b8362859f180c2fe860920920ade140821080f3093c0238078838f186c2a289070c7d04662a2863f0faa1e943e386530ac501b615b811900da071c027805107a24b0435e8dfb107a086c6f9411980da21f40e381190d820f34167835f009e) (q (ReplayFast.packedGroup 6 0x504e0f28220a823126c569540d83ca426aa05c2fb01de183aa01c07d27e7027c04e8348a7ab02b4118804723560e7c04f802d045e45929bdc5b10b9208ba4f4c9f7092e27ca056c0ad0c2627a491091ab01424a4c8d5809d014213b4892937b2773128c2a0537b886e49de276851b099a05d433052758faa1cbc90889d4a47f0c8474a4b6985762da2892c04721e941064fe8a33092a286a7f0c1a7027528d61848125026927a62b680ad0c26481c2d885b70bb6171c2e489e8945b456c807864293d308bc0168223008e46ac1cf809d09da198493a84ed13d214f42a0851d08aa13424f4c51b099e27a45078fe11d8a28944fe848f146527a6513912513ba28cc8b789e8944f28d451684f3144d3f86507848513da278c15794029abb087c9bd40ad8ae202b25b8d3d50b592da615e802e96b710142134b55851e0842596c6670cda188458f832116e12b3e27c8ae494cb2b3c1958a64915b0c8481190b7062122ae5b68b5b09e62d92449c4270bc521e627b84f9182a45bc580410989ba2f02056c04727e60c64309854d240e16b446193d307ba48a491083790446093c942822b09da21e405680b107ca3f8493b91f91126042427683191156060407581329157478c0978309027e03c417f8617115622b45b48b551f1a2cb2456c8ad21422d0a456c7d50f1a375c59d48ab915622b458b8ad91f1a2c0a456c32106221cc439b87d70ffa42848119353185d22ae45588ad21422bba456c7d50f1a375c57348ab86420c4439887350e6e1f5c3c887fd2142375c9dc48938212121c27693ad1126311458d8c47247e4102449c8930e620c4c5918b1323aa2c22449c7d7281921e691080750632011c0319293281622dc03688b5115622b4449887909f23572a05c4ed016a49dc0a68461030150260a68180a7e70c6430992d11b03167c6c04f9189fe40e27c7c6692822199a6c0c6130632469c6c04e2d89da3edc017810908cd36062e393d50452088c18c854d0c26177433084eb2826505413381dd28122e1c2db8d8115de4fac5a14d81a3f61f5438c909b090a38b427b8ae8817b36047c88f331f1e02f41f693f306d60dc494f8f86a813503c601d40b2812300aa0ac06700ea01dc129817b260e0084a0a80b4a05740ac6235415827a0c240938134a827184c18c866109d612a2a08d1b30642292c27b8a48988719b49358c3709ee310aa07caf117d60abc881540d8c862faa73ac60d05ed30761908e7506212e6660e8a94969f2e645998b4f092a2daa5cccb990932125c596540b9766303424a8c46a813126424b8baaa8030c84a00540786420c329bdd2c31dd92d769bd8b5c958b0afc86d4a59958a0cac52c540586460c84528540386420c3485b866ca8032bcc27f8af4a7ff10ac58053fd8e4e1fe29fdc68916214fe61908878a7ef13ac8a040e781ce03a430753f5857a0bda9f9c3df276e01ca9f8d04f02f94fbe27384caa7db0c1417b53eba1360c8480f53e9855e0ab452553e7a6f62b22529d31114a54f9669d90a0a04340848d953e3a282139c1f453e184123fe29eac31927aa177412f53d58b3207cc9ea854d0b62103403483190c2617242cf85dd0cc2098c27384ed02ee05ec03a83e9004200ac1c280b527c2466c9e753e18a2606ac093854d0c260afc9efc6390c1d3ca627b8bd49e373d2c7b08f691e02397478d8f2907de032c37fc1c50dfd2d765968b5d16d22d5427f83b11ec14f76157849722054f6e03a8182a7b318745e64917816a01d448b53458c7e42849a253d786421fba8acc31f22b14f5630986c4a7a713ac3304ec59d8a435a37ec6fd0dc14f460d293cf895204d2716cbcf17ae38b45e14e1789d63fa2508ca11093212344fa4a119422124c4f94e159c2e0f4470a536b83de4daa41dc06d10754f363108c24a79718e493e53c989b229fa9e3c42d08562d4a821c4a720854f161c88b82a7870e445bd51f389d647cc33b5337885a4cda34cc4f10d314f0626e8bbaa35f1c843ef91aea77f40141b453bd863a36926adc38b1ab54d9e9b385648fe718643f953bb89f24be20c2c1850fa5475624891d4a77319ac60a53b78e961a926e2c61f1b89296e3ea8a5aa7274e4c38b53b5a00a0d929d9c39116f940a6311843109fe40a4811539f9cfa4e7c28a53ab89da4eaa9d8c4f317994ebe156862b0f794eb609f8180a757411430293a6a24b13dc89253a99b7640868109310a74f04342528466a74b14947a3537b89ee4dea123c1ef0f96091c38887aca7470a2c80a53a1a48e0b0a2bec2090af94e7e80a84131cf94e762058514a3cf13c48f38e7ca7370e0c1e348d5947e235451251d58c3a47529ccc0b1084d4e5e2db84f126292476059828b12394e563198678a72740442585053809a414c1cf5383a70613429c8c029005a11029c7c29925b54e36050851aa4031edc3fb86669fef18749008ff6a7130ab480e51e98c3a47a297dc13f02f9493e00c802d073d152e309854b249d47868f08721058217c42f591d8a18b10b486248a580da2292778c5f70bd63bc2549c61f0c362a4a601cc0309362e4260ecab3092a29da5f7c2ad0c3e0b425cccb9916952ea614c83529733126c5934a8f951e12645384b8996b62cd481c8b72970f2e245cc8b8727112e265c492fb17512e265f78c0109262e225d4cba9091630729c5ceff043a) (ReplayFast.packedGroup 6 0x27c1175399813a4e62a0ccd8914a63c6a79ec0d301693a2679e8e888d0b02bc3425417a82249da9f8c01702164fc29b7c5dd240d49de2a685730bba481c2d6837904fe0fa4794c0a1055102f6309831727a60c5c30991a70179379e01e8de6817b0c5c30980bd0cc13a3e7968a531b13171c7d79206817b3a3c010936f062e0a8c131836505120c74971823109ce07740ad830121320d340be809d016206a409884270b3215c48ef85a7170e16dc05e941717ba2fac79492771b11505e9c387ef0c7a2d743ea4893813e02cc4495411a4ce500e2a693fb8bba16b29e8c1a1209d4dbe2738e8f26de042c9e6d0d1157d4dbe2738e8f004205f48e7904f033e4f3a8e7c029239d4cde6c48f9724ef37547d34e8f862e184c7478660a29b0de401750d386f240667d783e895ef406456c849915ed406624b94109f370de42b94f1b9f36481a747c021062e096c2738e8f1e363e6e2a6937b1f1f006401693069e37008418b825b09ce481c747c3870a9a2afc98383e900323a0e059822e9897035c08e4abf8a9a16b42d885c714a70e1c1f4425b8546099a035c3f71f35008603583170c26469c03583170c26096c2cc88ab09ce13ac584838b008e48841cf8ff3005a00842a7837b1aba01d4151825f06ca088c903831d0b6e171c92c8337170e0afc307861714a62afc397915b15e1294e3f786690fee1cbc3ba915b27f62bf212dc06b062e184c9e9806b062e184c12d817b0cc1096e03583171156139c12d807505460d9452992e306024f441a64abf8e4a1f5431e8b2318962afc621c2af20312d7638c8b11a1362bc2529c0b30522109c8ef425b808a07dc2a8825a91570c5c8b142ff870a0fa212dd0d3008a07dc01694170b6101ae12d84ed00d6043423582ff0c1215ca17fc0450c260bfc12d84ed00d611ac21b914d21ea14f481d807c85ff096c17f883b89da458a17fc25b09da01ac2cc817502f20c64235846d08521814304860d086e10e424385730a260f0c0ee804503ee434c0e588cb0b5a0f742db85db0bba0bfc18e88ab1076311c5d98a3f18962dd461d8c2905320ec42798f3a9077310c3fb87fd0e321e343a4883b16c621cc5b5483b9076426c4398b109157190c3e087d328321dfc45542ff8a26121c17f8f1b05ee294c5478c4717662dd47418e8e951f4d4c60a84f9185d294e28986430faa1c645298f8f16b9294e84d8a5285ff0bfc1844a6b951e126c535483b975228ca38dc83b17524852333c71b0581096e035927704b613ac33384870a8243d481cc04516113cde2db85ac8ccf01ac3338b098a9a15ca333d277008a07dc016866691a323449e642ff825e0bfa333c25b09d649dc2cc8613008a07dc2a88f37008a43d429e84f103ee00a486981dd08823f6c2d686170b6e199c584863d1876312c6068b23176630a4216909b26de40e279bc04521ea07dc01490d303ba13ac9e981790a7a150427885091e6e04cc09493370396073c022940305ed3cde278804503ee072c0e790d303ba0c240978f371fb64cde30b85ad0b6e199c584863d17d5199e24286670fee4cdc38c909b15f92c263ea87d30e321dfc84d8b2115fe2b849728b08a66f1fdc3fc87190f06426c5838b1f25ca2b7a79bc60528060bfa567c28d0421096e12d927700d616642a685731e5a2e1c022807d013e49e49f980cd013a43d41f2922903ba434c2d685b70a3612a4a078f05159e4cdc79b91fb16853cde3ea871903912b3e2548ea906422b3c85087ef0fbe0c843a489dd284213e479b8ad4a8431fbc1908ae89e6f3cdc85d49dd93ba13e44ec520d8c4a4832458c47f1161507e591831f157d096e12d927700d615342b98045282e3cb2a0ec32106a9506e5d49247213550663ea87df0e321d241a9909b05322792a0bc07d280b02841f44f2d8a9a481c2d881cd26f5096e93b806b04b53c16782821d1e594e961f39206a66f3cfc10e8f169d533aa47c083511e7d3ef657783211f013e3e30c90a11f7a3e3a79bc5251e620d447b983cd1eed3cc679883cd1e6d3a0e7418351274949de2a692769edb3d247b586651ed94cd699b933517f5416e988905b24194fbe0a684cca057144c815527780d615cc1298b7094ef4284538c7d50e32426c5614a6b94d629c424b8a768357049c0d5406b8b3201aa924c2ff063a04d407b935d0cd1449631b8b690c1d2996a028a6496330c845204acf963213e458341c9a1362b3c56440ad806a015a035c0ad0462011c92480ad0462449403584eb03924ee491041c980d613ac0568231224a011c2a0856d1aba00b40e4406b815a08c4309806b244246ac0509293086e08c48d580a1013a49da9f3c1e51f2901ae05693e700d60c2411891ab013a13b42b686131aba00a43308179025204ca9f3c06b061215c45c384a927ab3c9c10f8ed4a587380c0994d5da6f6481a445cd5d25863aba035d3d5015a08c48d5809d0142146c9f3806b1116459411192070b6e2d0c5f593ef163250560f293eaa7df2fac43c8b2d0fee1c24a0a488b815a01ac9a287d50e12222c3f6916504465052445c88b27a94f9e21b93ee911702b411891ab013a0284276851b016e0b245c49165268a1f5438c86130446481c2db86610fde12140ba84cf066650349f3433390f20c841928b031616222c1994b8983ca503a455c8ab171150560f282990485))))) (q (q (q (ReplayFast.packedGroup 6 0x2f42b78b0909ce2dc437c926720311c6e5a78a7123f51afe05e84e700261afc1bc86f88d7f02f4273801300421afa37ccd81240d1afe1cf8d81240e0fa405893f0871b13e48284245821a128c29d817d10fa119a085c321226e426a009c613004202f4a0b8013090e0e3408593d30d7e22d412246bf817a1d6445b838d0026121ca0b80210c26042c9e982458a9a09149599217245a012c0b883991056150428489fc82170e3400994170042121c2a686bf0a821c6c79686f90bb6042ca1549d98b9250a42f14759871a1d6411c89d893fb38b48e9822d13c317242d649d9804202f4a0b838d048a1d661c68013090e505c01087590d7e15342b98f2d0a7613c476285b70b5a434402486f88eb30e3400994170042414c35f84870e371c6c78d86f98a76131c0be46bfa8225062336c61b21050e361c6866d0026121c08692168cdb2e1c009438d871a153455f8572871b02f40098021071a153455f92771d1250646ae80290cda1ab6086817c8cdb121c0b8904f033e04d21c6d41722c5004e2cc8012864f128c29d43258d7e040a0e4c2af039108e6086886480272e2411c8013282e02f40108245086e356c11c8021017a505c00982450a9a056c192838d1e5a0e1c193933d0a9a43442d68f2d2452077421b854d168619b458f8adf05322c1c1d885710bba3cba1c6c54d0ae60e640ad8327086e2d0c78c83c3163e2b7c0f28b070762128c7714327878610dc51e89e313da27f431083210cda077c51283b11e7a087c1a987430e821cbc7dd915b0cd209dc35643258472008405e9417002609142a683250ae60e3499e942a864b08e41cc80bd00260084a0b82450a9a056c1928326871b176c3ac43258c3207941924327871a0f0c8a6838d0c3218f43ef87490a3e27844e986f903d23bc419389d90762087c79e8e0b06ad3cf62518d849de3186431e87df0e921bf610f83528df31864192c32525310e364e8916d064b03dc43242458a9a2afc2b992771d12362490385db0a7a1504230851d034605f211cc54d0df215cc00981dd0a9a147c05e815b047209141928a7721421f7c3a487d50e32186494c91031de2010415982b115c621fc5688ba921760e3434383270dca01540dc4325a1421f5438c91ff286908e611c8245a492283211cc51f02b6485479e82390cae42843ef87490faa1c64384909b05820ac414c90bb17520924122818f064a1bf282ec1e921351d662db905d09091be61c580130a9a505c05e80212822414ca0c871b1e361be43ac924996862bbc7d4c3211a9b0794a0d475993c627b44fe82af147a05f409f84c7039214f43988415144a1d647d446f98a3e056c8fd87d50fbe1c2438c8749242a3cf411c86571de20a6485d8ba903ca1be46a68245031e0c940e286fd8176089c37e81b89de30c8484d916f04660d4a11cce6523f61f5438c8ef1213608e48b74ef195c6079477882c0a42b279c8ffc9d5229b45bc19082231e6e1f02009c01317132e245074e8f8c9e194458940138b32004a741c5c30b590536119915a80db13dc50340138a9a004ca0b8e8f00da004c05e9417168605348b282231d0628320a6cb430a9a053421b8a0d15de3c660f2866d86424fac74d909b044604fc38b85ad099a3eec2db84f10cd93a0ea0a8aee829b0e6c8ff406d80da05326afc1cd1d0505362a685730026505c6af406d817a505c0098f19229a01b490a916480db02f48fd87df0e92505c009806d1e3245341cd91ff07ca10dc034854d004248542d685b70bba176c2e4848509e2053426652158446079490a523f8cca3b2a90ad16f15d247ec3e9877f15da2b44572910309f20ec493951ffa79a3a228a6c0bd282e004c78c8f3da3f61f54561871928193c662a68f191d1f15cc6afcd5f157f2afc9338e8e9e33279c2b88f191d1210dc79e4f19a40e16dc78c87c09e7b279c2a68e891e323cf27cdc22322b53cf68fd87d31f761f0481f85b709e216b42668223027e49d278cc32113a93a2693b90d293bb0c845d448d5977e13745ee41f79e52178a009c01303ee2faa468d1ff045d07de2cc854d002602f4a0b80212822277407b871b03ba3cb40249095279a43440fb85ad039e16dc2ed85c91e3212a446884f126ba2cb2468c0f7099a181446888d51d120c24095924891ab278c50d8a3313da0c8446a471b8a9a1c6c78d49dda822153400980bd004227747968d892846176c2e4817d1e331cec90184a917ba2bbc91f8b429d133c6479382351aed2776a08854d002622d40108f1b13ba01a400c8d891e7a506238dc57300962772036d21500da4fe438d410982122f7a529c069229927767cd930693770c8c19089ba83930c841874013802600b400d838703ee3c6a009d4170c26004c33088cb1e35004ea08942d0026503c45b8a5300d215340108573260e0064a194013a85a02f42a694110042004ca1185b70bb6121432187d31f76186433481dd0faa1c6425481c906422774a1082991d1150d684d89d0a847508c0e685ac8027294c034854d0ae64c1c00c80132867012c79ed4230bb617240be814d829a3cf2a18c049030d50be26e8b36a85b50447d7540f83ba503a794c0b31e5150ae86885aca85309fc14285aca8231534a088f1b070e177498385ad284f0064a12c27f045d505e27684e7017a505ca0cce8f2831508e2f185ad084e) (ReplayFast.packedGroup 6 0x1a72a53c1eb180d52960f589b2a947187c8419310a94308746474a2f83d607945174a8b951618445e5849916f152762fa82c09517121c07b8135027a1854a4e8a8b0c26184430a8bf317e252845fa941315e55276308861517e6187c31f87d50e32527498847b58d2e1ed2a50c2df0b8a4a42a4fc6110c2a2e1aa4ec6130c2a07ac5f84bff8c2618540f58bfea22344449fc54878b6a521aa4dc3d707b23372a4cc27b04da332aa4bc0c51bf927862fe89e0a92b196c0d4853a9803187c5ba49ad935a03fc6005493884a150274cc6130c2218545d28e99171552463af83e0a91f154c2d6541383d64f922bec6290af9429e8539412a91b03946e452fd863e3ed41a9822325f9522e03a8266a913185418c91a6a90f07bc9b354858c1e165c8249484a28700648a15485851a0ba4107548382821f42a40c1eb26cd51fe2e89314a53b0cac30f8c43253a4282a3ec4130816470aa3dc4eb09ce2f3a6f4c1930316065c6f4536b8c3216d49b554798c2a1394330547789ee435aa3ac61d09e63ffaa39c4a308d951c632f8262a8df07ac4ef4e83809611923b9cff508561dca713c32b056a0c3269ec5531d0534866908e271a7943d602190f4a8db13b4235546b8b86470a73ac65d0cb60602690c1651a792dce0b2815d1a412b363028e7494c72dcc566832b14c551a60c780c90d7538ae31482091f1d36b620183c490d34b5c4344d4189c21eda695cd2b02c205746a04d2b9a5605947154d979b2e34326c6cd8d1a01366e6898d9b02be36b26cfcd9502be369a6cbcda902be365a6c6cd8d02be367a69ecd3d02ba349a713c1611c4d519e0f581e51391519601b80568e271b9c3895463842a08441729048a8c3037c08e545f9fb6472aa2ec0df0291516e18b8182a8b349f4117545788164a4a1bec37d0741515693e9000a8a717841b354518b0e183a6eec18f1bb9513e23b849ca89b00cc02b544b8c3e1874536544989d2128c09e853b026a119c1809447834e3d8a9dcc4e927714bd600b92f4a88b0ad41874d2380be017469152f580560e82562c02d00562b12887c18d221e046a3e5d2f50f95455e18c93f69d2b03248ab4e939d263a5249cc939041226aaa21c1d3050e083a88fc3cf223d51061ff83f30a5550ce1ff85c0a2a34544a19543f8d8e1a1c2198c4aa87b138c28384cca6d30a3c10a5367a6d2179c9b35369a6d218faa1dc0ff09c217a290cc4f324311a5634a8dd2a8730fb420e543781ee2362a1ac4f125b550ce16882d503320472946d28d204550b620583e8a85716dc3e054239f5e171c2d554218b8e16b2a0fc33706cd506e32f853ca1bf0c5486f5419809a294a809d0130961416e312905aa82f12b471d52a18c4a4a843df416f82de054aa0ad049042550462c983c0916b00d406c815d0182052445a805699bf337c1e3939b005a0b9410952b787f64adaa07c067050e02d29fcc3f506e20eda9f8c0d9031605228c5c3d72315076e11781db0b5537ce29181911be54f360758dc8a27f066c89f53a78a6a2d6a9d0c0cf080201ec00d83e8a6fb15342d65371a3fe1d0a9afc5c50b5920962728824a6bb12947e853378412160293fc4e7228149de84e8e411b6d39ce26e8e72a4eb03dc97952158b6e4852924c15b02a148b696b941c886b035c21a8482a42b0f742d551ed89da47b28ffc72f226d47c6295841523bd47be0a090c0a37703fc71b514d89ce400a89bc2af061d06160c28dd2a11f03040db908f00ad414e2769002a0a30c5c0a8502ba3664ff47fc50198ca20abc3454fbd88fe1f8a7c7c2b5063e0b427b6c5c5240d3cf63ba8ff49e3716545aa406b89e201aa78cc4ed274d378e05d8de29d1f19347474f0589ca48b2778c631060a2032340c05d0d013aa60c68c4a9bfb0f5401c80568fc737f41e88fe30fc6003c00191ba9c5b38b4744c653047e49fc9af4e2d8f6e1f343a1900726e20d5a6c4c52b2476408a58fc4e3163d36063168677052239f22ecc6330bb219e26adc425169d30be07f909c980740142f14b9980960e7a5c4c4a311b12dd68f7863e96e317348f84b5d8a1646425a7c33d067602d258fc5070a792afe9d0941c94e306cc26f852c94d716b46bf8596947b0b8430749fd824a0bea463c4d9118d22de093813a8157029405548b58da21a7237cc17d249a04ca35fc1a9069114665bb84dd16f90cce2008426817b29ac5cc4021886e10ec82740138042004c18c80bd09da4df205ec599116e008400983190df2099c35f80bd09ce13ac2a68d891b02178c9cc851917d62d0c2548b87066622d237cc6f9116f004c43cc31922c51be627586bf09ce2fac37c802102b617842548b870a262a3c99b46f98ae2004c18c9163017a13ac273801300420c6413282230d7e1be4914837907d202c420591f909522e1c8158b431f7a4d4c43c8c2e9057507c5ba471b84363bd235fc0130632458c0098319017a008427384eb0d7e12a42898b870e36077441588b58a9a2dc46c092670bc63db49cc91f88eb315447c7471b84ca4a1476a821b1dfd1afe27586bf1612077441590a10faa1c6438d909b15ed1c6e05e84eb0d7e2c240ee882b0eb2153c38d84a9066713ac2738513017a0c24164801316e2360437c8223250a499c7d785e32732109c8fc80b71e0a0ccc754482b98062d743ea93470c791d6600986bf1612)) (q (ReplayFast.packedGroup 6 0xbbc62b4c61801609c406583ef21e5317e9428d0298b304bc1e98d1298af33f40c5924d19f53156905913698a70c6480045838b12160a628c31900ea061a627cba9248e4de25b7c46723da48ba35bc0b516e21adc8c84a658b6a283a531cd211b2127be5318b21063e2af24f2cab916de0c7c58e49d193a229841958aca93a30c8c1908a4c937b298c1918321149d26ee4dd89bd13a20cac4f749bb9376273c18f89e4905729944154ac98c822ae252fca5f06562b2261fc0c1036d2ffe27393ee95170dfc8aa441d87de107240fc411103d22d6309911a903f3c6c2ca802d078d1fa61f7911e8fb309ec40f46c981ae1a321d1c05f1b1d048e63f8cf28123048c048803705461f641d18415018a015c34d86c30d9231643088309116a0b246268a8b025e314c3f48c4e951722d4626865b18c62a2c2a08bfe916b184418482c90cb604c40958c63189e150445a8c528d930e8c06287d90d9122d65ff818d023d0e8e1d187d98122184c30886150bc216843ec821b196a164c67387f1879a53323ecc6110c26168404882a304620f541ec83d10fb2184430985a10c2a086c3f88593073a336a3f8c611195632dc1848131025e0b246368c772392323a3eccc5b0b26086c62b46c984621f621d1c3a30bc231821d1c2311b2d0dd6021811281230a741518091018202e464690b118a5024604885dd0c2618541ba839d19410dd62fe824b0b59093e025811281230244091c24f0bfa4fea048c23105460a742f083750072024432d865d0c2a048c6308c5507aa092c95680570d461dc46e88c650746104ca1c8c5f07d212ac2638c510306062c45a88f118990e8e84b8c668247024430986110462048c1ea85a1194a092c69e412380720e8c0918ca4874700e430a80570fe21a740ad81650d4e23c48d68c7286eb00e46468c9921620f546298123a18e46b2048c6130c220a8c1498d190122038c0728123061204c41648375194e31d4642906d1fc61a8464d86130c2a0f641d294ca86eb184c30a83a50546184409183090592024408280e501c6005c15286c907460dd46448c7d20da3f8c35085e129365192364c0c1017201ec629437582460244098837507470a8c308812306120b24048813101ca038c6458c6b19064324a3243758cb60f5c2f0854103d63a62091c1230182324a091c09101c6184c091801d00461d4c1f5802b002e184430a813b18d233441d18ccd0d920f541ba41238162024407186131a323274014829d024606a466b8c7b187e333263dc6130c2a0e9261fc09101c603946438c93018231ec06a802b0d921a6c35086c30c0209640af8ccf18b20f1c1278d3c8d9337f42f08cd08c03064c7f186d50dce04748cf8148824717ec30082f9041e1b22048c5e1012218042ff812301ea18440d18c3f0cb6185463cc53d0951024661f86131a3200a414e8091024a04bc1078c9d0d93086c65540918c26346461f801d00461d4c6348cd30056005c0488ca507d6184c3088615074632841ea83751bf9024606a8613187e0a7400e80230ea631a466986c90056005c014861519020e8c04843758d461dc487184a881230fac3098611052617742d08c7901221a6ca32821b1bfa0f44657859319b5024630886130b420fac2fd86c30e961d7410d8cd90122102420785931966464465c8caf10320f545bc84ff170902462ba85fd0bf64cbc164811b0122066c0cc85bf0fe633bc1e8837499df184c30881eb175d33662ba8ce5197646f42c98cec98f315d463c8593043631da640cc3f003a008c3a98c6919a600ac00b8c8119b21a6c1f586130c2218541d18cdd0bba168467b8575237a339c204840f0b2633bc67a8cb5033609ec9384cd98056005c30986110c2a519410d8cb5074616842c98cdd079a339a669c0c501823262634c6110c2a108c2544c3f8d92184c68c80d50546329c01b8c3f0592049409c8c8318d2046c7f186a118d6015c06285e119e531ae01580170c2618541d185e119c20f546794c698332086c66c82dd196d30fe3088cd28d93121c00e8023054a0a7415186c9187e02d40918134987f184430a8423170d1b26243865b0a821b2251ac0c523291b2624386131a3218443648bff146a32725ffc6130c2231a45ff848d03d630fa634c6130c2218542448491294d1b263098a8b18d631cc63485290d91534634f8056a99f4a149418264a99b0e7466e52ad805a006c95654cb818a51946fe8ca0a9931ad448f94c7801e0eda525c3210646292aa62c0f102a12c661918b1896a32a5c57f831f16a1530e20293990a35530618282f4a97f12eca2b511d80324472a5ec4e1177945fe27c84809c4310ac246844e9b3b19048078fb49b370bf46cd48898c9e194444448c780c6019c8bf48bd918e22f2434c8691b75363e13a868c957f0abc55f4d8b9b1e362a69bcd371c4205846ce44b1886212c26cbc0b90fb134e60b08d389a5b34b46cb54bb80d2019c2d854b982be06e2845c1eb2116428295fc5c5257e4d7aa5bc02d00560afaa5ac4ed11554d56319935496972d2c26f895ca967195ca40494f929e2c2c26f894c929f136c26b894e9d8f0e6c76354b184ca52be066807aa95b0acc07c82c2a9574a1416785ac98ff0f446744c7998f231fc63e80c5237952a63d2886390c617d42b34c799902178463c4c9b994a178464d4395872a) (q (ReplayFast.packedGroup 6 0x19c633885a50c1d364633b86030b55315e0ce8c5705be34226a9c69f1bf933d601683c28ddb0644657420d838200b42ba8cf505920834680827b04161bb434d8fc91a2232246fe821b1a1633fc2b8914299eb00a408f81288b7f0d2c33185be99b309ec23f857919b1317e1f983fd07f234446868d0f00d21f9a40fcd05051e16342cad2790aa9003e0cc8c890b2a31ec34d869f20d21b0c08d8007001e319c68b881f1a1a0fbc3f08c930aea317a63dcc89189a37f468590db00ae0f446868593078516560cc8c89000200140018037023633fc36686c725061d5c2ba87e11a1a165468b8c6787e609f483d491f9a12063c67e46f58182015a100ccb307a232241fe827700be025c35d8fe30eae1bd410085791a02346c1648d9119f211fca63913e8403017c13b83fd19121aec3ab87a10d360f4410046f599121aec3ab87a10d360f442ba8201a1da1f820d2c91f076d062610088f8823f047c6a98d11034a343405883d518f5047e6a98d11023e0694633411f9aa63444644811f1a02062402e8001000e33ec0cf81a119f2342437a91b08313062468b811f1a02087467a41899aa6344464481a51a1a047c6808189016209ec83d869f1bfa31ea838c7b91a0932260648cfc834b354c688811f1a0206246448cf9034a067c0d38d0919f6345467e827900ba03241e88cae9f9f41c402b4f1b879245e2644cd531a220fbc08f8d01031233f40648f1b08fe34540d481a31a1233ec92b8279059a322278dcd531a2233f41f780c90fc5323e1fd8d0d07fe0fdc6474d53823e340410e8ca699bf030c6534c7ba292342a636c0c719f9177e6358d088777164c108411f815e047c93c821519fe31ec67c8d0705ba0eea08fc1890aea16342c98d171a1a0ff408f8cf9034a067c0d38d0919f6345467e827d0cca017406086b8823f163468b85931a1a0ff42ef811f1a2a06a41dd45df815e083c0e58cff1a0e177c2ce83088bbf341c10f8d0506ba0eee2ef8cfc823f343423f8d170aea0624164811f0d9a1d5c1dd83bd00aa002c007868d04fa09dc6368d0899a713a423543bb88fe0eea2efc0c11a12062405785df0592354ca21821519fe340c2c9858d043e343468b8d0507fa324c34f946507a21d462f08d108bbf030468480b1189a177c67f821f1a0a341c2ee8d170ea234342c98cde8ea3062413e83fd0ea211fc68a81a319f6495c644c05d0d191d4648f907300be1a0e0058d03077a15d494245df818202bc0e5929724f234342ba858d1a2e0ff48de92551a15155610f8cfe83a7177c68241178592083a00fc1d31a06017c0e58cff19f23c6c146847f1a2a06a40e08575189a322400f85551a1e045c68880d1043e34122aac0a1041a074c0ea828d03521554016868326aa0d32341c4c324c5007e67f8cf908fe34540e08025003e02d4202840b1a22343c08bc371006e43dc3488751022e1a0a644c58d03a6340c0e58cff005a009400f929f1a1a11fc23b8d151a263f540d48cd31912034a78dc1d31a06072c67f802d004a007c13b8d171e363f5468a847f1a1a165494f4f1b84ee345c1358d050b1a334a74cc1a5025131b66368d029b2f09bc13e8d051a2e034420391009b230a04941821518f633fa6c7c3ed19ef0dbc1ef4cf58bba3412679c575050e340c02f82811a0a0a3c68b826924f61e843cb86e10b7e02cc05786630cca345428d851f19fa0d440de491983320b34004907b211a1bc4006820a8013001c004891899df09a414082831a0234240e282cd19b3082c379917a8e7b0d443d086e1213e1cf416482e3066233e467d868d187e035492442ef831a063c67c82ef1a11335e28f81bc99a703446888cd30436340404f8cd91a1a335c1084cd999fa063402f80d11a2202dc050809d07a21f8c23f94651a2a1a6c351869f0f421dc464982771a12345c33a90e30a35335e01680a1078d334e1f683ef19a3343c9148d0c996b0d7489c475d88fe1d72659c19119f932be1f88fce994f17846824ca599fa013c05b8d13027a0b8c16f8d011a1209e40c787a1000228d264dc18f04de1e8264cc5db01a5324e02f827520f5013e646804e991f343c68b858b245132360978d06991709b41398d052216340a644c4070cea14d428d4c6787da319c686404f87d6313409e82e705b6013c68883ef07e6343468b8c878b164e6a027c04f190b0344682813d05c6320610e8d00809f049c0278c4d027a0b8c17382db1a0232046868c8387063f22640c3eb07ea0ff46878d1700d202d41428c7f843a341263dc21b18ef341c1718d0098eb436c9284c739a0e0b8c67c4c63a0f21daca1c47b98bba345a3aec12919f113ee10e8d010396032c3ae87670f7241e43cb83fd07a2108427d8575250a49e4681828d24f634240cc8cf9042631861718d0689f70f441fe87e121ee0eec6308d0f09f6318c68a470784ee1c1a1c2c27f0552092c1c28cff043634021c2c5e1070a3442636d44318d70b74683438584fe0aa41268385189a198425f8c6b01620fa2635d2850c0a170c68b83f30aea014463588051a1233ec13e805d0b7a1cfca348cfc98d7441c8fc947d232131a61648d03249633ea633cfd91a1d318e1f78c670f7241e41dc836b06da318c6854c6784e20fbc2de4c6599f6062c67e4c63a8ae131c67d8e0d032a064c67f8d0919f2318c10c8d0098c7) (ReplayFast.packedGroup 6 0x8442c39124844f102c0d8c4c707d1045e00e8023023e02dc64480b5080a3442077c02901de34040d8828d022e03bc68081b1051a022467c819b0bbe343423f80a919f603cc078808701aa00a4626913f0d9a1d5c113908d00be01840058d031a1e0ef42ba82170b520bc43074227805209e20d8c0ef1a0200a468481b1044e31b4682828104f30a3c2ba8210844f342411385df1a1a03540448cf9036244fc36687570d8e03bc680819b08fe02a467d80f1010e00a48468c930016340c1de82870aea052c10b8d1705f218d433288fc844f177c68680d5011233e40d8913f0d9a1d5c36380ef1a02066c23f8087044e42346498682844f02a467d80f3189a31b4682828128c615d414741b181de34041138d0518da0b240448cf9033600a41098cf3041d03be10e8d050bbe34340d88d170af209e40448cf9033611fc043811f01de020c004891905921eea13cc5df1a1a022467c80d504fe0a0c6818d09059a09e489f40ef843a341433880ee83630874682808919f2066c2ef8d0d08fe021c06a828503621ad40a5c05f00c2340c2d38d0e81df022467c80870336177c686847f01aa1ad2054c14b0152345c0778d01011233e40c9805d0bbe343404380d5003a008c08f828503620c2c05a80d11a220fbc68388b10d1a345416482cd196a3422185c0a91a2e022467c819300ba177c686808707d6103420984070d76343c68a8d110eae0dc423f83d1076d052e68280ef190102a60778d01011233e4054814b1a0a31b428182cd056f1e54684414b815202cc2ef8d0d01de34042bc808919f2064c06a811f04fe0a0c6818d09038a33bc18582cd19b211dc6e585031a2a344c3778c890da234441d7814a8153177c68680ef1a0215e40448cf9023e0adc0548c6d051e341416687bb9a121eec68340a981de340463f808919f203bc68085031a0e0b3468485df1a1a0ff40c9808700ba427c3cb82b70af2047c05445038bbe319468642b78bbe34341fe80ef1a0215e40448cf90326017404380d505921a34147c5df1a1a022467c80d5003a008c08f80b7191202d46888405080234546f58d0e81df00a428180ef18da0adc68240ef8a060a3c01480ef18b1322e20285350a290a3e2ef8d0d003a008c08f83fd07f60fbc68b8d151a220a3c83e881e8a0700a4281828d18d6083a379c6752075140e2818d090b0e163437985df1a1a345c632c3fd18b3022467c805d03262d6606a80870d191bce2ef8d0d1a2e0ff40448cf90326017404380d5005600a416482271a0a31b410794430d6602cc68186d10616052c25592628bbf022467c85df0de6340468382cd1a120b2408f8795043a34143ddc35d06851e561418c7e8de7164c37946ff811233e400e8023023e45f40688d0922020b3468046f380560f0a2efd171081e34540448cf907d6066c2018d111912035404384091a1e01843464583831a33f213cc6f311f1089e1408029022d03be1648212811302240778d17050a34141478c8081df09e40758cfb00ba03bc0768087189a160c68282270bbe1bfc2c28d0c8dff0ff4359867199121d422efc22701d633ec13c805d010e177c28186b2844f03ac67d80890b0634141418d0904fe340c18582811a020714043907f044d160e10e8d01005203b40778c4d1a0e0b8c109859128a109e60758c648113022468482790b0634022e0c2df1a0d160e10e8d07231e3412281cc8919be3442044c0eb19f601740438195011206c428183eb0822104c20686bb1a1a34546878765095a2d62281c08901de03b462685830046007408f80b5011206c40758cfb04f2340401585030b821bfc68745c1805602242e0929f1a1a06c40758cfb00ba021c0ca82791a0203b40778023003a047c05a85030d761d941b8811f189a0f8425587950c1e169433847958cde14722e0c089036203ac67d805d010e065413c8d010056008c00e811f016a140c35d87651a2a1e5468784ad07c20dc42e0479599f61bfe2d386718dfe340a281c5031a2a0fec2e0d29f1a19140e08f929f1a1a0fbc68884250b8a146a0d8c01d0046047c05b8c89016a101c688408981d633ec0ca82791a02021c06a801d0046047c68b85c1016e322405a8d11080610146868d150af2199404487bb286502266448d11080a34542008d0f095a022436a87950292140c0d88cfc8b83345c2e080eb19f60174043819504f234042ef909f0f2e00ac3388d1518b215e41e18d0c98b3199404394328ce3177c01591691a1a341c13c8d010af203ac67d805d010e065483d869f20f231647e745df87fa0fe466845c19a2e03ac01585df0c6617041f983fd1a223f2468645c18aea345c67d819500ba021c84f80970f2e1b5437385c10cca3454a3e819501aa047c28e851b0956147c0a58cfd064206f22efc0ef01da31342a9860e84f33184014820e810f021c1348029041e021c13c8d1704fa177a13cc08704d200a488a40879a0209b4682811f004609a484b82791a12007467e80b5191634441398d0304f6345c04a8087005600a4626900105420d0c8fc82bd0cea19c42e88d1501de4a7c67c8fbd1a19425e00e8d01191634441398d0304da341413c8d0904f6345c043826901aa047c62684131a2a425c1a6834905920af467e834f06ba1694292940b05e6443c67c509784f6175468b4c8b84f6345c08f84071915)))) (q (q (ReplayFast.packedGroup 6 0x3c05b87a120f61b843638051004e33e40cc800f003a047c68880d119fa34148368351022d0146007841501de034a027c2c9004e33e46848199001e02dc050821b043a33fc68280d11a22003600387a120f61a3434d86f1000600346fe80570416342c1e8857507823432003c00f01a234440138cf9016e017c0038d03023620f47f18d0b0d4237f2013c01d023e04a463b8c7f003a047c09480270b823422013c0271a1a007408f8129009e0b240288d0100a615e43dc4053801e02dc10d8cff19fa063c8de8d0b107a074c6814051803a047c6308128804f323400e811f0252003c0138c851a21009e00e811f0252003c0508c4d004e345c09e82e705b6321a013cd1307b2007408f8129001e02dc050809b0132313467e813d0a520b9c16d8ca527360e0c34d820d005e00c402b40159fb23432007c00f1902014400780151962155200ac027050e340c1468d09002a33f2028c027050e34f2013c051023e014c68890751a1e009c0908d0c804f014c6888051023e100c05a80270b2644ba090c0531a22014408f83dd02423454202940f0bb616ba090c0531a22003c2ed8d17196609c41b883f500c231b400e811f20f641e409087f503120ef2090c5750b29014e00781211a1a0fbc02985750b1a345c138821f19fe13ec2de40538b2a003e682800f00a6340414081218b260482029cca71a2234140078053023e0a3c0d883f307da345c687828500d202d20d8cd050f7234140d882011a0609cc6538d11191209e41008d03038a341c68281b10126247c141835d0bba0aa468b82310e0d0a3e1008d0304e6341c6538d111912341400781b107d6103c2088d151a2e09e462b819b19f109e602f8da08403341c10d8cff194e34446448d05001e014c08f9107004620f4207840908220d746858d151a1e345c67e8d0907aa018413d818f195d003e2f08d0d0362344464483d107de003c687874f21ed074e64986f111f1003e007811f00d244046808d0d043633fc0e982a31d4a40120e9c5dd1a2e344410d8cff189a008c0e9866104ae4df40fc41d3843633fc0118d03040234541f78c89036252fc8de8d0a804709fc969400f9a1a06c462681d30cbe003c14785dd0bc2345c68882b71a020b3ca6782790b220b74687840b1a2a080468183850046183a16ec3d11912318c87b42b784620fac10d8cff0496340c0e28706851f0a8c0074279a8864184132400f8362177468b85e11a220f446448f2907d60a3c680827919fe341c1ae8cfd1a12003c0c794431a06519434f8c92851f0f441f5827b1a0e0d7467e8d09031e1a44687840b1a2a374433290f90edd09e6872928283a7313413c81d31e5109e611881b107d631342ee8d170cc2093412b8d0319fe070c38341d3a332341a0d8c7511912177468b81b11a0215e468685752452343c0e990571a15074e1fc836f07be354c3b041b18ea215d49428d03023e177468b8281121606c468682cf0402345420585b083630a0409041a5a09208420c4cc730eb9052e138907a80170fbc0c683cf08ee052c00594c882970f3c0c684770349048667a83ba802b341c0908d05050209d402f82ef01820b24028811f05c6003c67c8d11002a41cc1d1925700ca44843f39324802b0344140811f07d6317c88080151a2d048613a805f05de03041648051003a047c10f8d0719fe1cf40e583eb024206c402b814b1a1601340c441b187d6014400e80310072342c0c4ca532822343c1fa8d0c82430d44090414b879a323c6868d150b26459a090c01d023e1a6c35087390dce0cc408bcc3f249233ea079cd1b01a23444077cd07001f0b2417182dd05ca0b6467c800f1a1102a61bb8812811306449384087810e02240e94087802a047c043828520f9005600e8025002a009c0348d0f07ea34342c592a88113014464040879a0a087440f8d0080470b64683401d8056177c68680a919f600741f583fb07ea34540d88d0e803b03bc68a8087022e008c0548cfb0bbe34340448cf9003a03cc68291211a221f8c67e40f381e63202043c02301e634042ef8d0d011233e404381210296345c2bc8919056d0486059802301e634040778d150bbe34340448cf901aa02146448c6d1a22341437f828504fe048468b8d030d9615e40c4414b804603cc680808919f2021c06a8291051634246818199059a444a011c0f31a0203bc68a85df1a1a022467c811f08ee344c0118c8918da045c6888d05016614d437f828504fe145468b8d030af223e497082788047022467c858301e634041788d090f2a0a3c0a580231a2d0a3e0798d01051e341c16482f11a1203bc68a8087023e1aec39f8209043a341465a835d0b7e345a147c08919f2021c06a828e85e3022467c80f31a02021c06a82cd051f0a3c68b814b0d190a3e147808919f2021c06a868d0047177c68680f31a0215e42db80ef1a2a02a467d801d0046047c02f8061119e340c687840b098e02d481d85a9228d0a3e0798d0101de34540548cfb0bbe343408f80b3051e017c0308d031a1e0a2c2638d170a3a16a42bc9147119d0a3e0448b5919f103ce0778d1501e60a1c681805f010e0a046828c6d011233e41468d0903321aec3b282790f421b84059811f19fa0d440cc8cd70a2909e60548cfb0bbe343425584c71b9e343a079c0a919f603cc0158017003a008c0148c4d041e) (ReplayFast.packedGroup 6 0x3d6406382cb09ea06e2684d16526fa341e20683e89a0b197c3fb8d03a36e22ca680c2b519ff46bc1614cfd99f204d21a3c65f08060d1a67dc355215e428267cc02b0036044a66cccd9058d33d61118d3c99e705049c9909c996732cc3724cefa026511266cc95701fe2bfa496c969125932ce363894292d332cc66c896899bf3fcc1274cd9865624ba66bd2c91be1334657484df128d01c605d8070996b0c7ca224cb386420c7c4a04b4b8366507217dc60b05f525865a584e109ba2582657c3910129329ea1d8946994b2f7c4c58ba31781324e59b943b12b51f8e3f18dba991f0574a0e42c59c820b124f2c3210fe527464e889e4991b03b474c4c8987761342643c0f102ad120621884ff09013216195866a99030cac3df4c7f9fb251ac1e14aa38c3e1864551484b8c3a10c4279884a98f72a3c61d4c77820e043c0174a1d83162872005c0c900151fa606487e898e713749964c6d8c464c8a48ec0af123931ae27091ea8ebb13a43ae48b18bfa22c2634c3ef1e353196129902c98c702e4a26417f854605fa630c471256d317e0ae93f098b30c04a0f4c5789ca47da626c05b1a4505660cf81589887033c8e64b2da1ae2cb261fc61d264114c627085308233186c08c424589d60912123c5b5048d30b62da8d54923b0cec48e425b862a096a609c4e728112ffe26c90c4974713849824b9386ee0e042354b5997262e8c27c8b9c966b16ac2d884111ad92a660fc81fd039a51c208bc4c7022d2a2e024902e943b02eca5c494383265182039c23500e5247e0cc909e92330c64a124917808e0de41d0490b8342496247cc35b0cc123be30289428d73067433286b88de33bbc37883d707b23e12378c6f11f0d23b67b78f5c9163180c30582cc907b0a3410a481f86ee0e823fac4f91b111f9e39382d08fc748ec53847e18c52310a3e7cffb1ba51eee18392e28f730a8c2aa825a8f6b06cc43447af802616823cac62b07624cda3b7c623064242e496b90228ebb1284233475789d2128477887519ec645d4233474f89d60c5c92186bc8e7b128c8f6473981ee4eb2383c31d25950c9e27483268dff185491946f187aa3e7a0ffd33d03fd1bbe283931481df0c5407746d783a215bc8e5444b8896071a366c0b50a1e17546c846cb8a1e4642348c05f21251a0e8e788f0870752dc1c14671855e0b1217dc2f905f60a340d245f9a04e0b422f6c61f215517ae0f585648bbf194415a87c68acb1f3c32c87a90e4215922e0c5b503de1e9438c8565a93a15922dfc5430bce165695e85ac8b1b34ec8fd4587893647ea2c1c4911ba515f60d3851a8ac70c84335455583f243540fe4503a18616c227dc18d0371114e2a286270bf10fae2c6936887bf186c84243c18c4e1dfc3d78f34877b189c940857e877705440ab81a309950ede1c18fe6875f0a348c143a389c23a121c2c5c51a8d0df6898867a86630c7c1958b34861710041f442f787ee497a178c7cd0bda158a177cc430f6a15f2171c31528f10b760728152859f010c87f42cd87060f0a15bc5b1051f10349494287951e311a142c50917fd09e60f58189058d083e319862d0b410836106821f043639da106ce6f043a39aa105c51303521caa100c1eb055e42120eac5c922ed074e2f68fc08297187460781d309d218549a7814b0c3a187c54c86170cf20ce45a9833f063a19dc28688ef0c36304c47685eb189e2874330855323a64afa0e9c61d17da4d3c0a5861d0c3e2a6430b867906722d4c19f831d0cee143428588ef11da17ac62781d5143a03fc0e941d5a69e052c30e861f1532185c33c833916a60cfc18e86770a1a23bc47685eb05861c643a18353052647d20e9c917133106c618c818083133aac2b3414b82964d3a0b7c4e90a81052e30e861b0b96304a090c5932451047e60984f91859045e0d1939c81e72d542d640ef85460d8205fd20706fa16aa04dcb5d292602d204ac4e101fe4b242294087848642cc16040539fba4dca028c2d308ea1efa027c1a90a35009e305860305ed007e072816e803b031c0a54015862e0d92002c3f1017e12b40a486d70daa1d9435583e1000a01ba007c0c9233900360238a52800f0c2432481348007000c0038d0104da09ec8384007800602540078099023e001c684826f1b2e341468880ef00a1001e0018095000d000e001801f001e034c0068d0f003a0052006c3f907ee003200fc003003a343400780a1013e047c0688c5f1a220fb468b8a8b1a1d00761f783fd07f63444006cd17010e3452001c00d00063404003cc6b004e33e400780b7013e083c10a906319fe087c68280d10b26344467e8d0d003e1f8a001c00d004e33e400780b70142087410d8d0519fe341c068835d1a2233f40c680070f4241ec34d90791bfa013c685800500061a3410487e10039001e0138cf919fa063402f805d18d2001a027c00f016e02846fe80571a160f4400ed1491a1900360138cf9001e02dc0508d090332013c68280d11a22007468082cd0436003467f401d809e341400e8d0900a3418467f8037001e03cc0138cf901a234440cc80b7215a510c0ea8d030b22324c34f8c7a809f007410f821d009e33fc0e58d00809f003c04f821d041e340200ecd09009e340400e805d19f60184687805f1a06003c0508c4d250a341c2c3863705b2183c26482fe803b0b240138cf90332)) (q (ReplayFast.packedGroup 6 0x1d4e45287528f4f22948e946ef914a3f52366c8a522f91af64529004816b229405a402f914a00ba298c8a51f6d083e2da820e897313cc3e7420f83de35ba051cb77041e12e4051862d070a476c8318b8116f210ac83690a914d1028e5cb820f01462b4486485c50dde2e9445f927689732ddc8648ad1041e028c5bf86bd0b3a2294271862d0d9618442e28d3f23b64c5428884b9097627e48c694550ea6178c20a8b79164a14c44b546bd96fe2b4405190c9041e441c879859d09e227e45bc906d08561224592896b170229c42a286270f3a0abc3de40a3a192083c56880a31716139c91289f30b3a43dc5c640a3841e432427392250c5a1b2c36683070d7a1e9c19c80a28f4f229418b83070d7a0cf49df46cda1922b44107910709ce1b345be84dd244a41b42ce910913e21f343d38d43170127e65ca842b22011b36597862d0c2219848ed8319063a0abc62789f88a331dec71044478512476a107cb771c3a146422390c91a7e0e143668b1f170e2dfc107910922062e0a107c8a51a7e171418a91df2732109c0679079277e096c865820f0b4234446adc5530b2f3f642cb4b1f914a34fc28391271ab62c7a70ed0c9088e0a9e452831709ce171469f86610bf617f436591db0cee16ac5a784c7054e39d49ed945b21ea178a223c4471c3a2e0c5be8ba312d51b3645280b3014202c436651098b6a27c2879c5c5224e19dc30286030c6a1334925935e9c3b441c864451989c225aa223d0c909ce0e7456891070a322e1c2548b7f1c3a3384330831913e216d483687cd251648743d381ef088d38765c3851920da2ebc9d98b79055e43cc70e51078b8a141c84985a3224e181431a935f249650f2881d06d28964762854c1eb12031514156931f21511f162a282b50c52082448093970f892e9e5d38a751a2e25da880c2af20da2e9c5ca90ff90b61c8422950f790b63aac6a150f38ac2440a535c55314d543c611185aca1db3f6453541198c360abc8428561023143267e68b7716fe2dec26c842d116a2e042a2862d0b8a4c548ed84f1063a22d45c08ad116f641b45bc8627055e4322872c8a516ba474c8d450e38512076c8629454a1ab0c147e8507da31a41f49af4fcd8b4222d645288f70e5606a42e586330aa651ac69e947d1f9a43141f49259228e29aca42801b054a22d432e90f10bc543263de91a30e620f7418682232319431e2a9946b28fa3f341f4802d265d431630282ff1cba4642861c31506d142d61cd8e3508d540e6040885d207142ce0d981eb0ccd2ebe5c793c5175d168e27185070c12180c26585a3212542c68128a71215f0c742789126a15b15349af509f89ca12848385097914a430a849c5070ced1b361f286cca11b045c2d5507d8aae50b283cc8a5276941ce5bb80ff12d541c6283853aa0db194456850638aa618bc308947f0cea470c72e8fd929093c261e68f08a0c310ac8fe5049862e0da281dc4f1246940be27884151ffd3c5e774821b1e2d0d661ac8660837f03fc98d41bb9ce23b5c2928ed2810b06fc04281ba9d430f34750407d8d8a01f2816c5c523bd409e2718660a02713949094df5843637d27fdc4ab07d13f760c08db302f93c7618c825e9c273c747094f8789221f3a67fc2ad19fd381e23f8e068d2b123434a84e11f0d3f3e18e8e009db33b647674fc18c5e192a76cc5791db13ef627485389f3f17448a34f87891a3fd2708cf1d1c213afe2d585b1051651626d5cebf0c923b226c5d2cd058617c42fb90b49a8b13b42364d378c2a039c22d8a8a9a3f347c6c541619a6e05840af8daa9a6f000c0ae8d44935f26844cd84ff135d347e69b816502ba347a220c4e309d21102697c05b00c234ba748c60f1cbb130c20582fe9af33a446bc815f1cb93e164dc89a709fe267a633c0c918cd2a8e30e8aa29eb33edc2354f3588ee11d479d4f1d9e3a11fc23a8f789e3b3dec23b8f809c6710c45a4443d887e10f40174de9822a06346f4819b1c653c6e33c851c92c325f44c4897f11ce47a24aec3f308412566478824f0ae51de63bc859d12c91de6318830512be20244ae864b12b2189c1d8859f12c625841c885450ef21ea43d98567043615fa404c3050c6220224b0c95d094e25844ac8f1d12bd3bbe21285e29d531ffc33e4e298c9a19445914de5876234b26eec1c504e608926ecc559045616b20cac195032606340cc8e28832b37640c581951bc937666ee8dd89adf138407f8dcc81eb10fc07a406780ce35ba4b4c1a1298924b6496896912ad3a962a281eb0acd3a169948c40973713dc2798b9a9a7734ec31e4e778932125c4fb4e6f8c9a487a735c289052216b2720cbbf09c226222d9c55707ce16ca267c3e5099d38ae5ad85e2947b2da451e44cf89c614142674dfd9bfa05f2707c17d030e139c9e84dfda57205626f5c05f04d641ea6b3c05f00b6359a6e9cdcf22124fe26e5c47108ea383a6d0cbe30b6a28326cbc1eb2482216a6c8c31913113626a3e85149adb18d4283867a9aab171433b4d538c4213dc81145f98bf20d52691c1c30d21345e0d981410e59345665a92a31c551cb618f872d1969344e58c8ae09a2317448e14cfb864233ea687ced51e4e086477f4d0da24631ca4f2c4f713c9342e9b8835489eb0c7c15a86411db636943ea87df0322035c754872f0e921b1c7da944506a61b9402f826b02ba) (q (ReplayFast.packedGroup 6 0x184c9e948c7918e1d4ca4580b492c3195c4b0518b89262ed28bfc63b170d26364c68993076225b28bec4e722c537c6218931e8cf719ec307475ba78e37c21edc7dd0f3e1f6c3ad852b08f20f6a8bdc017025145de0f59310a2e3310c2f148939a3608549b488929e3f087478f515589be38c289fc2af148543d687a893090970ec44255125a24a260273bc0b91ced257618a93da8197032c4ae44818c461202425c491109501ce05c807283a717940e94009811a00226a2c4911a8919ee303867a9a5f06840aa4c8d80ba34ba175c2eb191901463118050a2730384a1f42b7856e16b2177c62905dd4106326928c8c03037c3004e77807a462a0e9c65303a5002604580089937031c64d400f8322003a5b7c02116dd352e3288d4a942b41044f4c9e91cee126c50a5131a6b22f6233dc60d0cf650f2719c60f21b6116c5cc4df19c662d1a0d8c10d09da06c25ffcdf1243644a45ff4e8382763a0c74c50eda1da26124b0c8e712c2136c5db512589ae260a829d4bd130d258632a89609c4303fc7104f458c3a187c54e4e83827a038c09d4e23a4b63a0a002cf471e8a3d2c72980051ae5363630f861b156d34e684d9311149927be18a905302fd26f64de89ee96e736345b98d391c45448e9988bbaa21344245dd50ffa58e46fa60dc61b21fd047e08f84f7183544869e08bd8a23f2d1418f8af0a22b2a0426e8a7aa22724c426f8a80a21f262c2708bc0a2172cdc270895aa21313844c246b987fe1ae2881c42b22fd440653d84e1126143fe30e861f153d43de829825e9c5738ac90b496982823e5233dc50712d219ea87ac4db14fd43b626d8bd0a1c7079445350cb8e2e1c8c7fc50c989c632224e4c34d06c9146661780ff0a321c7a0a6c14d139142ce05793808b9f041431a84e91cea128c04d433fa6fa45942ea83e8824b0114a184105867e173c94840f5824a041407a500389d6400a176c2d905da04e283cc4e320f1427e2988b8d171141e6284853ca0eb136c5e95071884a108c8cd40f3a50a03ca831c21116aa230a829d13504c540ee2798c44a00b13e45384edf8aa22e3273ac635068239d20a6d1fb0fbe1d243ea872f064216340a690b883f700b400d81fa9d57308461e8db718093a0e7428c2a83b7076c2d74e2b886e139469bcc8901ca1342689c09d27191ee618a87b899e718543074cef8c2a10dc3074bad826a0b7c09e4ba7867e02d25d2c51b034613425cfc94503662b625cbce8308cd2e5630c84d709ee3ffa0ffc43703fd2e160d480b4966303940ab44b989ae12e2597c4db19e52ca627190709633138476f49fd857a27f2282d09b248e42e20a7c50507ca132a07ac14f01e907fe30a81fe858b10ac07f82c5089d2b6e27c8f8694f30ab49ba4a7394aa2e0a537d1b7209529564348ad128262dfa4bbcb5909ee13fc5ca486981462e123e2c4f710d11d3e11185be88a737b43a7923486fb40ec97c43319a6e25b2141c28314aa0a0c1988ac08507344c18f8b1914f104662cb91c28147028c08c90470232028c404845301460464316837d0f8a0a0a1bec11908a625da141c37d0b8a476c1a1809f050638aa4bbc62d0b8a476c755931492eb171467791da88a7028c27484530c2a09144b7c31b0cc1114e05181191012114a3e2c5111cfa06844124453814604644ba84530c5a18542528f05242e2b1408783a088a720244bb94890b3a29cc4b78453056a1f145958b9d063e42ca3e2c7c515b5114e5378a6d055e216c218872108a529ce5398a4095bb14541be4adb974e2cc23e2c14120da34543e28431165125de27484a1213e202456e49718c5a17148ed931503522b6a4b7d06d128a25dc4b78971055e10c487f4add8c5a342c1be8adb8b8a34fc8ed907d05124392539d06d15aa2b5c56e8431215125d6051948902322cbc56d89750b3a2eb45cf8ba503662e5c802880914e5401631382af063e08242fc4b9f814652244ba8119094220245cf4119970604640518b7f200a414c88482e316f5414e2558fcc9fbb1714319855321da51aa6c4c61520a5046608c8b829a2f44245bf4d0b8a1a14ea08ccb2501462dfc802811922122b446858fdc841723dc1058d889a17195c5be81b30b8a342c27290f316f213c47c34d0b96fa06cc68b8b7b252205046854fdda91225aa25cc491097104665bf90050146128c7ee8ad1023222d45c04119855e186c08c92e9085250da802d48116fd345e5bd8b7d15a2345c534416982d212d2677d0e320f92e7e0518fdd09d22b6c5cb8a73173e14ec218831f09b605042788cee9fbb13a48384fd59002059c7004fb7928a137c56c4f5992d6137c5be4eab83524e041a14e758a1a19ea70ecac50741114e8368a7508a629b26a2c4d728e9342e18e8d0a943f287c24889f48e7b52dc1db418183420602122c4ed048a1cf408684a31a8a150429d804710fa3f726b7c72b0b4134de4bc848d12dd31de066807e98eb3aac75248a5914a34da601c8a51eb1019e4528066887b229421e4a8b914a2a2a5c6c8a518ed28f64528a3c966b229459a490b914a242a3a7c8a50e9d140e45285028137229404d41d5914a07525c5c8a520e90036452800c96e3229463a4b69914a506235bc8a50d6d2d3e4528b4e963f22946014a53914a2dc24fcc8a514a527ce45291f2917f22945b447cf914a4efa3dec8a524b1) (ReplayFast.packedGroup 6 0xd146ef8255049a434c6f28a63000926ee05e822b16120e642a68ec712df368c84f485d8cbe099a1d7c3af10ba18ec793896e875f15344dd8ef3075e3e7a4ddc85d12de18ec883830919a925be05e8b091a5608a40b1c5c502c60de4903485d817a1534309863b10ba139418483eb26be1984126888a90bb02f45848399067e08a40b1c5c524b2481a05ec5990c76184c0b1896f10ba26ec4f480bd03ca528a793d107170d21764b78b0910ba1d642a6934f21a64dea4b7cf2709ca184c4b74f2796120fac31d830910ba222a6bbc5c5269d171e18d86fe82c718ec18481630b8e33562548f268b8f171c30989bb8636409a42ec5dd269d171e2a681630eb22c249a785c72526487a2ebc4a90279058e12081628bab18e4677416396120e642a68da30c26058c22ac60d0c0e3afc1f480b3014202c4a2c927082c718ec2ea93870c7a1f54397871916120c242a6861308aa058a2eacb090b8a4d3c120c31b28f108de584854d249e3fcc99485d70baa08bc8e44163868a2c2442e8cd51daa35dc7a489bb125a3a9c11b82411c622a245788e3702c60c4a22ac45527bd4d6631c83b4a6ab50ac9be534fa40e4cdc2f18f2925254d36942888a9e4f3b5410d821f1dfe3c9c2ee94aaa66f176c7e592069c37055c0aa8029015e08bc70d533189321a22997c5b513814cb6a1294028e371c6c7655329a6fa481c11780b325254c9691d849305054c8e29d81a702694c8611582b6a5531534954531f8bb61bc20c2c61d03092e9e1a08ba6a60b4434a38528d810201fc00b928ca4b7171492d918c8aaf155c2e29259231936fe1048dbea5c3171431992d78aa60462969c6730cea4392966c4dd1401176619d85d8a54b187c15a92a4a58f027c14e828921ed344631985d1258e3442964c98909b62f52963d25b1fd14b0e21693fe9b4b182c303928104524d7a612c9311b4a293255dcc251542189c55d4c258c5218ac61247cf86c60cf436587cea57f16d45e352bd87d2481a95dc2132886075c9af52b98b8a46342d58603088d4ade2e2854d26fa481c95b83e5013e109c4ec52b7a4ca1d6411752ad825204d294ac64f0ca2276a798c5d1291e23dc9ca822925293a46319855311ee3a446884da99b523cc2954c3b50ae5111e223928085230a449014baf96a22eba70dce1b243d4a8e0588154a503171494091da9b3f18242ab83a108d534ae19f837922c9000e6958d9f00054a5e1678540a52b14341a1504fa7a2413c0d1867ca51b02740a845d5803600642eb85d5045e0fa42d8528b8b5a16bc2ab83e8a503460c33b527ba8ae16aa1dad0db076947de1f4945723ed49c60ea85ac871310f41c45263834e46d4412525f94ca2f92901d2030d7e133292dc4bb0ced4966a1683e90cfa02c43ff52558c3a186c6105097a566425a1d7c5d10c6623dc1d786789b4b2a9c8f78a9c96db00b418549758b8a25d433b4a5f856a0c7c6d24a4b96da292c52f52358b6a281a715d34d1c5530ee326864f187548ae2da89e6a12f425c6774ea1a52a0f547504285850a02d234ac92d148a48ec34a882aa267443c91a910a9c3f48a489985aa842f02cc10b4aad863e2ab270cce19079a387a3f3d229245600b43f34347868e0f12909d25507ae484a92bcdc9077549567b883d31ee949467f08fa4a4934b0c29e4ea79d4e0cac1918ac29d4f290c1908a569bcb24b4141923b1bca26f274fce9f079a3a9a900c0d301692db658d8b6d063e2ad23f3c557243d19a631286690fce1fe2547c64d2401047e08f8a8ea48f2eec2da8a00a35302c47d2438987ce0e2275ed4b104bd2d469239249180d29668d48bfb09b62652522cb5114b20c841918a4490833af4420524987222f8a923c391177d490e30494bb0a6149060ea8ec8a4772f3453e8323167148d61919100a467137c5e7522b878e4a7c91480b303b5487e9bd85aaa43b27e49bd80bea43700ac27283e71911484e1e68f78a3ef175433e50bf8c9e19445864c35a17e30d2864c3e7219131ee9c184cc823f047c61c84f3184d2a3e08f8c44850f2a3c1438c7b09e630a28fac391140147ce1c88bb8a3db15c42d051eb813a0d32852c281245508863ed90a51b4e08827b9c9fb041226fa788cf11079a0f547bb4f119ee60f447b84da79e2229a26cacd2d079a34ac0018da702be36528f4d229253e481a6d4c3d507a23cba6d3cda7079a36a2707ce0f06c9347e276839c94d7170c5354b739a3e086c5b951d39fb249a49034e1ba8420fa21f5d44307d64df270ace1b1c29417e82f928306c1472e2748fe8a3932c244fc9164a38734f49be85a0a37f3b5c10d8f00a36f3be41e88efc9de73f642c592069d9316b42d78069212d3ae675c821b043a3b2275cceb91de53dbe19d86b69e2b0f5c1e98f4e9b7f0f4c6df4f1184122e02787cf1107a23c522c7cf23079a3c821dbc58f076d2e6e8dc821d16b33c2c1e68f1092ef25dc5ac8b9b17553c2678483d507a23c1a784cf091e1d3b7606081bc9c370f541e68e1a9b63121c1eb83d32372087c76e48ed91da3dbc6d851b187a64aea8d6d16724d24c528d4c4e109b2269a843c0b3210d468e5e3848d1775467e57384db128d424e31a9092a33b136c4c14c8f8392323c84e519b893250ea8cad3c914f50bc631f87d50fae1e94178468187fe1a02228c5f308a146461049150a31f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1534309863b00aa458c19a835b233217742d594ab07ca0bd493186bc866b153431d8b0905c20e646d18005073622fc21b942305c6015467786350c2e139411f830118b231ec28d8367027e1f6418e85e30b6e1f0431e83318faa1cbc89b8af085c318ec02a8b0919be08fc110863b0bad0b4e254932d1d7108fe5848005047e0c04170423f800a08fc18082d285c313a42a68da306624cdc17085dd24f614f2198c4e905c217742f0853d0b5641e42058b1e85c3508ca0f8367066a02d421293b885a7184c80190390a9a368c3ac921f265a3ebc1b3833520020cdc9be8c99016908fe2a68b090c26096c02392e321be4c1c16b82e121b508de19c836284430c04002419994ae290c8b78a8881f70c648be40f98c76004a002c0050c7603e42768013296a52241848b0907d642b495c839b1aee441c8798117111649bc35640f9800a18ec07c83190b321d641098b090a9a01540098309111645f4a14816281f31d64002863b01f22c2402a8013256e35da07cc0050c76463c18b8b090a9a487c9968013220e434a02acd89062e2c24309801325a2171499b91df046d001602a80f914f6015407c800523162dda002c00501f6166402a80f9152618f43e98723177a08240cc8bee81f7015407c90e3140103e607d848d093203e453640fb80aa03e488085e901fe24c207cc59900aa1d64109800501f203ea0f4c3150546096c0bf8229239a310c04e8d93139103ee30f863f0faa1c6415692e901fe18ec9b9892305464c7416940f98c3e03e431f87d30e461f543ba8719055a4ba407d80ff0202195c02a87590b3200143098b090716088411f8ff5089a1a240f4842f26220ab430f937303be0cc418a9027129a4a744d24331930e201c8c8423f893225aa07cc59900aa1d6410980050c7603e45c3863b047e0a8c169c4a91d7108fe871861f0c7a1f5438c91bb124503e602a87590b320014584822101f2443c2709053253a251a110d0ad0b220a8ca1240f98b3201543ac8213000a03e473281e90c3e18f43ea87192376184c8718923062a0a8c75c835f1b2507a630f863d0faa1c648dd87d30e4626dc10490e317de24ac0ccc31d21bd03e631d84990662187c96a405580aa001418a8695054603e41b2831d1f5a121c30f82ad0c7e1f4c39182d3022a49d409a40f9800a01540bf82a305c6166418a869506ca03e45408a69150a29fc4258a7c81f30c74a21820d0c861f4c39187d50e3216645f7820917922f6c5e9898723aa057471b405580aa03e414985990332126c24881e903ca27d20f4c22125de2e020ccc0f90b32346c02a8695077a18fc3ea87190a9a2c2470f85e115024dcc4fb8dbf146101561d789c10c3e18f43ea83af000a160430f863d0fa61c8c3ea8719075e03e463b8695000a184c31d88411c6e03dc2cc8d1b047e01544b58f730a9a2c245f783990bba0c7490380ed09ca115c22a91f70c7233ca02ac5990c3e18f43ea87192622077c0f486570ca60ab43e987230fba1e7c41f8a0b12460824a568bef05aa01541d6827d0332510483386b50866151c6e2423f8b32184c4fb8a31041215345848e1f0bc208fa1d7d0e30c861f5438c89e881db4664076423f9e1e46dc22e919881f31a542cc80f9047e26ec33685e50c36187c88983ae8cdb18fc3ea871926e64de488985f1215508fe00280f9047e190c3ea85818b02248c26f928722aa3fbc32794791409160634a8a06847f03e434a823e877b186c30f8ab0847f190c81e896e81f3166434a83bd047e287c24385990d2a126c49289c7109a28c42a68b090c3e0ab497992ef01ee03f407c87d5242e1c6486993110b56077c2db83ac847f07942c0849b1b4e0fac81c8ead047e35222c0ca8117b619b49b943ad84121f4c39187db0f6616043ca83ad22a10ef632187d50e3227e43e987230cae166434a83bd13ee26fc7b989fb0c3e2fbc18e89d3253a27fc6c985c5205e19f21dec6430faa1c644fc87d30efe1f6c3d985990d2a282c4e0820914061e541d885b7077a178c27887d893f34dcc4f4d40d148526ee503849b20da3d642f689be92df07949b9911323c11f669cc854d1612508c99b85db084e20949be809f02a200a411746958d2a17849dc4695800a18ec6d18b0907320e6c9dc909f2892116c2cc86130b22176c9e5937c8b231534a118da30b8a364c7779337169e141c8934589863a456a1d7c5ed1562126c53a40ed94c646d409940bd930225fc7d88982800b0fac31d8309075e001499283450e35001631d83af16120d141c58aa3000a0c241f5863d0faa1dd438d9133148a3fd491d40319fe6493c1cf843d219100161d780050c7602f4584854d1b463b1c1cc83090b32387c31c8cef0b12118401880ed026500c601780310bb637622c4c3451e923d7c91d8283076226f2018c34500623d247af8f6707a20a0a018c461026646d47018824800b0ebc58480bd0c760d14118838b0a9a184c002924f1fe60afc0ab92a926b216442c48309240e1a541bc8fcb285a48844fc8f4b1ae63bd47a38e531e9a00c40cb87d8800b2c241cc8d0916120e642a680bd1d8e18ec1d78345045600144b7851306123d247b5923b149613cc27c8b65155a2c4a002cb090732153405e8ec71b4608ac01780d50a620ebc31d861308c211744dd8599266e0c2470f86390c1e321c07691630a26) (ReplayFast.packedGroup 6 0x2be47138a9082330b9412d8e6d02fe0a8c18a80050c7641ac86f9443063a0a243f785b70bc60b3c83885a1026a154c29b86610bf604621d7d18123d6437a1d6c61523950df604f91eb06c90d8e70b84eb062a412400a825f051242641a691e329290d6ea3b931317290cb60bf82a3062a0cb400a831d05120cdc97c88c709e2108c46e433f8546088219ac315054641aa198caaf1c4e2c52196c4eb062a05fc86f92e3063a42648f1837c85cb0014172832d24be5202196c2e526d6504c4ea42e5800a0b945f243139fb229aa172c00505ca2822173c63b0b410b9600290a10faa1c64a068aea85b70f3476742d3800a2f920ebc1d70b590a3ea59912084eb45dc9974241a3e62f62106d23517b100c624c8ff6800b1664002820d00622c242a686350c26041485685c50b5619dca5f8e5d10f25162106c0f9006106765e4849117b50156309860f1dbe119a018c00500aa18d401886131b462c242a6839b073222fc3078cef0a6234ac115897482732e348094055a68e015431d8139048208fc3f6863f0faa1f4c3ef87190e5e3eec3a4819d0922124c56c8c8f12e506760ce941d191e22cc291899a833b2c0c24d8ad482730904002854d0062368c5848399073622fc9a3863d0faa1cbc38c81390462387c0ce8bcd15e235f484d909d01ee00fc147937d075a3af40b185dd239a197c21b8cef013a02dc63d813f236a05441988313026603540e1827505ca089410688030e0241fc0c7868707661aca147c8bf044608ac1898531005e04fc88c419d800a015458480310a9a368c1cc839b117e04e412093470c7a1f4c7dd87d50e5e1c641188e1f051e0b4c9be83ad1d7a058c2db85dd239a197c21b8cef1d8a1fbc636809d016e06742808c7b027e46d4692813305ca0b6c84d8313065a348a16dcad91f1a2c5a169c05500622c24002854d1b460e641cd88bf02724d1c31e87d50e5e1f743cf8241051e387c111822b250a14c40178b8d223204fc1898ac305b60b4c126820d10060ec44a981b3162d0b4e31e87dd0f3e0b4c27c8a71128d0b6e4a2900515b10b4e31e87d30efe2c5c1d8848128f22c2a147cae5055e0b4c59c4241806204e42748b0907320e6c6d1909f094608ac1d68163252e219209cc031268e015431d824106361bfc11f87ed0c7e1f543e987df0e321cbc7dd8749051e18fc3ef87490c761fb44ee8138851f2754459941d191e148c492424180622c2402a831b0dfe4d1c120816305b60a3a0b1c54d02c50a3e111828e85b718f43ea8719281a04e64a38ae902722b0a147c9d5141e45bc4f341638b620a3c9be413985323f12018c0050062015431d854d161218d430981050b8a476c0b185ab0cee337c8838e5d0952183c8b582d7027100c6018917f268e0154018863f0fba1e7c16d8c93176a2f045dc900512f90b6e9a380310c7e1f4c3ea877526020b6c2158ff5071615cc2a19019194d0b6e5e28ba312fd0b4ea03832104464d5215bc42b203100c658482d319be3fcc00282b7090e0b6c32f932300624cdc2a0403196123fcc0a88da30062133c02383ad0452524c05a42db8c26409c16d42b780aa2c24169838b0eb2153407991d3268e18ec31e87d50fa61cbc3ba877f056e197c19f933712c20cd429e94570b62088c12682e706b50cfe9a3863d0faa1dd43978b0907160b4c3ac854d01e6474c6d180550062011c1d68223049a0d6c19f910b221e13848b7894686b70d6c1b183af22de302c7c68b90875f45bc5fa436395e62b4c7c68afa86b72d1c5a68f8d164d0cfe2268ff50bee0cfc1b1835a875b4df42ee826086c7088ca038bcc86b74c0c4a5433fa606257a15bd3470c7a1f4c3bf87d50eea1cbc02a8b0905a6337c7f9838b0eb2153407986130c76409c15b896102ae088c19a82e7067e2bfc5fe9205132d0cfe9a3863d0fbe1d243e98fbb161218ec19f9221240e16dc3e0940116590cfe133829321722dcc4a442e7889a1a247fa85f72586501c60b42db8c2604f409a82db05ce4aa219acb450eb60cd45a38b49169a3e445934335889e03fc4ad42f59cba16aa169c2f50a9a18ec3ac80f3170e0b4a17dd0c50b550be6059904c85eb0154584924f06361534309932d243e409c86942e18c120bea11fd37f05f22eaa110c31720d504462768111030d03b6231813c817b0c041b340558b3200142a682e116120e646d1839b117e08fc05e8301090e015411080ed1c3e4cdc2ee94ab0a2646c44bb91be84430c0445b822080ab166431d8055000a08fc58482e10732368c1cd88bf0a9a02f4180848718b208840769347266e178c86192890b6e40e45b78367063a1fbc17a42f98926307a17ac513131635e4690897725d2126c1578b1a844310dc67784e50c6a2dbc63d40bd8b3202f2076c3390c6a351c46b833f05f23fb40d38066817b0bd4002854d05c22c241cd823f0c2618ec1c28055268e08842ee94af0b560f7431e87d50f1a0cd422e846101da02f219ac23f000a2c241c2854d05ea387c18093370a263dac7af8f6707a225da110cb0905c2001417a839b073215346d1861304424c848619243147a437a110c0050c762c24170838500aa15341cc934705ea4cdc2f185b721a616c494282211c3640e41118367063a1f0431e87d51a1e1cbc230915b14c6255a17acb0905c20e646d18005073622fc21b854b09ca)) (q (ReplayFast.packedGroup 6 0x3f4540893103d234f4a3585c303f231948ef8ba30f7229ec00d933d061507a60ee8275150906660f480fd03ba528c07e81dd26ce4cbc1428a851a7a3cc41118198850b03f40ee8275a27e0f7a0f4c0fd0c7607a469e946b0b8607e4632831505460b948ef82290f723bbc5c5801b0616437c27190270a12426498441e981fa07749b380fd03ba528c07e81dd150a4cbc97783ad0faa175c8c240fd8232001407e8b3f130a07a45ec81b3267e09d41428be5178e12447c38e0109e21c1a13ac00501fa046459f898503d22f64541827517ca06cc99f8bc709223e1c8578eda84eb2e8c5dd81b321f61ed490480f709ee121c90b8bd083d303f400282f1221243b40f4828504e90bc60f4800501fa0a145f28985119a173c5dd91a3260507a6142800501fa26145418be5178e2c645dd8cff01ee2e2443285c503d10a1608c800501fa2cfc4c290a1030a2baa13acbe50c6a168a0f4c60905f506be4ce856312a106b624890b0830b1f543ef87190e5e1d2464740fda90203f408c8185050a07a40d68275035e1394178863507b610cc31a8105116a476c2ab831d0446456c398872f0fae1d0c977902517b510ce57488b523b62bb418e8f0d25dd0f6e5618b3b116a476c0a08b41063a44dc80792ee85e32d145ef8bd7036610ca0d7c657050a18540f4811905e20f6c0d78635020a34fc2e2866123b6155c33b8341049a3fb435b41af83d218d408c8285035e4acc31a8005020a17148ed86cb063a0d043a980b50bc6033c1308e2b0446121c51641af95d217148ed90f3063a13c40d78ae4886712e45e643db95e24f64100432f8e32216a178cb3d168a2b0c31a82af0b8a476c33b831d09e22ce430e85831f0e4ba43ea815d23fd09d608c895b1306262c31a85c523b619dc18e84f112fe06be32b861d09221a4c81b8ffe835b0c6c532863504e903f60c28285023219ec85087df0e921f543c6872f0e3203f40d68c8f167a2cec8f78b3881fb42843ea8719295a1f7c3a487d31f761cbc30c8657035a323c8b6909b1afa2cf407b80fd0abe15840f192172032121c59c8b25277631b427c843307b60cbc7c3868718cd06b632b8ac315d206cc56d8ae4830b0a140c2948103d204642e381ad0c7e1f543e98719035e1a2457841af85e242720d6c61d0d122f320c2c18529663ada0c2c2850cf6195c0f490a10fa63eec27482c90232001422284a31a062b940c2849315a1061685087d50e3252b427487d31f76128c681887f0f1a11240d781ad0a7638ac2788ae71d8a1fcc9ad843104fa0fe43468184889313a485087d31f76128c6818619219e0a4c22480f72115112625184e910ca2e242368ae70c12434c9bb85b70b55111685087d50e321f4c30c8ac322da0bc684d80f70abe40642148b88850b1bb4142930103d204641788ca50c6a171433b84f1088a2cdc5dc81b31f0e2ed2222d33326050cc60d98fcf23b50bc64c18947066225f2142c1e902320a1488582f1221e111426d84e1176e2b8c6b68b29063a121c7ea44458cae251c4be88e721262ca42e88487130e112c40042f1a1421f7c3a487d50e5e1c6417884e1191e2b8a178d0a10fa63eec30c8655128e25f4157916d0d721114345428583d20014376828505e211242a380ff15c61944855861d176911264a3897d0ca2151c2248e30850b16d435a875b050a1a2631a8e750b8a34fc344475b93aa491c1de8a028d6b205c4c589230c6a39d435a474f81fe0b1c2b08e668ddb19ec08c86ed21421f7c3a487d50e5e1c646478ae316322b92376cb37234a2b0a33dd413128d168e30a84370b4619ea35cd16f06421d3a35ac5c50d130414872867684eb1854a3c897483d31a240f482748d5b1c648bb4275823218ec18481eb2902327413a86959b4a290c74882af07be2a12344c68903d22a22344d0a10faa1c648bb9413148519b669e944325c1179e11194068aaf155c9af45d7926203fc53d42f185e2179c2f292aa8b232a245a2898b15e2187c156831f180237fc0ae92e88b031824266454b815e0a249384031872200c22a3c9110bca17c49744519886e486a280cd8324ad133e26b919c8903170c863409b9a16026a0b4c4db02d11176271854088ab09f435c442f81921bb21f5c6571d110f9615189ee877b138428c42c589c20b121d9c4971a190ebe31187f4838f47d40e3432d879a3382153c2a71f9907a60f594a2823307a408c832d06730ce486f432d823207a42e2863b000a0b940bf944304b6477c067914f05ce154c8a342e585ca172c2d042e59cda0a8c8ef8eef08462d3c6b741e982320e140f4827529010b4e7ee85a084eb09d48d7932e83d304641c280051e8a0014575863f055e1f5438c93791411046608c82e5062a07a4169832d06c618548d3436397be2bc45e0833183d64f72196c2d3023207a4172817f04463294171898b15e22f5c0f5896885a70b941698e170bfa0c54151817f21be0d8ca118229066e231a169c11905ca0eb4142d10f13162bc45e08519179907a608c82d2829f37b4275814f05090466172817f02320cb4151822121be0c74144834d0fde16dc9cc85e28233046485087d50e320b94a0992e322ee0c045214119823242843ea878d0e5e0014172825b02fe088c11492e306020ebc19881e90766404c6128e2715d50ece19883b31746254471389308767) (q (ReplayFast.packedGroup 6 0x18eca438a7522421f54002871903ba426c51c45a38b460a3c98084d51156521c89046fb8df6350a2d1c4d526020c5c8a088d4851f28e42d18a75051e1f5253ac8d522fe190a147c71911aa426c0ee8005051d29b63248f3894d718c49f64a4ba85e2cf251ccae909ba2b8a2d1c5a3260228b626a9224943f122c972409597e6025458340678f7a019c78d4a0189d251ca4ffc0b10a163aa2228c77b08a110be135842e93f3184c80149f5818244f24f7c571073927a62cf8b7e927f24fc07f8a948fb71f6c75c47d98fb238424eec1e51419272623883cb18c21d543c4849e85ef0dbc17b93b700dd26ee2028b84936b017c8c4499b8956144a4c5c1eb03ca28e24c3d1e518d5260e32c932721551efe80f909c85a3189416893fd0f7d25fe10493730532429a4b7d22d0ac51d3e3ba87191a8213843a746878d0e03ba4b4c32b0fc125863ea81dd1a510d9686f85710bc2176c1b2937d1fe2073405787c302a236524abc59f12ae257e0028b8292b71d243908737191d255e56881dd0df2167c2cc909b0e421f7c4158b829293426c57041ab8356198429e82510bb6470a0d5cfaf00d251c411481ab016920ae31f90a1105525165998ba1176625e456f81411d3524c67888da906a23a82415c61b17610a0e0b18387061650b41f48283081a028405985e306020aa2141c0a10a9a01a4058927101661be42cf9265045e00143ac8283050f128c7de4283850e46fa0b1c06902c615bc14190550d170fa405980a101621a2a141c59f0d0e058c2b886f90b3248a4077891110560a0c2c7c833043a163a488c5dd04964df2415cf1f1de91a1e86f830882c71be42cf8013000a2c2494980a1239a058c12d830910561c6a0b1cb090df2167c00981630a9a001449885990c261a1c0ec89110c7238ca488d2930142473491489109263167c009892b925600ac0ab492ba5460fa23b7c4f90edd24964aa899f13721dbc4b349198fda3ce237cd0ad0df207342b891db0c5a449c205863500d2184c9338d9312320c2449287ab21be4992492c5330a0e3fa482a942c9233364c8ed862d215a1cac31a8fb30b8a449c48c853524a124669cc8515274a04e42548b8727151be62a691db0c5a42b439586351f66449c205922900d215cc0029293098e144428389190ea61af413f90cd0612494425484610df2244248cd1db0c5a1cac31a8fb31b261eac21380cf11160c247d9801521be08bc014924f025224442308eb90fb62f2a488cb73127e24a44cf8979136a07941d882091d69239e03083f520f523860f581e513d5235e0f28a16916f22dca4488cd8c6e0c4a45bc10d029e156ca3585c31a7a510c45b84ed08d6245c31d83090df122de30292d68d0f1a1c99447f5986e082455547af8fea388c611467d839a400433e46938b86168233ed14b0cfa17142e187ae8cfb23348a581cd0d26139c0fc801322c619f448c8d93116e2d6a349d14b03f2004c90386930cf92336275914b039a07e400991630ade361c18b90551aba1a1c33e9107285922de04f92648bcf17d42f385be90f331d442d473d8e7a3f9a439c09f013a0d0a172c7d50fa61e347dd82e49097162c934483f87da3efa40bc6c320d211fc1fd94c704b1200601c8057292e030474047f59c4630d23f9cf3f0fdb3cd470484711c091f6e3ed8803043e087496e47db900611dc6fa8dee8fb3372c70947c19d3a0f3475147b99fda2d6a3dad4431a3609823d5c09f230d1e560b083d11a591dce318864a8eb7459c934867685b70b6c76647399df20fec7804707a3f242f413146ed863a03ba0fbcdad078a49a40fb416182c238bc0b0928f1b311ae62a689588d6f1adc7c9427589ee09d235bc3d107aa3e222a8c55103e615ca298c4e90946427c298839908c91ad62708e208d2b15343ac93070ae600ac90e4693870e50b2162c1e505891a3630986350b8a476c8568677240e0d04a2a840b0987130c28a468ba4ca49c2343c5a50b4e357202ac4371e0a2e5c1cc88bf00a919ee0e580f28cab10dc272854d19de146485a88be8baf26cc07f8c088a8f072c2a345d38f5615aa26bc4df09ae05222e8ca1b01fe24a2224c5b5089108de18a82368b9313e431192452095171e2da85c6871b19341c645c783de3f7a24ac4950c420ec427c87728b474b3450345918c6a25d22c1cbcb07622f9a224c64d0891155e0ae90c0889307bc22444cfa24a133c9194313862651aa088c0770221151e5aa92830bc5140e68c88f08973523c2d885d305fd11b6212854b20e1112e093813287b7181430483da88931f344708fde888f1494517432d865a33a21b1c02d1f850a9e84e8739226d053e0cc863b0ab60a9c0a7433b867a0cec5a786b70c06508a0a7c1990ab6053c08c83df1a3206c615182e3002a4f440d8414f8ab6066422282a30232005418e814f088e16dc3f78362888f346418b82a31bb207f403b80491c1d053e68c83171d820a8c27586c5024a17fc2fe91c50f72508c0168dd9045601d42e48503029e0fa2222c55b07bd10cea4389d687bf07e408c43db888e4d7a17dc38b0acd0bc60f7929485cb51dc90a88728333156c0cc427589f226620f4c391266106660f4819901fa0774a5180fd03ba521c540893114ae27045d18a7b0c2a09d45428d3d04461a54521916f0b2107a60f482858c3e29e407e41e98332) (ReplayFast.packedGroup 6 0x2fe23a915f1e010156a4b86a30ee220fc0784037809e3bfc01b8efd07b2013c77f80371dfa015477c80cb1e0214840868fd9017d032e8b08f051fd502fe77d8f0118ae2e74895941680ab013c77f80371dfa0f3c07b8b7908e211dc2378f011bee043c08681a722ea39e429488af12e6032c78280550a36102c20980be80ab1394051863500a9032e5ce8b2f15b102de3f48e78809f118477b80371dfa110c0278ef91fb23bec1ea8039292e0dbc1ca404f88c23bdc01b8efd08860f241b68039072a525a01bc001006e3bdc8a78b5b1df23c04027883316f211fc0e8404f9e023be477f83cb08e22de201bc001229e3be42308eff08c6012c65593990f562d6c5c58f011df611c43308db31ab2007e1e9911118c5002e118823504763bac33e8eae800300dc6ac80cd1dda002c7808e7901a23bf41fc801f1dd60004129888a803f017c21740018002027c00f40378016292c780401f83b208ba005c00107f2034477e80b71cf2026400f8ef7100200e434d869d0d421b3c35386e7001638ec01b8de7211e06e46ac851f019a3fb477684ab06a2052477a80df009d00de00f8ef707f2034440086a30ee21a8437380011cf2026477e80b7006e35640668eed02a63fb428f80cb037a3c0c1a886f31de9054e01b8d59003e3bdc45283f901a2200434d874b1dfa12ac40c80f19fb23bea005c01f1dee0fe406888010d361d2c1d580011dfa027407881531b92002a01bc01f1dee0fe406888010d361d2c1d58e7900023bf404e815f006e38ec77d80f102a612ac40c43ab875638ec0ad801f1dee000473c809907f2034477e80b7100200e46ea869b0d42423c6ac86cf0dce03340dc8eed0a3e0d447f68ef509560bac0a480df1bed0eae0ad801f1dee000473c80990c0e18341fc80d11dfa02dc04f8cab1002375434f8d59019a229403a8eed28b2402c7758efb07da37aa04cc18f031a3bd4027c2eb1bed00de0b283aa803f39e48b08ef9097a033402380011116073c929400b8956206477d4001912a3bdc2108eff0ec2356473c80d11dfa14a40668eed105a0fe405b809d013232ac1db8ef907de013c78182710196002c51a87671bee000401a803719361e844938db51d5e3bd40c580e305e638ec86d8a8b098a007a027c0d11dfa0edc77c83ef0ec235642108eff1cf20334776882d07f2028443586f50002141477a86750de61174027450599361412435c0d11dfa0edc77c83ef08423bfc73c86a30ee221aa44ac4211dfe1d846ac8e7901a23bf429480cd1dda20b41fc88a510021a8c3b880cb107e3c0c77d837f0b1645a21d5c3ab1b690b760af84ab05ba38ea210c4211ab21d861db8ef901a23bf41f783f9016e43a463144bd9ab200cc0688efd07de0fe405b88d50d521d843b5841b0a3e3fb425580b7013a36e40378dcf097910861db882d07f202dc06688a51dee10844458057006a22aa210c0d11dfa20b41db8ef9114a3bdc1f783f9016e1a6c35187710842147c0238e79019a3bb40688efd07de0fe444a8ef514f22a4c77d89170ae2222a549c3dd017d29e633a8d12912b0c741a88c9b06ce2252452cef907f202dc01c80570d461a7c3b880d11dfa39e40668eed07de0fe405b943908423bec28f81171c7601740c5801d1bd622921dbc82d014232ac1db4a75a8723bea1dbc3b722cd20b64168f0101a23bf42928e78905b3c044168a4b1ab123561fc88d4949739e41fc80d11dfa37443b588d58d3e318a416cf0111aa3bec0688efd1e0228e44168ef6947320fc3b4875f1b1d20b677d80611cf2033477680d11dfa0fe4416842f1dd520b602380cd1116094c41648d581a23bf41f883f9016e108473c80d11dfa0fe405b800f019a3bb4138826b114b3c0c2d38eea8ec7318c6ac400f8ed61d9c34f800f0002015a25ecdb507563bea1fcc3f9014212f48a48ef6897b03441ea8efc87f346dc068c0d10bb63c0a1d5c15b02be38ec07283aa86d7372471d41fb902e07460968df681a3033c6ac8033016e07441b5883300ae0dac77c83fd114a3c040688eed04e2033c6ac805b1cf202dc34d81fb0f42062c71d436b897a3bfc4528f010a6a03447768271014202748b38fe719163f64689857506d612ac77d866307f20f8487c8762914b39e40c880cf1ab20ffc0688eed04e2074477b8dfb0d3e318c419888b1f9247041189054897b074477b80d11dda09c40678d590066016c73c80b707ae1bd434d84bd1e020ffc0c887a0897b033c6ac8e7903a23bdc01983d70dea07ec71d815f1ced07ee34e86a70d3603447768271019e3564019805b1cf202dc0fd8c9b0f423bd40c68df701d601bc0ad926c83f70ff41fc8ef920163bea0e8c0d11dda09c40678d590066016c73c80b719560efc77c83fd03f63bfc1e986f50d36326c3d08ef50322062c0c68f011c7637dc445813d01d6027404c892705d60bcc5b890db03a23f6c45284c5272107ee1df8ef907fa034477682710b6e033c6ac805b1cf202dc25e86b30d4e222c0268571074207ec1188de3115736d423089ee897b39e404e809f0322062c0c68f011c7637dc29a8c8b022e12f409691b518a2076a2d1c62d262a460c33c45058ece21aa147d32b1a85042608488ab11a9042614781e5051e168c525829914ea44543188a390a0a35348ee810894eb0a3c2d18a4b0532456451c48ab851e)))) (q (q (ReplayFast.packedGroup 6 0x3bf41f7807d1dee0db405b84f11cf203240058db500820f746569497237a1a6c83486cf18d2189c019851f0a4e045c71d805d01b2062c0ae8149225219fc9ad8431055e1524804403380723bf403e8ef7292e1a8437383ef016e39e40648069001636d40008033016a09a405c8e3b098e089c28e802b14a6413a05cc05d031605744fa40b79cf200e477e80c900fa3bdc78081910a4a024c0dc815b07aa003a049c07d1dee1b9434f949680fb002c6da807d1ab200e401d81651cf100e60388fd9007101f6023800100f646ac1bc9489073d01ce2638dc9005650b2038c00b027901be213805589d20e72027cfd91df100ee0058db5007609bc77e8dd51dee46dc1bb8c7e807339e401c8ef9001636d4060804f0d361a84373805502b605946ac93a11886131c4198f01102e46d46fb405588020004213851f0a6a06e40c88f00809f03040058db5006a015c41983791c1a08d201cc00b1b6a38ec06c815d031600d4060804f0dca1b8c34f86d100ae052401c8832809f03040058db51c76062c0ae8401000243740dc403989563f2a00fcefd003e0ddc7ec8efb20ae031428f8fd30ed21a9c01c8d59008e4bc201cc00b1b6a36e473c4033801636d40d381a31bee39e471d815d09f5007e77b851f00aa3bf2005c037001600cc0278df701c6007c77e816f00e600e200fc01f1df2100c7f3801f1df201bc019800b006e0e049188cf8809f0454019813a80730dd46ac401f80de3bdc0198eff001600dc28f83cb003e110c274846501d200e46fb8477289e1e1c83486c3102e4fe44a18f0106d63bea01cc037003e01bc0198f051dee3bfc1e5800b0a3e00048958e791c7600e406080570d421b9c50e804e803f00cc77f806f1dee0f2c0058001230235640388efb00fa37dc73b8c63003e1a6c238874b1e02373c73c81a705b901f60388efb07ea002c0378ef700663bfc1e5847722f2374c3aa84ab1fc6250c5988e3a80e3000400591811ab20ea40198eff006e147c03e8df708ee01c439c8e790126523471d40939966287203ec0331dfe01bc77b83cb0016318c34d906918c23c049e6839480e3002c0198eff00de3bdc1e580370a3e11dc8bc87551fc61e244a1849f1c7603f407288f080df00cc77f800b006e147c0378ef900fa3bf46218d5900e23bec0498c63003e1a8423884770dce3c046fb81a71cf228749178e3a812701bc77c803307a63bfa038c06f1df200cc77f83d3006601f477e800b188635640378ef900963bfc631869b0d421b0c373878900e2110c08980e301ca37dc71d8477128501c60198eff001600dc28f944f093a37dc23880e300e23c0203ec06f1df200cc77f800b00020f3c03e876b0d3e46043b1407d80de3be401980b71dfd01be03783bf1df901be03e8d5900de01ce0198eff07b2318c35187710d421b9c05c800b006e147c20d83f107da3c0477d80719b92024c71d406f80160004027837701c637dc0728e3b032603540198eff006e147c05f811d0d8e1b94049403380e600cc8708ef6806700dc03e8d59006602e402d806f1dfa14d473c8f01032203c477d83f706de057c71d817b0eca1abc03886ba82f7039477d800b07c212ac0ab407180e20a540bcc5e11dd9057e0af82f681e33f64039406f80e601bc1f680f080fb0004005918080e73be40398efd236e0fbc0378ef7018a002c01b851f000247346ac919318c501ce00580731dee118466f4073806e39e429a8f0101823be41e6803900ae07ec34d406f806e147c0bc400b995600dc0058d590002010c03e400b806e056c0058ef71cf201bc77e81d102f501be12c8e3b02e239e40058ef7006e13ac0398eff08c201ba039c0650172056c28f8001077e3be41e98c630d3a1a8435386e7037237cc0c78f011dea101448586cd1dd601cc77642599cf2002c77b804b006e147c50e86e50d3e1b1c63181d104b23bfc1e98ef90a2e166440f4259806e118429a8b991e0204b41bb8df71df2037c12c41d191ba45848db406fa2c60e7201ecf0304e23bb2005c00b017639e2005c03700de37dc01e815b0a3e375477e8e79031a382c2f0800b1dd901be0e8806f072b38ec01b851f07ae318c35086e70127287473c406f82b601bc77c83cb007a09ba037ce79007a056c01b851f00de1a94355874b0dce06e404981911e02402c67b8efa84df318c05c915c846b178444541d1825a3bfa0bdc0c918c61a743539260801f37440c880c90ed61db4007869f0dce318ca328edd1ab20a5c75790811dd905e6a4b86a30ee23efa065c001003a09bc78186ef1de9013e8c08d58806f39e40bc80010196013c01b8cf9025a37dc0bd8fc91df220cc5bc847f16b63c020bdc04f1dee3bf41ea8ef71dfa525c35187710182107477c8fd914e905e60e8804f1dee056c0bd8efd02f237546ac417b83a2030411a817982f205ec8a04235809e3bdc01c815b0002356403786a90d3e318c8a7883283a3032c01b84a882a70ab48658e3681973bfc01b8b87009e3bdc7e880cb03a23bf428984ab292e1a6c3a588191df6102c7f0851a81973c0431d8eff009e3bdc73c85231392167477c83c50c9602c43188fa4809f013c77c81531dfe08d47808471019508d60a980371dfe2e1c3b9925083a33f447f08f9c82a700dc25480d18b3e0e72065c3d316f1013e01b804b228900de02780370275) (ReplayFast.packedGroup 6 0x24c03981f50a9a15cc0238261045200142cf82671b22197c00d8ec71732184c36280170b32508c1e28da30a0202a428493370f2a0262054c0b50f4e034a039c0a900e6167c2a680ad12ae16c4868895e815b02a42cf8093015a364c00990390bc601cc2cc854d2846368c065808912b202fc069853d03aa138c0d080b7000a1d644bc80f316e5032e2cf80931b26004c81c85e31b460a1c05fc0d30ddd02b605480730a9a024ca118da3084a176c9be920721a2255c1c3828913764c1c05686fe815301cc049854d2846368c30986c5015210942ed937d240e230c4ab846d137602b481386ff06be33f41f440a98c261b140498b790b3e178c6c985b70132077405480bf21be472c18e80c50fde25ec57083bd172103164bc8adf29062e8205fc0a90132077404985e30b6e364c30986c516f2167c2cc80bb928a20ac3ea87d30e323eec4a4937716564f5c56b40a9813207cc0498d930a9a27646d1861309c6409c21e8fe91196480c4ab40998b3e257a039c59f012601cc27480990b3215343ac80f3000a508c1e285831005026604c80730a6e02a205cc13111d902de82a90d118b902a604985990a9a19eca1183c50ae23c2410e8da880e702642cf80930b321534a1183c50c26147c33080a90a6a27646c98013016e15c433d8da91e123a84061826d017208c418a88cb0d7e23b4039812f126206540de8713053502e604985990a9a19ec2cf8d930026178c6d1903901a61bbc0ea850905063cb205bc0b7013202a429a93b90a9a15cc2cf80930a6a364c0099423260e3fcc66f924908960dec864851c816f15342b980050b3e024c04c80a90a6a364c00986130cc21664a1183c5277204c43ac8ff3239202dc12a8d910a021e5205bc099015214d49dc8694815302a42ed853c8153184c33080930a9a508c9be92070bc602a4309866126fa02dc12890d0816f02642a693a509464c1a056c90b1b0e15cc8698379104a0e7a04cc093013215042ed937d240e109429d854d2846368c05683e70a1202d4461822d016e14c41cf40b78a9a43442b940ad8bb6481c9be86130cc21534054d33707d215cc12883868133024c2cc854d284613ac27184e901324df490385e31dde4a149d083e90a6600ac0548da30a9a11b435c81348153434c2b9859f0c26415449581ab02c5026627484e309d6024c2cc854d28460f142e285db0a7e14740d3813519be33e498f92bc8127024c15185dd0132509c9be4099a6de0a8c1c3854d1b46184c2cc85e10bba52ac04c930709d223e429e82830816142435e4093a6de153404985e1013215cc1bc93b9073d02662ee937d12224342049d36f1fb200649b7854d2852184c05485dd265a4df4362824d0132409c4ff8092815315342b98911265902662cf801700324dbc149861316d2003402580050bc21774996937d049a409c049815701621c1c4ab87951f0a2492049c54d07d24a4c1c389110ae5022600b802b239e4c1a03ecf29284501e610d8ed880e307ac0f28a3a80c71bac51781b311c1015e2a990f08083188c27c842b091219344309061071a1fac547904b031e03243c283f304fa1b24241403b885a0b9201cc209000100ce07f89a8803f0874795400f89d603f2005c209150d000673c801f00023bf429280c9001e3bec1fb819100c213f400080391ab200cc77b801f1dfa1494064800f1df60fdc0c8803b001602a4781827104ee3bb4775807902b61062005c001236e1a7c0008efd0192002c0568db48077000400f8efd0a4a03240078efb0ed63f4a019c001003e3bf4292800f14723bea000c03b003e003c77d800b1b6a00046ac80bb1b72022435240018066000477c88330076002c6da80331dee010400f8191001e3bec06094d111cd00060008cab1f92006c8a7807b1b664f4a01ec1030da6317a01dc5e10bb600f2019c00b026600cc71d803b0956056201dc3bf1df200cc71d803b001e3bec1b880c1003e0fdc0c8806129221aca01dc19f00ca000413480b5080e3c0c1388178806703040058db50066003c77d801f07ee064403084ad18be1b5436780970dc206dc14b81788067002c6da815b02ca310c6ac401f80e23c0400f8033236e3c0400093a680673c0400093a7001636d478080350182015c34d86cf0d861a7c019800f1df6007c77c83f500c200e46ac804700c637dc06b818d02361e8401d81a3035238ec77a83292251018e780803300723564023806316f2007c77c800f1df60fd41b8800b1b6a00d406080570d3641a41dc86270d3e121c0308001195632b40d3803b031602640c78e3b1dea03ac92686ef05e63c0c86d8577005e070433f80db01ba445c21a403b80c6003c77d83f500c200043d08269019602d477684131e0626d49378eea8073002c6da8165007500ce0008033080a00e42134033801e3bec00f8ef906e23bdc01c80330ed23bf4064943880733bdc0078efb0a3e14d451c8efc8067002c6da8041001e3bec000803316b63bf2019c74d0ebe20641cb84ab0ab6028c289401f8002002c0199161081e3f9c1c0803919a6007a01cd1670b3a00e2027cba50a2500e62078fe70702006c000800b00664584254901328da145403d81a31ab2298c01d4033881e14d4213400f9cf201f477b80391dfa0324019840908163be478080930792064429281b902b6003a019c04f0072)) (q (ReplayFast.packedGroup 6 0x29ea1e4c109029e2cdc0a78b2500622ce21dec33d05463dba1dcc989168606cc5ee43b7845607f21d5c3231d2508ae016855904560e7a1d0d33b03f90e7e2d68d070b610e5e00b802921d50e567918f4306a23a32145c28b0bc50dee1048f1286eb10dc87e437183ca07ac517946f24ee285a1b7c64f1be10d861c8823c86532a64133427983d60ca2042c3070109047e409912f23bd03be1b08038810b4b8c2cf81f9010a40c4077837528cd03be2cf80ef06f602147e08fd120620dd45bf8a9d15720e5455740ef8c96181413c837b01de167c042836f1f823f4481892e303f207ac1b8811f0892350c3d68721238e2a2208fc1eb1fa2047c4df89c5139e0e561d884f9091e3b8c8b38ee8823f047c4f8437186e2350c4e3811f13ed0dc60f587ad0e42471c540411f84120dc4000811f1e2909e6818859f04f22dfc7e090571d06514c97f4279810a15141c5836f04f10e3618b90a2871341941b3428f89164c3a10bcb5907ae0f4c783411f87860f140168216810b167c325860506f60e24077836f1f823f448188085046207e408f8abd189201c415685b5193e407208fc44917c103be26a8465021102161bd836f1f823f448188085153e2af455b8ab1139607ac52786710e2e3eec376866a810b0dec1b7864b0c2e180c7e08fd1072a07ac8c291c70fee1c5c8448085188a2ba4195915b04461652042c39503d60dbc8e3871f0ef60e241bd864b0c0a3f047e883971b6e02146058f191e0a26dc08f828f18722cbc5904085872a07ac1b791850fee471c38f877b072e36dc1c4837b1f82192c3358c6d063a03bc0fc8a19071a02121cbcfc117910e561c4837b06de192c7e08fd1187a308462484f9072a3dac7eb8f050efa3aaa1cacc21187a123c5bf438d9e0a3f5a1c4c37b06de3f04818838b0712167c1c681f9072a28dc51189fb03d6123c76a43958712167c0fc90311f820dbc1bd838b071a079497b8b7f1daa123c610438d956230f451882ad03de1f2a1c4c59f07120e7201bc03704363b5a1c4c31501da45021c0cc27157a302c4db8bb108561384245931686f740c4928853b0a7e17849444379936e03fc60540db81b626aa1bbc5dd06cd0d8641e8d1b06c10dd67e090310412000441e8d1b06cd0dc610481eb000232c476a436f81ee04f21b6c0ff12750dae6118b0506422d5a1b2c07303f10ca60f28a2085e72dfc24d82f285ef124c61142f3a6862dfa172d09d15d10b863168adc85bb46b447642bf855a4ea419192db04320b4214dc64911150a5e32c912d0e42527214ad09b15d10a3e61c8431184d0a1e15690771c6d0a0e2a285c684df155c90c42698a8a45dc0f58eb084b30a640f386fa84ab0a3c5d4423d81fe08ee0f582c704f2114438f42379f8e352c32c829303ba1cdc7cd825e821f1e940f58862820f043c0838519117e425a088c319022106e630181b8814b02942a5423586324f6a116c0bf12e1089e26c91a083f7306c55d41d58a1a4b4a0e8c02d071107062a68d9e837b0c5c70741b98bfa0b820dbc319118d06ae2538ef124a214ea0d3c307094e114a0d1c4df047608f40b6419f8bb61ee433b41958c4610ac1908563209641043fb855d1e7905ee99e83a082f30c842f3416f85464d340bf415f8276167c2cc830902be1544109800102de2c240ee94a31562186c31f87d50e324fa4160415f8b32167c2b8815f000200140b7cab304122f9a0afcfb31a364da43da8f1d22e104ee09d859f17b905662b891cd04b504ee08c81dd29462a0208ecd3b15d1046e6588fb302fd040e181823681e7050457440f186821d4a075c54d1e5a0e1c34540e98b8a42b490382230b121be2072cc5112ba03dc09f8c5481c73c149b2901281b703fc5dc40d983ba03f206ac809177102fe27180be81a707ac61940cb958a4d2205fc5070a76141c47b84a7017b01cc2d040b792b61962056c59f002502a684d8ae2813303fc6c5400b97ce002c00040958a1a04143d340938a9e15ca042d23f1dad01ce2a68da30126508c0398099008a02dc04289d920f24802042c613016e409c25580a90126166405693470a9a01cc04c804d0b3e004c33d8049008a077404a80170032508c1e2851f0bb64df49038d8712ae02fc2438535019604bc31e87d506360d3c05e822f06ca18e415f80af04d2183c8288429032a03640698e191d3e021437186d128ba394410e8e3e81a7065406980d50aee0ec449a85df1295035671e8f131cfe37e4060868081a7034c2bc80d481b3254c9f289b681ab087474340d3810a1ba43cb80d30b7a27d4104880a81a70ffc1fe821d1e75032e1b3831a817f138c29d8135027a14240948301063502de2a680730132006c049942307d2025479640ad8a9a01cc04c8093008a025400d94231b4602b42ed80d303aa41e41f48f2c815b01cc2cf80930b32153404c80a90026011404a801b002e508c1e2861326fa481c2f183e9204e361c5c1898906ca0c6a054c09900e6006c2a680932846184c85685c5240e0fa437c8d87204d026604985990a9a508c1e280730b3e001400c80f31006160c5c140958132024c03981f50a9a15cc02380050b3e099c6c8865f0716184c3628ec70b322f9c00d8b990032418c00b9423078a02a42ed92070a76121c04a8b7324da3e344ab40a980e607d4049854d0ae6011ca0d82668133) (q (ReplayFast.packedGroup 6 0x4ee42518a011712310c7e5853b1b063232004c8d3004e01640818009060a0174030805b1aea05dc72c410390fe06840048103068a184402e806100b604dc43a831f1cbe05d46bd413783420024081834500ba018402d83211cbe05dc6bd410380ba21dc451889f10b21f2439b87fd190a226a004c05d026e13c40b88009020621dc42c87c9216e3202081c1b5026e13c40b8800903020684081805d00be22b47ca86210c4a07bc467859b10e1060602e805f030220da004c1a1026e13c40da822b00120b0a115c1b5107209cc43b400982e206d40048d7f034204dc205822b0e860a3c5d4422b80ba016c02f87090e5e4844437822a82e306d40048d7f034204dc20588a310aa22441458171051f0c742be94c082e3017402f817106210a2e44888551146017443a831f288a05c63978743175100260d081b5051606d402e805f001220e49f388768013068409b873b00ba017c0048171068a215c1918e4482e3017402f828e801313c402e805f115a0c8431086250c4639141a281a906920a347218e3905be00246ed413780be04dc0b8829f00b605dc6b542c380ba017c41c883710aa22b4311884482e305c4161433790b20c8442b428b90aa09cc44841718aea04dc14f81a1245205c419b828b11fa05dc6b383b111710a2e02e805f09f218844428c1d113505c609b829f034215d4914817700b6017c6b385791aae05c43828d6482e30a2c33288a311220c7c43a4137853e04dc0da8611273220143d5822f11a25164014927f0c6219140b892ac826f16a414f81b50b4e18444ec85e3045e00a4016807d0d0a4f8c402817124fa18c43228647025204da14fc29f0b4e0a7c0da805d00b616a41a38d3506860e221a3c34700ba016c1a18d1d079234cc29183768793017402d86491a4d0d0e2008342868f0a7c2d481b500ba016c1a38d310713178c4ec90cc86ef06840da8376868f0a7c2d481b503420d1c1bbc59f06ed0d1e02e805b0a4a178c4ec90cd1a390a7e02e805f1c9a0d1c1c48e4b26fa06840da829f06ed0e26200928b0b5a139c2c0429f80ba017c14f437780ba016c02f889f122a2ba4426890924221ccc3868c2c868f017402f8e4d081a16dc62681a100ba017c71283370a4a392c1a1c0cf084d0cde02e805f113e24545748c1d0c420b0e2ce88ce853f149471241a18342171498a41a18c5a06848ed428f860a390a0d0c28f036a068414f867500be017472785ad00ba017c2a98559119e48a47238579159e38e214fd3850c5a18442d390150352130ca2a41a1851e18b40da86110342169c98a901510fa51520d0c28f02ee045c73e8d8103420a2c1a1428f836a18441478175053e06d402e806100be392414485c503b50a7e31691da82ef18440bac17502ee1982147c62d0c22018402d805f1ad232341478e7d202a21f42d28ebe851f18b402d806100be35a4646861128aa0a240d0887d0b8a1ffa145c05b00be0c146b141b5836a522445d88c500ba01848e887930e6e091e6be887e83cf484443f4059a2ae009c25393f700b6017c7788245246e13c40f38273110621ec442848b00b2166c4468391048d079e02e806100be20e44218845106e20d46be862b0e6a22b43c8885523a202fc4234181906a1894456410390ee215c9c7889080b321ec442805d00b6233c1a383b11b0a05d47344027804e0164072c4a70109029603988e480b30164429802700b6017c4478d7d0e661c3461681e680ff47443c58c6a80b3009c1d688e900b21cd46be888e80b30164417805d00b61b7463540598206009c70b85fd00fe0c74275831700b20a8ca11888f038a039407b80a5030202d20f3c0731235040e429802713f2246c0f3805d00be3e54447407f911e35f4398900721be50344294027804e01fc08188d2838b482c6be4103918a021425280810f261cdc6be80810f1e1e0c3bb8883110a21ec21684f318e6287c0e2888c8103017403091d11f62236a03fc02700ba018448988ff010a23cc21884a5021212d43c987371afa2ba2013c10311a61eec30880850c9219148a6805d00b6009c03f80810516349c304909909920ddc2d5428ba8b20a7c3d5828a8103016c02f8d6280ff31dc1c4807e804f453402e805b00be009c6b1928d1c85009e8a68d7f004e02bc19b8acd28b1009e6bf805d00b602049fa8027159a0544a2c8d27121a2762040c05d00b65154800843f003205440408d268457167c44641c58b36233a081c8c911a6040c115828f09be0a3c139862d208a017402d888301fe31ac80b81c4851f203c139cd7d055e1cc48039378845718448a641038c5a184402c914d020608ac4034103a08e137c02e805b04e605ac08186da84e718b402c80ff108608ae18383150f9d040e3bb9007010a121c71b82c30bee113c42f81031085071643d8883051e22120dac4e72449062e44e88a3017e227a088c5b51415037e0cc9487029e056c08889f11382281c30f863f0faa1cbc3e987230936187c4f389d51b3a3e3c65a923914be07146ee8273031606d406f87030d221b54300841709ae3ffa088c19929120eca017c43b086e10e41158111005d0ece08483b317722df40188bc48767156c52a83cb07220ecc2f984970c861f543d2856703ba0f243ef874902121cbc0188199290e280c18c8a7d25fa2b921e5cb7714f6126c32087d50d5a) (ReplayFast.packedGroup 6 0x49b413990d3104a19cc84b427386ba23e4231813280fb0734039807d0d1a35dc8568f6d0df2492c1449183104901f60e68f6d070e42b42a6857300fa434499e83e8839b3db4856854d04e615cc0e690010df109ce039859f215a16648f682731b261d6499642738f56493c11742498b3e01cc2544243994e2b8a11fc49b177106760ce863f0c3a42845e6419d8486190c31d8b870c8608fc69f84870c7e186c30b819d0626082ca448107242d08fe32190a1047d091e2198af8848701cc31d868905a508ae0fc80fc831f195c1ab83530492063c424420f930617942f8908483cf093c9e741d7857e416c23d90a8801300248a94041801201020e2c00913e906d600484548343002448f401d801200720c5c0092271060600482ca80230024008417780121aea04bc009012d05d6004868e82e33d4c2b88ed282d725249f289d282d315e479140ab815608420afc31909ce4b447dc85fd211a19da0a5c4a5010904de2da8564811f18b4047861112e9029632488ec811f08b43dd808f0c5a0292047c08f1a7e04da047c305011d04de9cf862d026e02cc05085cd077a168a09bc1370c92023a09bc08505c101ee03d93990a1a040a03dc07b0f72040e2ed931480f718b43088b5d094e203482186c5084a3bc42f085db202a4c543de85330206098494b807b22f6001a081cd1911e23a6409a40d5884e2d6c82c40a5815e476c1a09280811f4d745bd855b073a16748d68bc3176e4b3c5e9408da37603fc882408b82320ce40fc40878c7e1f5438c909b15cd020e07f8ba3058e052c8414081a40e12ec33040618a1e144435e405f987a0824557405d8c6a2a1a02dc0391541009e94281d704250026013800900b61f5431f861d00ba017c442808111e9009e0138061001102060f58f9480c3166497788ce80b71cbc123405980e613ba013c87f0faa1cbc6be40098206057c013800900b221348eb86db0eee234c02d88351012210c7c1884480b7009c004815f00b221348eb86db200e234c8bb859f10a10166004802711a6020c047808b011a01cc4288ef1106a167415688cf22ee082431485450e3a1c5c3d487b30e464bac752857f05aa194c1e686b108fa42a2004c1e5053201840af800900ba016c02f82430e161c3c80386dd23ae31ac04082c710da217c07b886500b101860f28027010e07e4469815f00c2016c40483050b3a327c7688d4f2452245c16d88a9041e2dfa043c59f11a50206156805b00be0a640f2808680ff13cc7d884310c4e0ec4247936c804f002440a80a501aa009c03f88ff113a475c36c90891afa221a03fc027014a234c03f80610102227c44d8fb10f1e401c404885922ee167c4504081826e136c05288d300fe0174030808111e610c425a878f200e202443691770b3e2422040c4db00ba01848eb81b30db21b74808874723ce12ca03fc169014a0354013808101fe01fc0e288868103237c5dc889901021e2c8eb407f80ba018402d807e82d30354004805d00c2208c40d91d10f261cdc6be880e814b035400480a502d205ac41184d9103505ae26d84e111bd05a646980a509aa128429d84f101aa00240b4880f09b6221a0b4c8d30012009c02e80611afa071439a80f70f221d7421484b7104622740b3872d02e9029646980d50012017403080a509d2128429d84f102d21e4c259888702e207120b4c0a501aa002436f87371afa017402d816b101d029602e8061014a1b6c36c9007202205a446980d50012208c46f80ff1c6e05d67788866814b0354004805d00b602944118c6b11bd0296469800900ba018477880a51036202c8e8878f200e45dc0ba40a580ba01840528169a3a212d421888da814b234c778878f200e05a442f9177014905a602e805b18d504de06a800900ba018402d8137120a20c40b4807f11d505a60b48137122a002441880d5120a136c02e806100b623f421884b50f261b7c0b5c16b02e303dc02c413782d223240b88137004e225c26d88d3004e017402f81770f261e4439b87fb2422221427f90291de236ec19b417780ba01846f088c082eb01cc414413782ea1e4409b417581aa00240ba8822826f1cd409b417580ba01846f0882082d3057c01380d500ba018402d8175120a228c0d98169086223f20bac05d00c2040c8eb86d92022375c0b8c8c501ab05c4013887702be05d4469817701aa05c48eb81b30db61b7c36e90070f461d1c71b91bb06aa03dc18e8e7d09e229c42439217110505d60bb80bf1191035606a817502e222420bbc17101aa22420bac171017e2ba4469817102ea202442b417582be05c401388771106475c07f86db0eee36dc442417181aa00243288171106202fc4138d7d0e6e05d440d81090cb235f4398877711a6002402e805f1f2a20842448ff50ac2167c4144175838a03dc9b088d282e3234c0b89363038905c60ba805d00b605dc05f8171177105de06a805d00b605c4475417581aa05d48eb86d9211235f20bac4ab11a60024013805d00b6062c40884df1afa1cd436e8c6b02d64d8c44c4171930e35f206ac10301aa017402f815f23ae1b6484481e682bf002440a40d5804e225c43f805d00be484439a86dd0e62401c004881511a6017402d8c6b02e201cc06a815e82e3234c004885b121223942538e2a826f0024013805d00be203c90888108207009c44b405989d2))))) (q (q (q (ReplayFast.packedGroup 6 0x18d459b83b302722a44301935f0446367457c413b8c6a01741d980fb027604e402c842b0c6a4b0454e8b5702aa229a09dc10901f6017431a83b30276185c0a3863d0faa1c6409c8bd11a7205560ee80fd0c6a180c9af82230bf64b4418c815503ca277a0aacd9d1505051e31a805914b618d402c85fb0e321dd422780ff02722d7c4b184e7074e238469c413b827210b402c86170c7a1f543ba878d089e2f6459f842d01fe18d430185c50b560f7425a84af1f6213c454e84f5028e449c15693bc80bb017409cc00b00f9017602e862d17c5017602e862d0c662f9c08e813908562efa09cc62d17950476854865304d10176316805c81f718b45c3405980b200d403e805881e3060c487818681d33ff4321408b9a320462030ca2f05290166173808b11ee1764319848100b203a407880fb05c6018433781ff01f9018602c80bf1a8e053c17980fb00b2351c0a78f4505c602fc0308a2f0239018602c8d47029e03c405f933f01d201646a3814f1e8a18f43ee879f01f64acc03084f10a5610546c940fb81e203a42788059017e042407e81dd01f60ce40a78f4521fe047431e87dd21be1e7c33a91f08237426c4538a4c822f05ec80940f189ce0c5c07485110a1e03c407d92af1f72294c5a7867881f701641ef40f181d2016407880150cea139c05f914d0bfa16ac08b895d07bd03c615083de81d3016431d80bb91ee168202cc05900f9020631382b680d7212c2f1400b80d6002c01a80730c2602ec8568f6d0b8a1be412582291f5e364c9cc84270ffe02047f640bb8b3e00d400581dd0b3202ec5f38aef16862fac310810b27d616dc11191c2817701cc01a80ad0176166400581dd268a1f743cf87d50e32426c5618cd101d22de45708b9f241d03a624d894715ca401457840bb8b3e00d4005856f03ba16640398ae9052a1c5c39090890fbe03a49a282af17ce2dac62394070c42042c1118f3680d7166400581f31b46167c01a85710ade07d4039865f119609448e990ad0b5a176c03581d1027210f414884a90de2255a05cd09b048501ae005856f04a216b42ed85b7215a16648e982572846232c18c865f03e6418c6d1859f006a15c40fa81dd00e60fa417f806b017202ec1a281628173300c05c846481770c64015815704ba07742548b8719f2366c6c880bb090a09d44d740c58a224b2a061d29101e2178a005c59f0b3201cc002800b01860c6441d801301f61d645c384a90c6a04143ad819f04223ae42ee92911706184c37892ff0ada3fcc16b83b48187167c002807317ba167c0028b830b3e001400580c3018a2f2c96584f1252216dc03993410b322f9c01a83b1091e0f043cc83b90a5903162cf800517d601cc2cf800517ba167c002803500e60ee45a18bcb12de2bba061c073006a167c0028b43077201cc2cf8005063a030c1aa8bdd17961d047dd866b17d5030e061800b161218d46d18f6d0b8a1954a2b8676818701cc2cf84a900162c2466f8bac8017167c01a830900e6166444980050b3e166400540bb833a1f5438c807fa1363362035c0bb16f100d61518035062a184c3308301251100d686f806b23be00d4039920720ca0cca035c06b006a02b42cf815920ca1a1a035d2e3018a00d403f85990b4e176c94280ad00e6016493482a3069e08c4784931f1b5204bc061826d21be385469789071bd21adc0358174818b437c18e803514d2167c05680590a9a41940ac857303ba528c062407f806a0a8c18a817f04c602b489a906521bd016607d8613062a437c96380351cda01640bf92e307ca07d40f9856f013a10f48b2834d07ce28f202cc0590c260c5433082a32511016618090df00b203ec17180730b3e046c03f8609087e15cc74c81e68237016473681f503e610f403fc03521be426407d8315258e01fc2d384d280ff06a41a6405980e6477c9cc92e323be03ec30983150cc2437c96380351cda15349d29207069a07ec25f81f5147900d614580350b3e1a1a01ac03505b60a8c6c9859900b201cc3098fe91b12167c5f390df067a055418e828b023604ec6d681fb03ba44347b6933707ba03141028d951796117c03f87f5042d08164d3807f133d07ee12d8c43161101661518059040a07ec00a42058546364c15180151cda16640398dad05160a8c08d8f6d0676092499b859f280a033c5c3802b037a03dc5cd8ba1171e335c56f41fb806a0b5202cc61300b23fa201ace6d0b320a2c08d80730276184c7f484d505460d3c11882e301f640b420a8f6d067609242cf84c1019e07ec5c382df006a0bf44c4863f1ffe1f743cf852f032208146b8821d1ac10b7e309902d1fd20b8c07d82df0b3e088c145831d00e604ec17087bf14a22c1c98d8afc85c340b473682a305c60cec067825b03ba01cc2cf8b870b320a2c0fd929885bf0a8c982817e85b7437c16ac31d000a1664039828b027607741518d93082a18ec0fd863f0fa61c8c3ea871921360b546a28bc92036291a16aca4920362c3a165c63506610b0ea44807c853f0c8c15687490e421a5c1a9931104323fe2147c1ef060a202464f8109026d0a2e19c807c84e70de41c041d9860a27f209bc1ef026d073680e85f723f9024e1cc809282734acc09c407d80e6153485681cd00fa07642b990d124ca4cf448e41d980fa0e140e68d891eda42b4309839b0df2400401481d91d32) (ReplayFast.packedGroup 6 0x644060851f090e02443088cc50bb6332c1ff817f012e1b9c0ac80bd083e15d40da417f8122332ca4c8277195232f4097c5932509007630886150952007421180911986184c10f80ef1941007664a81910122330c66d85db07f6339400e86c7025e31f423f8131189631ba0afc0911992184c308821d0b4232e42c9815f19d505ee0488cc10246184c30a8009073a33341e68ccf21de05d610e800082bf184c30a8009079a0e74671412382be02442f1884b0012196c308861518f2048a0b5ccdb07a233720b1c58b0b41057e32d84870a72527a0acc1911db9055e1ec8008828f0db4548411181220f5c66140ef86c63f9a048c0911fb2184c308946b0b41024600486130c2a1784048839d11f502462f080090c2618541e887f0801300242ce809081c30a7c32c400980122e02051c57501dd00260a38869012204443dd80a300122c92051c0a3022215d45928091010a0a8c0bf92850535028e0518b790122167c5bf906d03d6075c048903514d1028e5bc80910b3e2dfc08880a30c2241b40f581d702ae0c6496880e114d1055e0ab8159012219241a78ed720663b2c7388321173d05665bc84f916f9055e2538090801302442cf8b7f20da077468c836302b200240ab41598122167c5bf81110aea197c18c825d04a22de41e18ad1064207742a286210fa2216c43c810b027e1c5c1c585b71f7640640408ec9204610a4024847908d634b44b6415794d202442cf8b7f0a8a188408881572912455c93f8b7716fa2dec21684f715a20c84157904082af25ac04881dd228205640ab880916ed055e5bd80911de2055a0acc4e309ca2df483981b3157e2b420abc42d02ae03fc163871720322ba20abc1b316f2055607f92c4822302442cf811116fe41b468b85ea81c302443188305101a144c4bb8ed681bb07ac004c621023a082415683230012416c99c81d70bf216ec2dc80e10301002619182ad0c42151493590210fee1fe43fe81f103c61c643e387270f621d242bd8e3701ba48341aa837308fa063400441478b3e0242051c0910b3e028a09dc54506560ad4310820912d20b4439287290bbe1ecc23c857e8223195c04881110b3e09a45bf4111822202440a3813b148205547788fb682ab28b4048413b8122167c5bf82af0cae04ea0a3c0910b3e2dfc32b8d9713a504ee0f592df25d5044608880910b3e2dfc6a187ad0e4208c4a0681f9148218c409d8ac120860a3a09dcd430f5a1c849bc82ab0122095412c831d040629aa088c09113d2195c13440fb9fb22cd42a988b081230244539409986420a9a048cb83012206743ea871901325034568409982722e0c048819d0faa1c64005800503ba05aa048cb8314d200140ee94a280cf138404c40618c7604e42d0859900ce028c04a805d021201840ce87d50f4a1dd40488111072203ec226411180ce06743ef87490fba1e7c04a805d00b22ee459b90b112f903ee2f980d90acd0246030819d0fbe1d243ee879f0146024402c8067012a01745dc8b3721622642048c0670146025408485e901fe0242078c951019b036484d409180ba2612030c05d00ce06640308a91155e0db4739406180ba019c051809501b2229a02ec09100b201742e291db0cee4a04144907d00b2019c04883b3027201742e291db25020a2469e8d8d0c7e1f743cf87d50e3219dc0d4925d1b2610544f084f10212139c87f83a70a560182048c05d00ce024406691db068234fc2e2810509ce1b2c0af82350169033645a809f82720b9a048c05d0b8a19dc278813923b60d0469f8105033a1f743cf87d50eea019c08481db081602d404f80910f6e131c32885ef15d2091c57b844f0a5603dc20a817d019a364a04fc067027201748ed8341063a171433b8105033a1f743cf8109248e17140ed840b00b204e42788515098e083424b852b082a364c14990cd083e05f491580f7159649dc5ab4095893208fa048c19d01f61f52033c09f00ba019c0ce87d5012a041473a805d16ba01cc2758319036e1b147608091016a049403a855480cf2d7405f80590b8a476c33b928b0a1a21cc0334095817e025445e888910821eda04ac1051cea01745ae809f09d602fc4f980b5012a364c2c880cd0cba03c207dc7b7041e0bc485f409f81fa027c1b240b9833a1f5438c80b8813f02fc02e91db16ba34fc2e286770a1a075483e809f0f79017602e813b01f602fc31a8147022212642468b7b0c9e13640aa8157290e280a0abc48d14422a7495f85ec82ab017409d8111091a051c07d86350bf61b140cc899d153a2c1407f8d008223051c02e80fb0c6a185c2fd81110d8a066407e81dd253634e2088c14700ba18d40888155114e2a0a0aac63501f602fc02e8111114e4cbc0aa41118c0617142d5935f028e017409d80fb017e18d431986170bf60774007866102ae077407e83dd017e18f43ea878d02222f4411384f1224e23745b68c52822318f43e981ef252a4764997855f0222280c1b78a0482af07ac8914155a3c2229c8ca414780e603ea09dc0fb00e603ec05f862d0c6a18cc09d8be7266a2a5408e8c0682772eec31a8617027618f43ea80fb0c6617ec0cc84eb074e028c92385c1038e286209dc63501f617ec09d819909d60e9ca438a10827718d407d80bf0bf6448c5488bf70c9e528c2f681dd248e003c1d380fc81f703ec02e80590276)) (q (ReplayFast.packedGroup 6 0x13c0d38082810f23b400440838106042401e8009179e2edc2cf8bd1011e0e445eb8bc3092a03a2041c03d2756013a028c051007a023c5eb8083010e025e32680dc810f03a401e4083803a00f4028808f17ae19340278a7f1de220240848137010628a4a3d83a68107014401e808f17ae29fc7788809021200242ce8bb717864f0c24a8bd280bb0ab4191866680a32f442cf803d803a013c5ea805117ae01741619489007a020c2c88aa6810701445ea804f17ae0174a449487140900f6027805117ae2f5402e82c9007a091406f403d809e01445eb8bd500ba021c30f948908860b0c0ad8b5f14562c3415794a3063e4a9497481ed1bfe2dd406b803c80a32f5402786630106025c0098aa7161a014494e8c3080a32f5404b80870106013c3318013154e2c3415a8b5f064634f411180510619025e00e8bd50106013c06f86c5012e504c4ed4097a90e2f52041cbd50106025c30c80c70402276a063cbd5290e020e3318083012e2f540ce87d50e3228aca068b0c812f2b9c5ea819d0fbe1d243e98fbb0faa1cbc38c804f02b6036467d90b927ae22cc0638191052609c41ff809704463c740ee909a81b3021c59d40978642501c18882b902921b5404b40d3a1421f7c3a487d31f761f5439781c922de33ec45990b927ae065c13b80c707fe1a42043c0d317aa021c0a7833f009d034e5ea8445010f2f5402c8bd10107004c0274057a1421f543978d5100ae389a027c04f00e6034c04180e118663bc4077859d1862021c5eb897f045a28aa043c04f00e6020c0708c331de203bc253859d186218a410482ad1346034c04380d90646054c27485f902ce29ba070c087010603840888be704d2048455541118222048600480e10106240c043804f0242173c61d92c90bd5048604189a714b20d845fd411181c207ac0418aab010e0444737866d17ad044604192c881c3034c043804f1de2023c2ce8bd70c9a044455489a520ea0382088c08f17ae19340278ef1010e09a487a85ea81b3268c5538bf7186203fc048c20902a5021e041808701b22d8c5638091010e013c0418b631de229740478bd70b3a2d8409d8b5281b303640418bd481b3167c06c80e98b3a2f4a06cc0e9009e3bc4329811101b2268c06e89368223194c52480dd161903a65eb808f17a103660278ef114fe188419082af1a2a08240a9815d0bf102361c880088107260404680fd03ba020c5db408d809e02340cc819d0faa028e07e81dd0e321e948c282c101ee17d417d8a00811b013c03980a3033a1f5438c804f01fa077484d808c8123167c5af404f8122013c2cf8bd0809f034c048808f17ae013c404859d0212002406c80e9131e2ee40d9896f15e903a6048808f17ae0e4411e89a1092a269206ccbed06c22662027c0d90e321d0c38b87231f7602440478bd70c9a034c53f82ad064636ec8d9920d1ff20d541a983ff033609ec063804f01ba16f206cd17714fd024604880d3810e2cea048cbcf17aa024406980a3033a1f7c3a487dd0f3e25344a781b3160212440d68f8b17ad034e09c8bd70012161c3ee879f0936133c4c081b31f162f0a048c09103ba2f5484d87190e861c843ef87171f760674051813917ae1634a0e85231165024607e80d321361c643a182af134e06cc5a5866717ae0c7418f809123b5034e07e80d3134e036409c8bd681b306cc4b78c1481470a140cc8aa6812318d4555408d80e62c32043c08d17aa01645eb861901b2021a046c0a302960424004808d010a121c18181230122156c0478bd71d1e144c2ce813701d22fb48488bf9142607ac1d88ed71ec20d8c08f40e9810a121c0a580090122023c5eb80a3024604241c8823d0221024604284870146052c004812302420244097927701fe03a2097c59f1619048e4d08bb915d2167c6578c2a81473bc404640578b6e015a046c0a3011a2f52051c0fd03ba528c53f408d810a129c2cf808d014604846088aa7037e268a090c14b0b3e2fda051c14b02120c1c0908a8d011e2f5c326859d17f20a0c509831501450486046808f17ae052c0848009010a121c1c8811103d60e8a088c999092a16744d2408d8296042400489a1154a2ee40468c0e81df167c55340e98b3e268a048c59f1821014619582b50e621cdc3eb87270ffa47ec0288c1080d7031c2de804f8e7e05da00ec01d009e459c7ec946a809f013c00483d70245013e00e80e9009e01ac8b08ce080d7007404882070a6a01aa027c0e9003a024430886150222013c0778cc6809f03a40278111812201aa027c6150c2618440048b5100c200740748111081e196c2ff8fd90a6a013a074c009003a13c430986110c2a0e74090812307aa0f345a88ce70a6a04240748240824700243098615073a048400e861102d603be29a84a8803b184c30a8009003a03bc1ce8121865a0f5c1e98cda81df007432d853b024603bc00e949f022343bc10e8cb681df007400480910c261854663839d022100763098615073a048c0bd815f003a081c0778009012232441e68c970c2618442d08593294103be2ed8009079a184c308861516a205640c88423084a147c0778ced04e20ffc098821f038a31c4651815b02ca44d462d40ef8c261844004861516a203bc1ff83f719e2048410e8cba81df0874077827104d632ec0978cbe81df064428f8613038a056c07780fc82b3) (q (ReplayFast.packedGroup 6 0x37407e817b072e110205ac0951a7902a6128831901f902560ac816704a203f2030c599015203240308cf5016901862cc800f00c213e45e3406180c2166404a40c98b3206742a98637011210a405480610212003c87f87dd0f3e15d469e85c3044602d4295841523be2f943ee879f0a5a14ac06487d30efe3eec007861921ae40fc13e94410b7a0dac3cb81a1090502d60078061033a1f5439787190c7631045748295055e501c0e88b668153154c31b8089085206743ea878d001e33bc01e913128d6082c1ee87af095d028e0c28af8812b003c5f24083974e031405a40579c1a038a017c02f00c203e2017c63b03690046809803c801f003c0f99489033203f40ee819d0faa1f743cf878d001e07cc0178011012a0b8c01e8057128e2bc4572919f230a13fc1d684b115d21244041409581fa077453b8b44805f004400781f300b2522402b8ac280230254008800f005e07ca04ac01103e2003c0f980df15ca2ba4a4484910596251a008c1f100222bc202bc19901fa25840ce402f8d1252240cc4011a82642843ea800f03e600440ac80a280232ba40078ae5092242843ee879f09f229c44a388b715da1f543d2801107163a92008cae9001e07cc572849121421f743cf84f914e2251c440802f26a1003e0f98057012a004400781f302b206743ea81dd03a61c643a7909b128d004600781dd033a1f5403087191622003c04a855b01524a9c00840a9801e077404a819d0faa1c6414a8497017100460ce87d503ba1f743cf878d0eea1c640f98319052a125c84d82c12952461415582b305620e4c1c780f700221b545ff803d09ce03d46098187024a31441299240812b003c0ee819d0faa1c64054400f840606743ea877500c200240b2803d03d22cdc007809517722f044f28ae2801f080c0ce87d50eea00240b2803d03d22cdc03081f301fa0c643978719001e2f0404c8ae282cb07cc07e831902c9080e19a81f28403426c576403b81fe00ec49081ff830600f20fdc4cb007907d6412803c83e7521c4ea81f1865e156c0f6c7d5033a00c2036c03d00da289a0f3c2c91d4e447a0f1c50301f907460ee811903d62f8a0d1c0f703a105b60d18e2d02d9075e07481fc83ab056c0db41a38cae0fac86c86db0dba401c3a382c703460d5a0e8cc55213a04fc38b86990999073e18b80dc839303fc62a41b79b220592081c649036d026e3d5821080ab3d5c7a884ad1ca90096253802521aa0154316812e80ab009402a85db004a026c06840558b3e015204dc59f004a4d2498a850d0eae04d2012c1cf004a176c80a4025804a18b42ce875a804b009408181ce804b00240e78fd10bc20724012862d0a66026c00481cf0bc2072414681b6804b009483781b6839f3bc4316853f038e142c0d241c9845a452a0e3c6f100110716253853a837f02d43de93a2836f36c475c405580aa15020dac2c30025007600e8e1c836300741c140cb803a032a0d4c01d074d069e00e8c82834b007439e419b803a06920c6c01d0b21060e00e914c83030074688417f803a25d20bdc01d227505de00e82cc82d700742c24167803a409a0b2c01d25a1057e00e90a482bb00741ac4159803a1b120a9c01d22d5053e00e8a8a829b007447c4149803a521209dc01d28bd04be00e8ac482470074a2a4121803a5162088c01d2829039e00e80e6821b00741af40f3803a4662077c01d1fd103a600e8fda81bb00743304089803a183a002c03101ba00144f780310b3200142a680dd00c2002c82a91e9011218ec009868300e612a400486f127324ab206ec0310c76037403e85990a9a001482a80e91c6a1f0c86881cf0baa0e7a074c5711b46404c07540e18bb60c2c90340dd801600c606e80310012035c0708057803a015a070c0e901de126407090e681df018454b936b138503a630f863f0fbe1f5403085c1053e283a070c5c11381015e0708198809f42e411994068063035c06f819901d208e400480d7009e2cdc1c8849901be03a405f80ef0c7a1f5452b8b450f4a2ce401886571f322d0402b8ac281df186430f8a6681d3002406b804f007a03740308b37093207a43bd87dd23f6190453340e18d8a037a06ec0d701be09140cc40d7809e2cfc54180e10c3e013c14280d701ba0434179863d0faa1cbc95c83db26a2245c575831f25f6511206bc00901ae2a0c0748a3b05ee438a074ca8301d20bcc06c829f0fbd03a654180e1850a091406e40d780120384142893b157229340c280d723f50386a4480dd809e002406e82851276466c54840dd967e007406e806101c2121c24c80951522302450b8af909d603a4682866081d313ac38c872f1a723ed411994350a75038603089d101b21f543e987df0e321c8c3a48d3901c22ae40a68a4c81c30d4c10c8bee81bb018418c89d101ba03643ea87df0e321cbc3a48d3906a60774149825f0446456c526829f1639037600e86c5012903668fd8ac881af124c54e408f89464c8a041c26f01e5013e1ef814f0012020c02780fd03ba023c24d80c7a9462aba047c0fd03ba01640a7808f114e2ae2047c0fd03ba053c8fd87d50e3234e2027c14f011e0024041808b0362025404191fb0fa63eec0a7804f17b1020e00e8e170105023e02c8be48107053c07e81dd29462a0a028d4a31521013e00e831705460d6c968803d807a014459d403d807a) (ReplayFast.packedGroup 6 0x1714005814902461b2ca3c80c50106030c0678dad04ce49e409cc5a1073a0024182858e8247002c0a485a1007202f440484ee824318d401c40ef9b2e01fa06ace8d0c923a8a041c6350d96041404140c5854a18d43658ba7018a1d4a01cc0ef01aa00e431680bd027103be01c8085094a00e42cf839d00120524316808501aa02f4324819f05b903a607483a0814b02940e340d5807218b436585c51a7e35548ed851101aa4d7c2d581bf051212ec72e887301de048206ac0390c5a355428891db1a7e1b2c30480d5037e048c43982a5010a192486140d5807218b46aa851123b602f492d814d1b26057406a80ef10e505360a6925c82bb00e42cf81f90c5a496c8ed8163017a364c06a887302ba222a09cd2812166355201cc149030a03840b180390612005406f93730e3a1ea46a18139035d058e0a492ba80db079401c806c8293172c319872b11ee51ac2a98e5d1fb2052208dc009073a046c761821d1d65043662a8ae8817b009403981af017a00543448f31030a15140ac80bf007a193c06c80d7019a0384218807f055a4ebc0a0831f0e620c3a05ec0bf007a009403981af01b2063406f843101c207bc0bf80bf007a193c01286331202061201ac1ef01bd005686f82a3002a178c01a8692802b00540ac83151cda0a8c21290f7051241c418a801502b2059c05d810d017a04d4a358cf9061500560c081630f564e641518221002a00d40d685a1116a0d320b1c2a3006a02ec1ce8162830302ec01a82a3073a06040b1c4a902c506063d5939901760c5401a80dd09de0a8c2d0818128d62e2c861830106f9058e2f18163038d02ee19a83150dfe0a8c01a80bb0d26178a05dd0df0176421c832842681770b8c01a87b9017506de07f80cc82db06cc0b64005800a26b20d7c00517c506b600281d4834300140db405b800a016a0cec005127d066600283b8830f00142e84185800a2f9a0c1c005131505ee00289dc82cb00149644125800a2eba08dc00516a104660028e28822f001472040fd800a368207cc0051b2103d6002935281e300149a040eb800a2c1a071c005177d03860028a8681bf001450640d9800a2f2a06bc0051685034e0028bdc819b00144c440c9800a24a2063c005143502e60028a32816b00144f640a9800a28fa051c00517d5027e0028b22813300146144095800a311a045c005181901fe0028aee80ef00144f14075800a2bf2036c00513990166002896680af00144aa4051800a26e201dc005144900be002899e801f00144ca400d886e00f2002c00d005e0012006c0050076003415181830232022c1db8077009206f2006c051007a003402c8057001e2cfc0078fe506422baa02cc03b02b2001202bc03b0462003c5748b6722de4f940e180d2801b003c0068be480a3003c0068be5001e2bac0078b3f000a139c0f6800500760c6438c872f013100ee0068005015a003400783df17ca2bac5048fa9167d0036006809e800b00ec02b819d0fbe1d243ee879f0faa1c64028800500b2003c07e81dd052a426c5658b05035a254202bc00500a20164142800d001e298454e893b156e2abc97787dd0fbe1e7c3a481ac800b003c06b80050d120146007806d00a20a1454e4051801e01b4006925500ae03f40ee8075091a014203ac0fd03ba003c45381472531015e0368057000a003c1d680fd03ba01d424880c680eb003c03680d90faa1c6407e81dd023501b602b8005001e06743ea87dd0e321e343cf806d075a01d407e81dd21360b1c14a82e3160a1244137803c80eb003c078406d833a1f5438c800f00ae18ec036895103a2426a036c19d0faa1dd438c800f00da033457c406d801e1ad46178b0480af015c036819d0faa1dd4007807500fe254435a8b0480ff067403a87d50e32003c84e8c2f0bae02544b1406d80ae06743ea8719001e01b403f80cd159501fe0ce87d50e32001403f8095030a2ba427480fd03ba0d8c16380f701ba094408b8b890c120e7a04ac19d0faa1c640028231001e254484d81df01a501fe3e98fbb001e06bc3ee879f001e061426f81b3241e2c12036c00f019a2c7202bc00f050a298449d8ab900ae06145264057801a003c9778ab68077002c002c005045500c64ce80ff17e1001601881e51b46003407e80eb00764cf4004800521a206749be87d50b6e1c6484d82c10bea080461f8ae4807701cc01881e5000a06743ea871921362bdc05c403181fa077402b80730062001402c854d033a1f5438c909b058e0a5403f803b13ad00c6039803101f9015e03980fd03ba003409c93450faa1c64163803101ee03f482a800d0c760024002917323d2285425489e7038e1eac98591b9175a1f041a8921280630774006905523d2015c004813920aa15341cf806d0a2643441cd80e10d6d003600685990061003631b8313001a166469e85c328d6056404a80df01f901d60078c09166e028c4c8406191ae03fc375400d80c20aec2a9800d1a7a08bc3d589d8801b16640308d3d015251ac2e1863700ea037405a85930012032406f80fd001a347c2f088ec81bf0d8c125830b0bc5032631d84e728f2078c25482ec80eb51ac2e180610c6e154c16c8596801b34f4054946b109e018415e82bb01fa099c03a8077001a22fc1bf83e3084e021a05ad46b0b86356a030c8cd00c2154c31b8089016a12e4054815928d6)))) (q (q (ReplayFast.packedGroup 6 0x3d4008809307860614020830100a7061444980d901c2045c1bd4051822e0362027c3010083036408b8f608023001400785710022415479681951ff6357c8e1402f801a058a007c185000a02ec0c181af0a8a001405d80fd1b1201f401c81191fbe06ba002c039005e04640028109001e0054040830101be014c070400f809e010400781dd0149013e0078005002a02b40fc4041801e001400a83650211003e0178109000a005401c8081008207940c080a901721934007818727120312007c005002a003a020c04f193e00bc084808100823732027c02f0212001401c8081062e352c04f8ae90b9203aa020c1090102352c0ce402f81c601cc0ae808100e606bc002808f018602342e9400581ae01040178051000a020408486510fca42249438743055e00e46a580570116013c0634057821202046a586510fd61dec3f29089250e1d0c157803900ae3fd42448a15009e025202bc099009e00ea017c0d70082042401c8081023200bc03a405181ae0104084808101c6014401c8119005f1edc3fb809f005e2ba2028c0810082042401c8119055e2074005815c8083038c06b80050102010438e87170e421ea47dd908900fe01cc0d786510cb201f40ac808301be07bc0bc8568808301cc0d7885b01ae01cc0d780050072020404f8041033606a403b81ef00a20b043d6922680a31c443a4807302b619340d7851f03de4c3414b81010532063a020c0050102019c02b400581ae038c00280ad011a06ba017c04101d5003e0568182800b00e4040807d001e038c07c800500f600bc02881e51b99014632685f1016e014424482c4805f01f401c8081024a19343db87f7005d01ee01c80a9030e01ec962803a805f01f40b6802f00a201069ab804081f3003c039818300fa02960d68081014a373205bc64d0131001601c80950c9a01f40408005170e0732007c07d0072020408c80f9011601d405b800e81f300e408c807d010206343e6877701f206746db80ea81f3020403e91970072046403e808101f1063601c811900fa02040df818d01f3049407f832101f208da0dfc039023201f4040819d15d21f340399007035e07ac16340c5807202a4020803a817f08243344081810203f4056808101fa01cc06980e3035a06fc03f408180fe031401c8653017e002c0d780e3014607ac19082af05821d3c9f587170fee088c69e85bf01020612062c0cd018a04140d440c5802a01fc01c80a301c6031406b80d3064205640e080cc818b13dc32b82af001606bc06b80c501b107060a081c882db03fc0b6403d877600f20dfd27701b1059e0b38139037b3d8472b84ad1eb506de5e484ff207506d609081391e9d05fe0bf8dc0835b06dc0714125824a022a0d1c039294a07ac49d89a90756258a0d0d4a90dee06844978fab12c90686a548743125a0d4a031c8e1145e01c4a3380630f8905866cd815702c1067e7a980091eb9067602b80ff00e9066e00984eb020a06bc01c80d300fe035c051815d10b64fac190871704463eec69e8d53030901a6034803c806b00d41604195881a3fea009c0390025059e0b38f64822700640148112831b01f48cb417f8012370a092c0ff00a1023e047817f01ca01cc00a81af0306061c0fc85b5073a04942b58ecd0f5a0c043909311033906060f280c682ff13ac0e7408f81ee00e419393b91712023c1ba41679ed212b472d4165933a25444d489b30ede258a0b1c10303f505760f581ae82a70034081846681eb03d404a84f3013104de06f80a30c9a04da0a6c80302463ae20a4c4f9020e29c2004c3cd001104e61e8800882470f4c004412187aa002208dc3d70011045e1d88008820f123c004403d89a200f2082c4e70079040e272803c81e3138c01e40ef8b3e450a047c4e9011d033e314901a80b31de402c40c38886030a064c59f036902b601c80ac818b12240ca404189ba0102061c07d0212136418b8167007902fe00a80d6817b1e8c3a490ba814b1934041c039014501f60b28117086e03c45c4807d010618dc08b81652566041a041c08301b2188c08b8165086e03c426a80e100fe0cac0d1886480fb01f40c2408381e2059405f80a280fb03c432b807301de06ba03dc0c9036602d201cc07b007201f42cf800902921f9c04180a510120e72041c07b0b8a00e408281db00fa05243f3862d1aaa167c0fc8009010602f42f0834302fe048c1f384c7033605f44459349020501ee03e80090b3e020c0a48319291249fc1ce807b235a029203ec0c300fa0b4a061c08302b606840058fcc8103020406c408981ae167c59f40838072020c08286350b8a0e146aa81db0636037425d817e8107052401c808301ba030c6d685c50242355401c808301ba030c09180bd23b61ee406280cf1a6e046c2d482e90111048e30482f4823700e40908d55019e020c06e80c504a2030c05e91db0f72178469b85a901120b5c44540cf8242476c01c8d550b8a033c2d58e5d0112054c16b8132819f020c06e80c504a200e406180bd024235543dc81050016052430485a91912005c0e0819b25ea178405e81d9170e0494254811b04363c2a062c039010603740618d3f017a04846aa91db0f7204144dd80cf0bc21714005814926be09842d9860924f21c5436b846b0271030e0908d551a7e17146c980c3049a102c8c640838072048432f81051a7e) (ReplayFast.packedGroup 6 0x30e00b81e6817b005c17c40bb94da001205cc1ab000902de00b923a816b005c75340af9b56001202cc01700b102b600b89d08157005c4de40a9802e2382052c0171489028e00b93f2813f0c1400240998c8e001204ac6450009024e3188004811f005c4b2408b802e295a042c017166d020e00b8b408103005c1a4407f802e0d1203ec017069501ee00b8a6080ef192400240758c960012039c01713d501c6250800480db005c5654049800a072c0248cb1015618c40734069809a0e72033c01b1321019600d893280c7005c59c4023804601947ae4023802e3f64033800100c601a40508411043a3c9401185ae80cb001403181dd00ca12941d48009033e05c49114069800a167c002806300ca129491183631fce021a033c00500c616742a34063800a167c00280171da6019c03284a7145e4bb413c821f00023c9414082a90072344c031807080cf3b4c033821f1e49019e002859d053a001403284a525da0004108802d223a012a032c0050b3a3d9c0328f6702463d72032c11b20ae3d4a031c4f91ed101864cd801080bf04e47714037800a121c32480d500123a2a008c0050b3e0042017d161005d004601b804d0206003423292f50022054a026c4a5000900de002800d1e310096253800480234d2c008401b976a006c0128037002e2ee43318b37036604240838a45247900de01c8005002e2cdc0128bb90366006c54b82ad0b3e2eec0f58a450ccd009600280170036009401b8a45000a009454b804d019e1674605404d800a1c9438c91770b3e2eea01bcbb5006e005c0028b37057e13fc07884f1038900de53d801b800a006c7788bb88037005c0028bb5020e2cdc2cf859d003629c43cd879d0e321e0c0838bbb03d6216c1608afb022e49ca00dc03909f22f0200bc005060e00142cf8005002e00f401b8085090e0134031805f00c201941c59057074a3b3c1278daf0036045c4d883a318090196031803d00ad018600280e5009a09e4030837080af015c7664061809a0182031d2e303f1005e01e804d03d6005c03181f924460c54151905f02ea3c82031c1eb002e01341ce8ecc802f00f41c5801700af0e2c02b81211b5a3b4a02fc03d02dd005e01e81f906c6047c00b808680b7023411d403380662ee200dc04d0061005e0028039006e167c2ce92e303f217841b3888b159e36f402d81328007005c00d8151225e000c0048d2c80b7013408940579d9e00247664055811a4ad2028c3c7010d00de01b8005062e0da497180e50b3e00e40ff85e103f201341ce899b00ae09e40dd8ed717724ecc7424037a5c6001418b83690bc20e34072859f03f20214322804d073a167401c805103fe0154043817705d600da02bc1f91d9a3a2c7a984471ead01561748177010d00de4cd8133006e014e27984ff17bd0146002831706d217841c6859f009a0e742ce8039210e0f14043404f8272370a026c14b0009004e009805480970f0c0434029842a084c05780290251011e10481b680830104004811b1ef101067ba81231ee100760688004802700240de400b800a0104005864b0c0a03b4009400b800a20242cf80410c8e002c003801d0025002e002859d101213a4306845902ee002c7b18134808301040028047020613a401c899b09da0214404859d0b3e07dc0fc804b00c63b940918ee8809713dc9d84047800a040c2748039133620242ce859f1126017c0fc8a2f1d0a3aea020c039000a202408184ed09d2021402085b5246a2994915932f1406248c27b81070fc50106002855b09da021440481030c9e13a426a80630ac900f62ce80048027119423492b1000e004c00782cf0cbe17841944013800a004c31786310c8e071c8d483c48027071c009816b02ed004e0e3884b1fb2182c2d54007800a2e5c00d800708d2004c2ce83c2800f2e5c023804d10ba1784002859d000a01345cb804710ba13a427681030736118c149803d0c96197c132827f071602144048041000d010e7d081231f4d010600280391336021408a86c1249a05840d181a11366258c82d893a807b0014323813c8027012c0248043038e178442e400f8b3e0012005c4572732071a002c00f00160012007c00f01ae001403980390146037c009800f01b2034c0cc80cd017a052201ac06500d1004e0098004805f3f640174005807a00d4a448004806b01fc0418035001e3ea406b403b8c46408c27884ff03e900d6007803d007206bc00280b500ee00ec0548035048a02e201ac2af0ac61fdc38c8034807b003c06b80cd00fe00e4051800512b60c843fe80d90c46158c81180d309e20c9a007c039001d00567aa80091ebd003e0028d8900fa001405d800f026e06ba007c599001d0046081803c801f00540c280050022010482a90950786003c23081310002021c2f085db003f007c10e8168801f003c02090550786013c2b881c6809f00e40078073000a010400880c920aa0f0c0c293991f3a48bc0fa80f5009e0142020c00f000a024c1e181850082036408b817b06023b3a020c005001e01cc449809307860614020806d00b6045c7674041800a003c03988930072004404983c3025604c402881030081014607a899b00a5010607987db01b10046002800f00e60614008809307860104081805701e60c0444980511005015e0c280d9022e05ec7674041800a00e400780731336)) (q (ReplayFast.packedGroup 6 0xe40048a89000218840f580090116042c5214009811a15140f5802c800b00e400a804d0016001428f807f00120034008899b1d26006409a93990ea1006601380088023002c002851f00fe054c01780c3298603740fa93991a4900360088005016e13cc28f899b00120034011800b00fe04d43a8809d0162109c00c400d800a02dc0838023004a116c0528f171dd204440af821f0b260072004c0230016001428f807f08ca1834006899b003602dc08384f31f2e04840048fa7034e3e8a00dc0211d25001605a800f007a007c002807f179236b400d80710052009c020402980e213a4015853a80372ba454d8c1f0036306200fc00527722ba454d8c1f001e00f460c8bc90037151401482ee800b006c03f801f0046002c00284650c1a00860d38040800b00841df801f0016008c03f812f0062003401a8153000a2e32018c99b00a63e040918f7a804313a4038853b0042009c015c8d9288e04d2013c023001e032a010c07109d201fc29d804100e20efc8af84392461006e9dc8ae900fe110c9f48061009a009c00d80210282050c0a28bdf09fe00ec7c08e971efe1fdc38c829505ca00fc1928e9480433984731913709fe11cc23a8731201a2ad200dc00b277204fc926801b0fb203dc5c98467004202c47f34027a77207d40a9813f01ee006e749810c802707ac0099020800700f4001800117c1000e00080830006004e00081eb057e017499c83ff032209c40354007807a2ada001c001007a2a12000c00f0aea00a400a80130046007c2db80270002002c06e800303f203a412881e08007007c00580dd029a1784001802b25ea519c12685ad1d9218240034001802a004c2ba801f0cc6006c9118031000608742f08000803716dc2ba80150026009c00f814d0bc2006a018ccb100fe01040448f0702463c2a015c0c702ae017a009c575002500a601480970052047400f8029055a10a401580850016119c23280f70716238c752402d83124c42015c42b00c500a633180290056003c11882ad059202a416087170e4602b4067402b864600a41568c4e80530ab42dc85bb0b6e00a419193e10e4a1c9c38c87450dfa4c42014c00f0592082415686210aea198c32680731bb2084c03680ad0fc20a1c39287190e5e4c4482e80291c4e44dc0ef8223044a064c2d687010a86062c3e3402985920ab4331931103be01fc0368e27015a4a840148691018239ea014c1970f9201b2000c0bb00010096095800080470264000401f80ee000200ec9190fe61fb4703401b873a000a00cc1a50085005604f80008007000403b81c6800300e400a8025007a0054026801d0002000c2f08057003236b4004821f1e45006610f8f208007000c009c3c5014e007a001c015010e013400e4001801e0064000801506c6013491183c3010e06d4009812d02fe00dc0118045024e0424243801b0006175c019803100b203141a883ae80470004049802903ad006600a804d0002156c91183630786021c01180190053446c0148acc8033008c30480150ab600041b1804d24460f0c009812700322b3473580808033006404d8086804700042ad8363002a024c02692230786021c2f081d7008a004c09681270036000c02c80230053028c05e842680470e54068808d1319006e02281f9063237f2009c363254e346409980010372024c0a7804911dd000601e801b002a00a40968025009a00ac00780010026008c0478105035207e402a888a80470054243804f02fe008c10d821d13de17840574013807a006c00a8029000249340968025009a00ac00780391336004c0be808f1b8e011c0324013802600b4043401386860074009402d922e059a015c3c3078a00ac0588128803f0f1405080b101f5006e01e806f0036003c016805103f20d8c0d487150096007c043929f0bc5007e01c806f0f564e6489785db00fa007a025c105001e1c54152804b225e0ccc5ad801302e604ca028c00f002a01a4037800f005a222c2f08015012a021c0d883c2805b085410980b30f5600b48a1805080ab00e42ee805480370054026801a80ab01fc03c401b801e01bc084803d25ce019401c8055010a006c0338993012e265a02ac015090e0ab402d931b00aa02aa02dc07500b6308a03ac06301222f22032c109002a121c032805b00ea00e455c407580b601d40558a9d00f606cc0aa408f800200542438039011e01940a380b9011a03fc0878939126a25043c081170c46440a05cc0ff1279023e1048bc901b609cc27c82bf011d02ae5579319183101d64ce893b263626a2037c025002b01bc00a807480df17840554015817202ac01e8dad001e108c212801500de14ea05cc0ab0a6602e2055c03d01a901e6000871b00f202aa00fc0011e3e007c05540158192005200fc01f000101d6069800f007a01d406686050126008c6d680c9112600748a1800b172e07f444540d3807a034c2f080d5819a008a069c07501264e2c65893d481a33d0479083511d150336066813920ae055c7af40cd82ae04847aa40c98246046c7a740438186010c02980b6818703240ab80c281933ddc0918f7c818704e47bc408f810a03fc04740bb8192046c00480ba816b030c05a8a8881933cbc0918f328087010c0ab81391f45031e77381231dc102962b8813a8113029404680ac802f005c044400581de0012062c01702c9) (q (ReplayFast.packedGroup 2 0xf401c800117d2005400280030012001c15692d9204208648154009802a001400980011509001e0008006800b000401e80828003000400280168003003c00a8005001600040048a828017001401c8be480130ab419180be800b001400480850016000431081eb02162b8a005c009000a00e45e04009802a) (ReplayFast.packedGroup 0 0x1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34147 : (runProg 6 (evenMask 217) (s34147,get4 s34147 0) p34147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h38 h64 h68 h76 h80 h84 h90 h93 h100 h102 h107 h116 h117 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34147 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3927 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5258 u38 38) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),Z5772,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2953 121),Z7235,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4380 u38 38) u93 93) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1161 71),(R (R Z5457 u38 38) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2210,Z6214,Z2210,Z2210⟩,⟨Z3318,(R Z7418 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u26 Z460 26),Z4624,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u76 Z1426 76),(R (R Z5551 u93 93) u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2418,Z6888,Z2418,Z2418⟩,⟨Z3521,(R Z7594 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5004 u38 38) u102 102),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1700 65),(R (R (R Z5658 u38 38) u100 100) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2638 u52 52),Z7012,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3718,Z7791,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4087 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5279 u107 107),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z2055 u56 56),(R Z5802 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3029 57),(R Z7293 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4447,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,(R Z5479 u107 107),Z1222,Z1222⟩,⟨Z2280,Z6370,Z2280,Z2280⟩,⟨Z3355,(R Z7469 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R Z519 u3 3),(R Z4923 u93 93),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1557,(R Z5580 u93 93),Z1557,Z1557⟩,⟨Z2459,Z6919,Z2459,Z2459⟩,⟨Z3570,(R Z7689 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z745 71),Z5029,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5685 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z7070 u80 80),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3763,Z7824,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4212 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R (R Z5419 u93 93) u100 100),Z1095,Z1095⟩,⟨(R Z2131 u107 107),Z5842,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7332,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R (R Z4519 u38 38) u102 102) u107 107),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5509 u93 93) u100 100),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2330,(R Z6494 u28 28),Z2330,Z2330⟩,⟨Z3415,Z7513,Z3415,Z3415⟩⟩,⟨⟨Z609,Z4965,Z609,Z609⟩,⟨Z1598,(R (R Z5603 u38 38) u102 102),Z1598,Z1598⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6938 u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3614,(R Z7733 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z811,(R (R Z5211 u38 38) u102 102),Z811,Z811⟩,⟨(R Z1814 u100 100),(R (R Z5716 u38 38) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2851 u53 53),(R Z7129 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4332,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1125 u118 118),Z5437,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2177,Z6082,Z2177,Z2177⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7366,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z402 1),Z4560,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1374,(R (R Z5531 u93 93) u100 100),Z1374,Z1374⟩,⟨(R u62 Z2367 62),Z6614,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3469,Z7547,Z3469,Z3469⟩⟩,⟨⟨Z657,Z4984,Z657,Z657⟩,⟨(R Z1654 u128 128),Z5627,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2579,Z6967,Z2579,Z2579⟩,⟨Z3665,(R Z7751 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u26 Z869 26),(R Z5230 u93 93),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1897 u53 53),(R (R Z5738 u38 38) u102 102),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7189 u80 80),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4056,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z926 20),(R (R Z5262 u38 38) u102 102),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2016 71),Z5778,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),Z7245,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4392 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R (R Z5463 u38 38) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2243,Z6262,Z2243,Z2243⟩,⟨Z3322,(R Z7440 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z473,Z4651,Z473,Z473⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5558 u93 93) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2431,Z6892,Z2431,Z2431⟩,⟨Z3528,Z7607,Z3528,Z3528⟩⟩,⟨⟨Z705,(R (R Z5010 u38 38) u102 102),Z705,Z705⟩,⟨Z1706,(R Z5665 u100 100),Z1706,Z1706⟩,⟨(R u116 Z2644 116),Z7031,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3729,Z7800,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4099,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),Z5285,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2083,(R Z5816 u107 107),Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z7298 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4475 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),Z5483,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6406,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3375,(R Z7483 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R Z545 u107 107),Z4935,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1564,(R (R Z5589 u100 100) u107 107),Z1564,Z1564⟩,⟨Z2472,Z6923,Z2472,Z2472⟩,⟨Z3577,(R Z7694 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u71 Z751 71),Z5036,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,(R Z5691 u100 100),Z1765,Z1765⟩,⟨(R u117 Z2764 117),(R Z7075 u80 80),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4224,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1102 u30 30),(R Z5423 u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2151,Z5856,Z2151,Z2151⟩,⟨(R u116 Z3117 116),Z7337,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4527 u38 38) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,(R Z5514 u93 93),Z1341,Z1341⟩,⟨Z2339,Z6522,Z2339,Z2339⟩,⟨Z3427,Z7518,Z3427,Z3427⟩⟩,⟨⟨Z621,(R Z4969 u93 93),Z621,Z621⟩,⟨(R Z1603 u93 93),Z5609,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u57 Z2522 57),Z6946,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3619,(R Z7737 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z827 1),Z5216,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1819,(R (R (R Z5720 u38 38) u102 102) u107 107),Z1819,Z1819⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7145,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4340,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R (R (R Z5443 u38 38) u100 100) u102 102),Z1129,Z1129⟩,⟨Z2186,(R Z6110 u80 80),Z2186,Z2186⟩,⟨(R Z3233 u64 64),Z7379,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4583,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,(R (R (R Z5535 u38 38) u93 93) u102 102),Z1378,Z1378⟩,⟨(R u126 Z2386 126),Z6638,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3473,Z7561,Z3473,Z3473⟩⟩,⟨⟨(R Z676 u30 30),Z4990,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5633,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2585 u58 58),Z6976,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3690,(R Z7760 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u26 (R u20 Z878 20) 26),Z5240,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R Z1919 u102 102),(R (R Z5746 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2940 57),(R Z7199 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4071,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z966 u84 84),(R Z5268 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2022 71),(R Z5790 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7261,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4419 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),Z5467,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2248,(R Z6306 u80 80),Z2248,Z2248⟩,⟨Z3328,(R (R Z7450 u28 28) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z484,Z4666,Z484,Z484⟩,⟨(R Z1471 u30 30),(R Z5564 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2443,Z6896,Z2443,Z2443⟩,⟨Z3534,Z7614,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z714 7),Z5015,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,(R Z5671 u100 100),Z1726,Z1726⟩,⟨(R u116 Z2648 116),(R Z7058 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3739,Z7808,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,Z4119,Z35,Z35⟩,⟨Z1076,Z5293,Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z5823,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),(R Z7303 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4490 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5489,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2318,Z6422,Z2318,Z2318⟩,⟨Z3382,Z7492,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4955 u38 38) u102 102),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1574,(R Z5593 u100 100),Z1574,Z1574⟩,⟨Z2481,Z6927,Z2481,Z2481⟩,⟨Z3593,Z7707,Z3593,Z3593⟩⟩,⟨⟨Z773,Z5042,Z773,Z773⟩,⟨Z1773,(R Z5701 u100 100),Z1773,Z1773⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7088,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4231,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1107,(R Z5429 u93 93),Z1107,Z1107⟩,⟨(R Z2161 u58 58),Z6038,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7352,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4546 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5521 u38 38) u93 93) u100 100) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2346 u125 125),(R Z6550 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3443,(R Z7525 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z646 u93 93),(R Z4973 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1614,Z5616,Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z6950,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,(R Z7742 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z847 65),(R Z5222 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u4 Z1825 4),(R (R Z5726 u38 38) u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2862 117),Z7153,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3854⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4347,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1139 7),(R Z5447 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,Z6142,Z2194,Z2194⟩,⟨Z3255,(R (R Z7401 u28 28) u80 80),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z430 65),(R Z4594 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,(R (R (R Z5541 u38 38) u93 93) u102 102),Z1385,Z1385⟩,⟨Z2401,Z6670,Z2401,Z2401⟩,⟨Z3501,Z7583,Z3501,Z3501⟩⟩,⟨⟨Z684,(R Z4994 u100 100),Z684,Z684⟩,⟨(R u1 Z1672 1),Z5645,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2602 116),Z6988,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3696,Z7769,Z3696,Z3696⟩⟩,⟨⟨(R u26 Z884 26),(R (R (R Z5247 u38 38) u100 100) u102 102),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u7 Z1986 7),(R Z5755 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2944 57),Z7208,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4082,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z971 20),Z5272,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2048,(R Z5796 u107 107),Z2048,Z2048⟩,⟨(R u57 Z3019 57),Z7271,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4431,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1193 20),(R Z5473 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2256,(R Z6330 u80 80),Z2256,Z2256⟩,⟨Z3341,(R Z7461 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z509,Z4674,Z509,Z509⟩,⟨(R u126 Z1546 126),(R Z5570 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2451,Z6909,Z2451,Z2451⟩,⟨Z3564,(R Z7648 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z722 7),(R Z5021 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R (R Z5678 u100 100) u107 107),Z1746,Z1746⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7063,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3758,Z7814,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4203,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1083,Z5301,Z1083,Z1083⟩,⟨(R u121 Z2117 121),Z5831,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3069 u107 107),Z7320,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4511 u100 100),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u57 Z1254 57),Z5498,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2322,Z6438,Z2322,Z2322⟩,⟨Z3388,Z7497,Z3388,Z3388⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4959,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1586,(R (R (R Z5599 u38 38) u102 102) u107 107),Z1586,Z1586⟩,⟨(R Z2501 u128 128),(R Z6933 u80 80),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3606,Z7714,Z3606,Z3606⟩⟩,⟨⟨(R Z780 u12 12),Z5056,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1788 u3 3),(R (R Z5710 u38 38) u102 102),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2842,Z7100,Z2842,Z2842⟩,Z3821⟩⟩,⟨⟨⟨Z194,Z4319,Z194,Z194⟩,⟨Z1114,Z5433,Z1114,Z1114⟩,⟨Z2169,(R Z6062 u28 28),Z2169,Z2169⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7356 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4554 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,(R (R Z5525 u93 93) u100 100),Z1369,Z1369⟩,⟨(R u62 Z2354 62),Z6586,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3451,(R Z7530 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z651 u93 93),(R Z4979 u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1633,(R Z5623 u107 107),Z1633,Z1633⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6961 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3654,(R Z7747 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5226 u93 93) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1836 4),(R (R Z5732 u38 38) u102 102),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2869,(R Z7173 u80 80),Z2869,Z2869⟩,Z3861⟩⟩,⟨⟨⟨Z294,(R (R Z4374 u93 93) u100 100),Z294,Z294⟩,⟨(R u7 Z1146 7),(R Z5453 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2200,Z6190,Z2200,Z2200⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7413 u28 28) u80 80),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4602 u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1390,(R Z5545 u93 93),Z1390,Z1390⟩,⟨Z2407,Z6884,Z2407,Z2407⟩,⟨Z3512,(R Z7590 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z695,(R Z5000 u100 100),Z695,Z695⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5654 u38 38) u100 100) u102 102) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,(R Z6998 u28 28),Z2632,Z2632⟩,⟨Z3712,Z7778,Z3712,Z3712⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5252 u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z5763,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7220,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3931 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R (R (R Z5259 u38 38) u102 102) u107 107),Z917,Z917⟩,⟨(R u71 Z2010 71),Z5773,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2955 121),Z7240,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4383 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),(R (R Z5458 u38 38) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2212,Z6218,Z2212,Z2212⟩,⟨Z3319,(R (R Z7434 u28 28) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z462 u12 12),Z4644,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1427,(R (R Z5552 u93 93) u107 107),Z1427,Z1427⟩,⟨Z2425,Z6889,Z2425,Z2425⟩,⟨Z3522,(R Z7596 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z5005 u38 38) u102 102),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1701 65),(R (R (R Z5661 u38 38) u100 100) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2640 116),Z7017,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3719,Z7797,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4091,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5280 u107 107),Z1023,Z1023⟩,⟨(R u120 Z2064 120),(R Z5806 u107 107),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3030 57),(R Z7294 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4467,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1223 120),(R Z5480 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u76 Z2281 76),Z6374,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3359,(R Z7470 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4926 u38 38) u102 102),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1560,(R Z5586 u93 93),Z1560,Z1560⟩,⟨Z2461,Z6920,Z2461,Z2461⟩,⟨Z3572,(R Z7690 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z746 71),Z5030,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1762 u100 100),(R Z5686 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u117 Z2757 117),(R (R Z7072 u28 28) u80 80),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3764,Z7827,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4215,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1097 u30 30),(R (R (R Z5420 u38 38) u93 93) u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2136,Z5845,Z2136,Z2136⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7333 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R (R Z4520 u38 38) u102 102) u107 107),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R Z5510 u38 38) u93 93) u102 102),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2332,Z6502,Z2332,Z2332⟩,⟨Z3422,Z7514,Z3422,Z3422⟩⟩,⟨⟨Z615,(R Z4966 u93 93),Z615,Z615⟩,⟨(R Z1600 u93 93),(R (R Z5606 u38 38) u102 102),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2507,(R Z6939 u80 80),Z2507,Z2507⟩,⟨Z3615,(R Z7734 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z817 1),Z5212,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5717 u38 38) u102 102) u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7130 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4334 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u118 118),Z5438,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2180,Z6086,Z2180,Z2180⟩,⟨Z3211,Z7367,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z415 65),Z4564,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R (R (R Z5532 u38 38) u93 93) u102 102),Z1375,Z1375⟩,⟨(R u126 Z2377 126),Z6618,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3470,Z7548,Z3470,Z3470⟩⟩,⟨⟨Z659,Z4985,Z659,Z659⟩,⟨(R (R Z1655 u80 80) u128 128),Z5630,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6972 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3668,(R Z7753 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u26 Z873 26),(R Z5233 u93 93),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u117 Z1909 117),(R (R Z5741 u38 38) u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7191 u80 80),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4063,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z943 u3 3),(R (R Z5263 u38 38) u102 102),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u71 Z2018 71),Z5782,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),(R Z7250 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4395 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),(R Z5464 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2244,Z6278,Z2244,Z2244⟩,⟨Z3323,(R (R Z7445 u28 28) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z477 76),Z4652,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1461,(R Z5559 u93 93),Z1461,Z1461⟩,⟨Z2435,Z6893,Z2435,Z2435⟩,⟨Z3530,Z7608,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5011 u38 38) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z5666 u100 100),Z1712,Z1712⟩,⟨(R u116 Z2645 116),Z7054,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3733,Z7802,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),Z5286,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2086 57),Z5817,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),(R Z7299 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4478 u100 100) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,Z5486,Z1235,Z1235⟩,⟨Z2295,(R Z6410 u28 28),Z2295,Z2295⟩,⟨Z3376,Z7489,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z575 76),Z4936,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1566,(R Z5590 u100 100),Z1566,Z1566⟩,⟨(R Z2475 u64 64),Z6924,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3579,(R Z7696 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R Z754 u80 80),Z5037,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1767,(R Z5692 u100 100),Z1767,Z1767⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7077 u80 80),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4226,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,(R Z5424 u93 93),Z1103,Z1103⟩,⟨Z2154,Z5868,Z2154,Z2154⟩,⟨(R Z3120 u128 128),Z7338,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4528 u38 38) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1355,(R Z5515 u93 93),Z1355,Z1355⟩,⟨(R Z2342 u125 125),Z6530,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3428,(R Z7522 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z625,(R (R Z4970 u93 93) u107 107),Z625,Z625⟩,⟨Z1604,Z5610,Z1604,Z1604⟩,⟨(R u121 Z2535 121),Z6947,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,(R Z7738 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z840 65),Z5217,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R (R (R Z5723 u38 38) u102 102) u107 107),Z1820,Z1820⟩,⟨(R u120 Z2856 120),Z7147,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3839⟩⟩,⟨⟨⟨Z247,Z4342,Z247,Z247⟩,⟨(R u7 Z1132 7),(R Z5444 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,Z6114,Z2187,Z2187⟩,⟨(R Z3234 u64 64),(R Z7398 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4587,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1379,Z1379⟩,⟨(R u126 Z2390 126),Z6642,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3475,(R Z7568 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4991 u38 38) u100 100) u102 102),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1659,Z5636,Z1659,Z1659⟩,⟨(R (R Z2586 u52 52) u58 58),Z6979,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3691,(R Z7763 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5241,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1977,(R (R Z5752 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z7202,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4078 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z5269,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2023 71),(R Z5791 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7262,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4422 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,Z5468,Z1182,Z1182⟩,⟨Z2250,(R (R Z6310 u28 28) u80 80),Z2250,Z2250⟩,⟨Z3333,(R Z7456 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z491 u90 90),Z4667,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1472 u30 30),(R Z5565 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2448 u107 107),Z6897,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3548,Z7615,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z716 7),Z5016,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1732,(R (R Z5672 u100 100) u107 107),Z1732,Z1732⟩,⟨(R u116 Z2649 116),Z7059,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3741,Z7809,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4120,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1077,Z5296,Z1077,Z1077⟩,⟨(R u57 Z2097 57),Z5826,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3055 121),(R Z7304 u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4494 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5492,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2319,Z6426,Z2319,Z2319⟩,⟨Z3384,Z7493,Z3384,Z3384⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),Z4956,(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨Z1579,(R Z5596 u100 100),Z1579,Z1579⟩,⟨Z2482,Z6928,Z2482,Z2482⟩,⟨Z3594,Z7708,Z3594,Z3594⟩⟩,⟨⟨Z774,Z5046,Z774,Z774⟩,⟨Z1776,(R Z5707 u100 100),Z1776,Z1776⟩,⟨(R (R u117 Z2771 117) u125 125),Z7090,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4247,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z5430 u93 93),Z1108,Z1108⟩,⟨(R Z2162 u58 58),(R Z6042 u80 80),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u62 Z3181 62),(R Z7353 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z4547 u38 38) u102 102),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R Z1364 u28 28),(R (R Z5522 u93 93) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2347 u125 125),(R Z6554 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3445,(R Z7526 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z647,(R Z4974 u93 93),Z647,Z647⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5617 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6952,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3645,(R Z7743 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5223 u93 93) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1827 4),(R (R Z5727 u38 38) u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2863 117),Z7154,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3858⟩⟩,⟨⟨⟨(R Z271 u38 38),Z4348,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u7 Z1141 7),(R Z5448 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2195,Z6150,Z2195,Z2195⟩,⟨Z3256,(R Z7404 u80 80),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z431 65),(R Z4595 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,(R (R Z5542 u93 93) u107 107),Z1386,Z1386⟩,⟨Z2402,Z6674,Z2402,Z2402⟩,⟨Z3503,Z7584,Z3503,Z3503⟩⟩,⟨⟨Z685,(R Z4995 u100 100),Z685,Z685⟩,⟨(R u1 Z1674 1),Z5646,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2611 u118 118),(R Z6992 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3707,Z7771,Z3707,Z3707⟩⟩,⟨⟨Z897,(R Z5248 u100 100),Z897,Z897⟩,⟨(R u7 Z1987 7),(R Z5759 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z7210,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4083,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 (R u4 Z973 4) 20),Z5275,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R Z2052 u38 38),(R Z5797 u107 107),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3020 57),Z7273,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4435 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1206 u56 56),(R Z5474 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2259,Z6358,Z2259,Z2259⟩,⟨Z3351,(R Z7463 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z4687,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5571 u93 93),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2452 u107 107),Z6910,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3566,(R Z7649 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z723 7),(R Z5022 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1758,(R (R Z5679 u100 100) u107 107),Z1758,Z1758⟩,⟨(R u116 Z2694 116),Z7064,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3759,Z7818,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4206 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,Z5302,Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z5837,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z7322 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4515 u38 38) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),Z5501,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2323,Z6446,Z2323,Z2323⟩,⟨Z3390,Z7498,Z3390,Z3390⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),Z4960,(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨Z1588,(R (R Z5600 u38 38) u102 102),Z1588,Z1588⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6934 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3610,Z7715,Z3610,Z3610⟩⟩,⟨⟨(R Z781 u12 12),(R Z5208 u93 93),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1790 u3 3),(R (R Z5711 u38 38) u102 102),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2843,Z7102,Z2843,Z2843⟩,Z3822⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1116,(R Z5434 u107 107),Z1116,Z1116⟩,⟨Z2171,Z6074,Z2171,Z2171⟩,⟨(R u126 Z3205 126),(R Z7357 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4555 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1370,(R (R Z5526 u93 93) u100 100),Z1370,Z1370⟩,⟨(R u62 Z2358 62),Z6602,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3454,Z7532,Z3454,Z3454⟩⟩,⟨⟨Z652,(R (R Z4980 u38 38) u102 102),Z652,Z652⟩,⟨Z1634,(R Z5624 u107 107),Z1634,Z1634⟩,⟨Z2560,Z6963,Z2560,Z2560⟩,⟨Z3656,(R Z7748 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z856 65),(R Z5227 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1839 u52 52),(R (R Z5733 u38 38) u102 102),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7176,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z3862⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R Z4375 u93 93) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1148 7),(R (R Z5454 u38 38) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2202,(R Z6194 u28 28),Z2202,Z2202⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7414 u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4614 u107 107),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1391,(R Z5546 u93 93),Z1391,Z1391⟩,⟨Z2408,Z6885,Z2408,Z2408⟩,⟨Z3515,(R Z7591 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z696,(R Z5001 u100 100),Z696,Z696⟩,⟨(R u65 Z1694 65),(R (R (R Z5655 u38 38) u100 100) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u52 52),Z7003,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3713,Z7779,Z3713,Z3713⟩⟩,⟨⟨(R Z913 u84 84),(R Z5253 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1995 7),Z5766,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),Z7222,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3947,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z919 20),(R (R Z5260 u38 38) u102 102),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2012 71),Z5774,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2956 121),Z7241,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4387 u93 93) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R (R Z5459 u38 38) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2213,Z6238,Z2213,Z2213⟩,⟨Z3320,(R Z7436 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z467 76),Z4647,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1430 76),(R (R Z5553 u93 93) u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2429,Z6890,Z2429,Z2429⟩,⟨Z3524,Z7601,Z3524,Z3524⟩⟩,⟨⟨Z703,(R (R Z5006 u38 38) u102 102),Z703,Z703⟩,⟨(R u65 Z1703 65),(R (R (R Z5662 u38 38) u100 100) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2642 116),Z7018,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3722,Z7798,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4094,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1046 u53 53),(R Z5283 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u120 Z2076 120),(R Z5809 u107 107),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3031 57),(R Z7295 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4470 u38 38) u100 100) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),Z5481,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u76 Z2284 76),Z6382,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3372,(R Z7471 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z522 76),Z4930,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1562,(R (R (R Z5587 u38 38) u100 100) u102 102),Z1562,Z1562⟩,⟨Z2463,Z6921,Z2463,Z2463⟩,⟨Z3574,(R Z7692 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z748 71),Z5031,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1763 u102 102),(R Z5687 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u117 Z2758 117),(R Z7073 u80 80),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3776,Z7834,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4219 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1098 u30 30),(R Z5421 u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2143,Z5846,Z2143,Z2143⟩,⟨(R u116 Z3105 116),Z7334,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4523 u38 38) u102 102),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5511 u93 93),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2334,Z6506,Z2334,Z2334⟩,⟨Z3424,Z7515,Z3424,Z3424⟩⟩,⟨⟨Z618,(R (R Z4967 u93 93) u100 100),Z618,Z618⟩,⟨(R Z1601 u93 93),(R (R Z5607 u38 38) u102 102),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u57 Z2509 57),(R Z6941 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,(R Z7735 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z823 1),(R Z5213 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R (R Z5718 u38 38) u102 102) u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7132 u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4336 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u118 118),Z5441,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2183,Z6090,Z2183,Z2183⟩,⟨Z3231,Z7372,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z418 65),Z4567,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),Z1376,Z1376⟩,⟨(R u126 Z2380 126),Z6626,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,Z7549,Z3471,Z3471⟩⟩,⟨⟨Z663,Z4986,Z663,Z663⟩,⟨(R (R Z1656 u80 80) u128 128),Z5631,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6973,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3670,(R Z7754 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z5234 u93 93),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u117 Z1911 117),(R (R Z5742 u38 38) u102 102),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2938 57),(R Z7193 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4064,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,(R (R Z5266 u38 38) u102 102),Z958,Z958⟩,⟨(R u71 Z2019 71),Z5788,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R Z7254 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4399 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),Z5465,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2245,(R Z6294 u80 80),Z2245,Z2245⟩,⟨Z3324,(R (R Z7446 u28 28) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z479 76),Z4654,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1469 u30 30),(R Z5560 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2437,Z6894,Z2437,Z2437⟩,⟨Z3531,Z7609,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z710 7),(R Z5012 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1714,(R Z5667 u100 100),Z1714,Z1714⟩,⟨(R u116 Z2646 116),Z7055,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3735,Z7803,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4114,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),Z5291,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2089 57),Z5818,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3045 121),(R Z7300 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4486 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5487,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2310,(R Z6411 u28 28),Z2310,Z2310⟩,⟨Z3378,Z7490,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z576 76),(R Z4952 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1568,(R Z5591 u100 100),Z1568,Z1568⟩,⟨(R Z2477 u64 64),Z6925,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3589,Z7701,Z3589,Z3589⟩⟩,⟨⟨Z761,Z5040,Z761,Z761⟩,⟨Z1768,(R Z5693 u100 100),Z1768,Z1768⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7078 u80 80),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4227,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1104,(R Z5425 u93 93),Z1104,Z1104⟩,⟨(R Z2157 u58 58),Z6030,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7340,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4532 u38 38) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R Z5516 u93 93),Z1358,Z1358⟩,⟨(R Z2344 u125 125),(R Z6538 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3430,(R Z7523 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z629,(R Z4971 u93 93),Z629,Z629⟩,⟨(R Z1605 u93 93),Z5612,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6948,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3633,(R Z7740 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z843 65),Z5220,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2859 120),Z7148,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3840⟩⟩,⟨⟨⟨Z268,Z4343,Z268,Z268⟩,⟨(R u7 Z1135 7),(R (R Z5445 u100 100) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,Z6118,Z2188,Z2188⟩,⟨(R Z3235 u64 64),(R Z7399 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4590 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1381,Z1381⟩,⟨(R u126 Z2393 126),Z6650,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3498,(R Z7578 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z678 u30 30),(R Z4992 u100 100),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1663 1),Z5637,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2589 116),Z6984,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3692,(R Z7765 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R u26 Z881 26),Z5245,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u7 Z1981 7),(R Z5753 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2942 57),Z7203,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4079 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z968 u84 84),Z5270,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2030,(R Z5794 u107 107),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7265,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4423 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u20 Z1183 20),Z5471,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2253,(R Z6318 u80 80),Z2253,Z2253⟩,⟨Z3337,(R Z7457 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z493,Z4671,Z493,Z493⟩,⟨(R u126 Z1541 126),(R Z5566 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2449 u107 107),Z6898,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3550,Z7623,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z719 7),Z5019,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1734 u38 38),(R (R Z5673 u100 100) u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2658,Z7060,Z2658,Z2658⟩,⟨Z3754,Z7811,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4195,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1079,Z5297,Z1079,Z1079⟩,⟨(R u57 Z2099 57),Z5827,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3057 121),Z7308,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4506 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),Z5493,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2320,Z6430,Z2320,Z2320⟩,⟨Z3385,Z7494,Z3385,Z3385⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R Z4957 u107 107),(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨Z1584,(R Z5597 u100 100),Z1584,Z1584⟩,⟨Z2485,Z6929,Z2485,Z2485⟩,⟨Z3595,Z7709,Z3595,Z3595⟩⟩,⟨⟨Z778,Z5049,Z778,Z778⟩,⟨Z1779,(R (R (R Z5708 u38 38) u102 102) u107 107),Z1779,Z1779⟩,⟨(R u62 Z2790 62),(R Z7097 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3792⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z4251,(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨Z1110,(R Z5431 u100 100),Z1110,Z1110⟩,⟨Z2164,Z6046,Z2164,Z2164⟩,⟨(R u62 Z3182 62),(R Z7354 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z387,(R (R Z4548 u38 38) u102 102),Z387,Z387⟩,⟨(R Z1365 u28 28),(R (R (R Z5523 u93 93) u100 100) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2348,(R Z6555 u28 28),Z2348,Z2348⟩,⟨Z3446,(R Z7527 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z649 u93 93),(R Z4977 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5618 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6954,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,(R Z7744 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1831 4),(R (R Z5730 u38 38) u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2865 117),Z7163,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3859⟩⟩,⟨⟨⟨Z287,Z4367,Z287,Z287⟩,⟨(R u7 Z1143 7),(R Z5449 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2196,Z6178,Z2196,Z2196⟩,⟨Z3257,(R Z7406 u80 80),Z3257,Z3257⟩⟩,⟨⟨Z436,(R Z4599 u107 107),Z436,Z436⟩,⟨Z1388,(R Z5543 u93 93),Z1388,Z1388⟩,⟨Z2403,Z6678,Z2403,Z2403⟩,⟨Z3505,(R Z7588 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z686,(R Z4996 u100 100),Z686,Z686⟩,⟨(R u1 Z1675 1),Z5652,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,(R Z6995 u28 28),Z2613,Z2613⟩,⟨Z3708,Z7772,Z3708,Z3708⟩⟩,⟨⟨Z909,(R (R Z5249 u100 100) u107 107),Z909,Z909⟩,⟨(R u7 Z1990 7),(R Z5760 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z7216,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4084,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 (R u4 Z976 4) 20),(R Z5277 u107 107),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5800 u107 107),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3021 57),Z7275,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4439,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),(R Z5475 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2264 u12 12),(R Z6362 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3352,(R Z7464 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z4692,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1553,(R Z5576 u93 93),Z1553,Z1553⟩,⟨(R Z2453 u107 107),(R Z6917 u80 80),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3568,Z7668,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z725 7),(R Z5023 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5680 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7068 u80 80),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3760,Z7820,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4210 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1089,Z5305,Z1089,Z1089⟩,⟨(R u121 Z2126 121),Z5838,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7325,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4516 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),Z5502,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2325,Z6450,Z2325,Z2325⟩,⟨Z3412,Z7503,Z3412,Z3412⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),Z4961,(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,⟨Z1589,(R (R Z5601 u38 38) u102 102),Z1589,Z1589⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z6936 u28 28) u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3611,Z7723,Z3611,Z3611⟩⟩,⟨⟨(R Z783 u12 12),Z5209,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1791 u3 3),(R (R Z5712 u38 38) u102 102),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7120,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4328 u38 38) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,Z5435,Z1119,Z1119⟩,⟨Z2173,Z6075,Z2173,Z2173⟩,⟨(R u126 Z3206 126),(R Z7359 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4556 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1372,(R (R Z5527 u93 93) u100 100),Z1372,Z1372⟩,⟨(R u62 Z2360 62),Z6610,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3456,Z7539,Z3456,Z3456⟩⟩,⟨⟨Z653,Z4981,Z653,Z653⟩,⟨Z1637,Z5625,Z1637,Z1637⟩,⟨Z2566,Z6964,Z2566,Z2566⟩,⟨Z3661,(R Z7749 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z864,(R Z5228 u93 93),Z864,Z864⟩,⟨Z1871,(R (R Z5736 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7179,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3863⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R (R Z4378 u38 38) u93 93) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1149 7),(R (R (R Z5455 u38 38) u102 102) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2204,Z6202,Z2204,Z2204⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7415 u80 80),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u26 Z457 26),(R Z4619 u107 107),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1392,(R Z5549 u93 93),Z1392,Z1392⟩,⟨Z2412,(R Z6886 u80 80),Z2412,Z2412⟩,⟨Z3517,(R Z7592 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5002 u38 38) u102 102),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1695 65),(R (R (R Z5656 u38 38) u100 100) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2635 u52 52),Z7009,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3715,Z7787,Z3715,Z3715⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5256 u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z5767,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2951 121),Z7224,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4055,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z922 20),(R (R Z5261 u38 38) u102 102),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2013 71),Z5777,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),Z7244,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4391 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R (R Z5462 u38 38) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,(R Z6254 u28 28),Z2242,Z2242⟩,⟨Z3321,(R Z7437 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z470 76),Z4648,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1439 76),(R (R Z5557 u93 93) u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2430,(R Z6891 u28 28),Z2430,Z2430⟩,⟨Z3525,Z7605,Z3525,Z3525⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5007 u38 38) u102 102),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1704 65),(R (R Z5663 u100 100) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2643 116),Z7019,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3725,Z7799,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4095,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1049 u53 53),(R Z5284 u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5810 u107 107),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u57 Z3032 57),(R (R Z7297 u28 28) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4474 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),Z5482,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u76 Z2287 76),Z6386,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3373,(R Z7473 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z525 76),Z4931,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1563,(R Z5588 u100 100),Z1563,Z1563⟩,⟨Z2469,(R Z6922 u28 28),Z2469,Z2469⟩,⟨Z3575,(R Z7693 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z749 71),Z5034,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5688 u100 100),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u117 Z2761 117),(R Z7074 u80 80),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3778,Z7843,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4223,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1101 u30 30),(R (R Z5422 u93 93) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2145,Z5852,Z2145,Z2145⟩,⟨(R u116 Z3106 116),Z7336,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4524 u38 38) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5513 u93 93),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2336,Z6518,Z2336,Z2336⟩,⟨Z3425,Z7517,Z3425,Z3425⟩⟩,⟨⟨Z620,(R (R (R Z4968 u38 38) u93 93) u102 102),Z620,Z620⟩,⟨(R Z1602 u93 93),(R Z5608 u107 107),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u57 Z2521 57),(R Z6942 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3618,(R Z7736 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z825 1),Z5215,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1817 u107 107),(R (R (R Z5719 u38 38) u102 102) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7134 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4339,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u118 118),Z5442,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2185,Z6098,Z2185,Z2185⟩,⟨(R Z3232 u64 64),Z7378,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4570,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,(R (R (R Z5534 u38 38) u93 93) u102 102),Z1377,Z1377⟩,⟨(R u126 Z2384 126),Z6634,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3472,Z7557,Z3472,Z3472⟩⟩,⟨⟨Z665,Z4989,Z665,Z665⟩,⟨(R (R Z1657 u80 80) u128 128),Z5632,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6975,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3689,(R Z7759 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5236 u38 38) u102 102),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u117 Z1914 117),(R (R Z5745 u38 38) u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2939 57),(R Z7195 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4067 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R (R Z5267 u38 38) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5789 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7258,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4415 u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1174 71),Z5466,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2247,(R Z6298 u80 80),Z2247,Z2247⟩,⟨Z3326,(R (R Z7448 u28 28) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z481 76),Z4656,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1470 u30 30),(R Z5561 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2441,Z6895,Z2441,Z2441⟩,⟨Z3533,Z7613,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z713 7),Z5013,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1720,(R Z5670 u100 100),Z1720,Z1720⟩,⟨(R u116 Z2647 116),Z7056,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3737,Z7804,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4115,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1070 u93 93),Z5292,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2091 57),Z5821,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),(R Z7302 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4488 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5488,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2316,Z6418,Z2316,Z2316⟩,⟨Z3380,(R Z7491 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z582 76),Z4953,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1569,(R Z5592 u100 100),Z1569,Z1569⟩,⟨(R Z2480 u64 64),Z6926,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3591,Z7705,Z3591,Z3591⟩⟩,⟨⟨Z772,Z5041,Z772,Z772⟩,⟨Z1770,(R Z5696 u100 100),Z1770,Z1770⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7085 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4228,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R Z5426 u93 93),Z1105,Z1105⟩,⟨(R Z2159 u58 58),Z6034,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7342,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4535 u38 38) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1361,(R Z5519 u93 93),Z1361,Z1361⟩,⟨(R Z2345 u125 125),(R Z6542 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3441,(R Z7524 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z632,(R Z4972 u93 93),Z632,Z632⟩,⟨Z1606,Z5615,Z1606,Z1606⟩,⟨(R u121 Z2541 121),(R Z6949 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,(R Z7741 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z845 65),Z5221,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,(R (R Z5725 u38 38) u102 102),Z1823,Z1823⟩,⟨(R u120 Z2860 120),Z7149,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3841⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4344,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1137 7),(R Z5446 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2191,Z6138,Z2191,Z2191⟩,⟨Z3254,(R Z7400 u80 80),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z428 65),(R Z4592 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1384,Z1384⟩,⟨(R Z2396 u102 102),Z6654,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3500,Z7581,Z3500,Z3500⟩⟩,⟨⟨Z683,(R (R Z4993 u100 100) u107 107),Z683,Z683⟩,⟨(R u1 Z1666 1),Z5642,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2590 116),Z6985,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3694,(R Z7767 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R u26 Z882 26),Z5246,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1984 7),(R Z5754 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2943 57),Z7204,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4080 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z5271,Z969,Z969⟩,⟨Z2035,(R Z5795 u107 107),Z2035,Z2035⟩,⟨Z3018,Z7267,Z3018,Z3018⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4427 u38 38) u102 102),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u20 Z1187 20),Z5472,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2254,(R Z6322 u80 80),Z2254,Z2254⟩,⟨Z3339,(R Z7458 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z506,Z4672,Z506,Z506⟩,⟨(R u126 Z1542 126),(R Z5567 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2450 u107 107),Z6900,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3563,Z7627,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z720 7),Z5020,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1735 u38 38),(R (R Z5674 u100 100) u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2665,Z7061,Z2665,Z2665⟩,⟨Z3756,Z7812,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4199 u93 93),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1082,Z5298,Z1082,Z1082⟩,⟨(R u121 Z2115 121),Z5830,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),Z7309,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z334,(R Z4510 u100 100),Z334,Z334⟩,⟨(R u57 Z1250 57),Z5494,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2321,Z6434,Z2321,Z2321⟩,⟨Z3386,Z7496,Z3386,Z3386⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4958,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1585,(R (R Z5598 u38 38) u102 102),Z1585,Z1585⟩,⟨Z2491,(R Z6932 u80 80),Z2491,Z2491⟩,⟨Z3596,Z7713,Z3596,Z3596⟩⟩,⟨⟨(R Z779 u12 12),Z5050,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1787 u3 3),(R (R Z5709 u38 38) u102 102),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2825,Z7099,Z2825,Z2825⟩,Z3818⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R Z4315 u93 93),(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨Z1113,(R (R Z5432 u38 38) u102 102),Z1113,Z1113⟩,⟨Z2167,Z6050,Z2167,Z2167⟩,⟨(R u62 Z3191 62),(R Z7355 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4552 u38 38) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1368,(R (R Z5524 u93 93) u100 100),Z1368,Z1368⟩,⟨(R u62 Z2351 62),(R Z6558 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3449,(R Z7528 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z650 u93 93),(R Z4978 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5619 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6959,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3651,(R Z7745 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z853 65),(R Z5225 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u4 Z1833 4),(R (R Z5731 u38 38) u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2866 117),Z7167,(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3860⟩⟩,⟨⟨⟨Z290,(R Z4371 u93 93),Z290,Z290⟩,⟨(R u7 Z1145 7),(R Z5452 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,Z6182,Z2198,Z2198⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7412 u80 80),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z440,(R Z4600 u107 107),Z440,Z440⟩,⟨Z1389,(R Z5544 u93 93),Z1389,Z1389⟩,⟨Z2404,Z6686,Z2404,Z2404⟩,⟨Z3509,(R Z7589 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z687,(R Z4997 u100 100),Z687,Z687⟩,⟨(R u65 Z1689 65),(R (R (R Z5653 u38 38) u100 100) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2625,(R Z6997 u28 28),Z2625,Z2625⟩,⟨Z3710,Z7777,Z3710,Z3710⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5251 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z5762,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R Z7217 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4086 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 (R u4 Z982 4) 20),(R Z5278 u107 107),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5801 u107 107),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z3022 57),Z7277,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4443,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1217 120),(R Z5476 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2267 u12 12),(R Z6363 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3353,(R Z7467 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z4702,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1554,(R Z5579 u93 93),Z1554,Z1554⟩,⟨Z2454,Z6918,Z2454,Z2454⟩,⟨Z3569,(R Z7688 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z742 71),(R Z5027 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5681 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7069 u80 80),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3762,Z7823,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4211 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1092,Z5312,Z1092,Z1092⟩,⟨(R u121 Z2128 121),Z5841,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7331,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4518 u38 38) u102 102) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5508,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2326,Z6490,Z2326,Z2326⟩,⟨Z3413,(R Z7512 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z599,Z4964,Z599,Z599⟩,⟨Z1597,(R (R Z5602 u38 38) u102 102),Z1597,Z1597⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6937 u80 80),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3613,Z7727,Z3613,Z3613⟩⟩,⟨⟨(R Z784 u12 12),(R Z5210 u100 100),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5715 u38 38) u102 102),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2850 u56 56),Z7121,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4331,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u118 118),Z5436,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2175,Z6078,Z2175,Z2175⟩,⟨(R u126 Z3209 126),Z7364,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4559,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,(R (R Z5530 u93 93) u100 100),Z1373,Z1373⟩,⟨(R u62 Z2364 62),Z6611,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3458,Z7541,Z3458,Z3458⟩⟩,⟨⟨Z654,(R Z4982 u107 107),Z654,Z654⟩,⟨Z1643,Z5626,Z1643,Z1643⟩,⟨Z2567,Z6966,Z2567,Z2567⟩,⟨Z3663,(R Z7750 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z5229 u93 93),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5737 u38 38) u102 102),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u120 Z2914 120),Z7185,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3864⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R (R Z4379 u38 38) u93 93) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1158 71),(R (R Z5456 u38 38) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,Z6206,Z2207,Z2207⟩,⟨Z3317,(R Z7416 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u26 Z459 26),Z4623,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1393,(R Z5550 u93 93),Z1393,Z1393⟩,⟨Z2413,Z6887,Z2413,Z2413⟩,⟨Z3519,(R Z7593 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R Z5003 u38 38) u102 102) u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1698 65),(R (R (R Z5657 u38 38) u100 100) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2637 u52 52),Z7011,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3716,Z7788,Z3716,Z3716⟩⟩,⟨⟨(R Z915 u90 90),(R Z5257 u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1997 7),Z5768,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2952 121),Z7231,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3899⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34147 ok34147)
