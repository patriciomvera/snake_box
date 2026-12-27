import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s35081 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244383) (lf 891813892429758502) (lf 90117)) (node (lf 2886000675) (lf 837755296893321244) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035271) (lf 918844280918343752) (lf 128107132035271) (lf 128107132035271)) (node (lf 129757540335786) (lf 882809985133166600) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 81000834017446539126980612) (lf 112159246352395) (lf 118760410644548) (lf 81000834017446539126980612)) (node (lf 11068262641749675245580) (lf 8265042159511796252716) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449862223) (lf 90168208162824) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 8781370831999322030092) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403111059) (lf 109960223064118) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 123151745450036) (lf 1466419) (lf 1466419)) (node (lf 122610379350219) (lf 101166881923120) (lf 122610379350219) (lf 122610379350219)) (node (lf 3482023) (lf 7674728321559367811092) (lf 3482023) (lf 3482023))) (node (node (lf 1279038238836817932) (lf 5772050443) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1144019321196232862) (lf 900822184887844922) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9445746397716005191888) (lf 118757188075528) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391797) (lf 1044942876024799258) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 3359079) (lf 972891879862042662) (lf 1335431)) (node (lf 3557072931) (lf 8486403079600620503068) (lf 3557072931) (lf 3557072931)) (node (lf 12175256455500821782538) (lf 1144024264971305032) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 17114718383) (lf 127556636950536) (lf 17114718383) (lf 17114718383))) (node (node (lf 385041) (lf 85767678558219) (lf 972885284402790462) (lf 385041)) (node (lf 130304007577741) (lf 9150593961442522431532) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223437) (lf 1103466580496564236) (lf 6510223437) (lf 6510223437)) (node (lf 9445854497302812229816) (lf 8781415867995595816972) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10256632915856606773254) (lf 102260219002891) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65424633159703) (lf 1117019159478976564) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101304989) (lf 14497022075) (lf 15101304989) (lf 15101304989)) (node (lf 3244303) (lf 7231844335302459260950) (lf 3244303) (lf 3244303))) (node (node (lf 8117288054694580748428) (lf 139647037456470) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235326147) (lf 8043699252721969889338) (lf 15235326147) (lf 15235326147)) (node (lf 23891558436) (lf 738678302235164680) (lf 23891558436) (lf 23891558436)) (node (lf 3350935) (lf 936849888300892192) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3359091) (lf 936849889374634032) (lf 2483200005)) (node (lf 56628540137507) (lf 94563637559340) (lf 56628540137507) (lf 56628540137507)) (node (lf 1495239061920104460) (lf 8265123241897275113548) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1007667) (lf 828743704692031500) (lf 1007667) (lf 1007667))) (node (node (lf 1433735) (lf 1035922479140667403) (lf 972891882009526342) (lf 1433735)) (node (lf 7449468971) (lf 918836583665713204) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322158224) (lf 1103489670912180246) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1810621) (lf 8191210129628363997196) (lf 1810621) (lf 1810621))) (node (node (lf 118757994446996) (lf 119855827861568) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015911276715) (lf 126450682822710) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025195679) (lf 1103512763877933126) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277083) (lf 8191210135125922136086) (lf 3277083) (lf 3277083))) (node (node (lf 86441664369572614550798358) (lf 1144040757645852683) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 112713432342661) (lf 918844280247222336) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805324288167) (lf 118758261948424) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457353) (lf 1044926384021225508) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4899020805) (lf 3391869) (lf 972891880533131312) (lf 4899020805)) (node (lf 90067113590792198824411146) (lf 7379535393577343860780) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132676) (lf 1117012562409111638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2040053) (lf 1044917586317459468) (lf 2040053) (lf 2040053))) (node (node (lf 5436219409) (lf 9060401204) (lf 5436219409) (lf 5436219409)) (node (lf 3288719405) (lf 918844280247222324) (lf 3288719405) (lf 3288719405)) (node (lf 52232641372183) (lf 882795695173042212) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153061708850118846) (lf 1071984264059142156) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 120407060603027) (lf 981894675969933323) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956091) (lf 119852807913526) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457250336) (lf 720652908340805640) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 7453232287984164061210) (lf 3260711) (lf 3260711))) (node (node (lf 10625612834976808796176) (lf 918820090991247388) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 127007486189767) (lf 123151745450048) (lf 127007486189767) (lf 127007486189767)) (node (lf 16644907238) (lf 855780690384781320) (lf 16644907238) (lf 16644907238)) (node (lf 3375445) (lf 1044942876695887908) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286731) (lf 3375457) (lf 999900283486847014) (lf 286731)) (node (lf 11208532131) (lf 8264979100320919928860) (lf 11208532131) (lf 11208532131)) (node (lf 128107668906181) (lf 9150503904843137646664) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906480301) (lf 999903577189629960) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479126669) (lf 136348502523915) (lf 118760544862278) (lf 112710479126669)) (node (lf 1351104630041640972) (lf 918828887621337132) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040730831) (lf 16443179016) (lf 16040730831) (lf 16040730831)) (node (lf 141303956300009) (lf 7231871351402665394188) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14161240211) (lf 119852807667723) (lf 14161240211) (lf 14161240211)) (node (lf 3691405347) (lf 119852807929908) (lf 3691405347) (lf 3691405347)) (node (lf 122610245066907) (lf 936845487771353136) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 7674737328758622568468) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638235) (lf 126450682986507) (lf 103914654638235) (lf 103914654638235)) (node (lf 1441187619047604256) (lf 1008908577555349562) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9445746397715736690848) (lf 882787994900283400) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3522869) (lf 972891879056736282) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3539303) (lf 1044957170481479718) (lf 1597579)) (node (lf 3557138469) (lf 85767679016988) (lf 3557138469) (lf 3557138469)) (node (lf 13758980291) (lf 9371927884122838220872) (lf 13758980291) (lf 13758980291)) (node (lf 7449747505) (lf 999913472794427400) (lf 7449747505) (lf 7449747505))) (node (node (lf 385035) (lf 1116978477548142603) (lf 972891881472655422) (lf 385035)) (node (lf 8707709976289488486564) (lf 4295409716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553310987325458780586000) (lf 1103475376589717516) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007707) (lf 972874285930905612) (lf 1007707) (lf 1007707))) (node (node (lf 86871553228934) (lf 1035930175722176523) (lf 86871553228934) (lf 86871553228934)) (node (lf 1531963) (lf 918836583665713206) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 15570763899) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178773) (lf 6493992586751244533782) (lf 3178773) (lf 3178773))) (node (node (lf 8117414157133615890572) (lf 1117012562409111563) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161633475) (lf 1008908577555513402) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365639) (lf 101165807435784) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473729) (lf 972881983854592032) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221601413) (lf 3506547) (lf 1071957878195994672) (lf 13221601413)) (node (lf 1035923583015338118) (lf 1035922479140732972) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323595) (lf 9372062994310682837068) (lf 130306155323595) (lf 130306155323595)) (node (lf 13651140118577370775602) (lf 7453151215494289850380) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1695919) (lf 3624304651) (lf 1071975471858434118) (lf 1695919)) (node (lf 11879702699) (lf 1035930175722176564) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 101165405528090) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902529118) (lf 8781541968785162420236) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 118759605141652) (lf 126452897726528) (lf 118759605141652) (lf 118759605141652)) (node (lf 855787295844221098) (lf 109956800512054) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 140202699612319) (lf 127557308473424) (lf 140202699612319) (lf 140202699612319)) (node (lf 3440925) (lf 1044942875756363798) (lf 3440925) (lf 3440925))) (node (node (lf 14966595743) (lf 774704901304713244) (lf 14966595743) (lf 14966595743)) (node (lf 109964384813188) (lf 1008916274136809536) (lf 109964384813188) (lf 109964384813188)) (node (lf 135805726941383) (lf 101166210138120) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342667) (lf 7305703376888051138596) (lf 3342667) (lf 3342667)))) (node (node (node (lf 106507) (lf 3506557) (lf 999917876343980080) (lf 106507)) (node (lf 11745468587) (lf 900814488306450476) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 1144050653250650198) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147479) (lf 6493947545257412608012) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879587985) (lf 123154362794036) (lf 11879587985) (lf 11879587985)) (node (lf 4362477615) (lf 1008916274136809524) (lf 4362477615) (lf 4362477615)) (node (lf 12618104422856248672278) (lf 1103512761596231716) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249067257) (lf 7674584206371291693076) (lf 17249067257) (lf 17249067257))) (node (node (lf 120409073868947) (lf 1117002668079775816) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956063) (lf 139646433132598) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025212065) (lf 101164465094664) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522857) (lf 7231889373497756303386) (lf 3522857) (lf 3522857))) (node (node (lf 10805829789) (lf 1008892084880834588) (lf 10805829789) (lf 10805829789)) (node (lf 1035941177416278150) (lf 119852807929920) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16644907208) (lf 118759067353096) (lf 16644907208) (lf 16644907208)) (node (lf 3490133) (lf 1044949473765752868) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 8191210143922015158310) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 981870486714056732) (lf 11476983971) (lf 11476983971)) (node (lf 1044949476249747652) (lf 1008916274136907848) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449927727) (lf 936856480001851400) (lf 7449927727) (lf 7449927727))) (node (node (lf 112711552835717) (lf 85765531074571) (lf 118761215950928) (lf 112711552835717)) (node (lf 103915460059301) (lf 9371864818334892130348) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972615) (lf 134703730999304) (lf 14966972615) (lf 14966972615)) (node (lf 136905775456441) (lf 6494019602851450667020) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182836931262867980292) (lf 136347495350283) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 102266595197074) (lf 139646433148980) (lf 102266595197074) (lf 102266595197074)) (node (lf 999920078253867162) (lf 127555160989744) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178765) (lf 972891878654083092) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230805) (lf 139646433132555) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033730115) (lf 900822185693216826) (lf 5033730115) (lf 5033730115)) (node (lf 6913024035) (lf 999881586956746760) (lf 6913024035) (lf 6913024035)) (node (lf 3359035) (lf 1044925284241145888) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 8191210146121038413866) (lf 7158066364012550996100)) (node (lf 11074289796) (lf 9150566931048665137180) (lf 11074289796) (lf 11074289796)) (node (lf 8043708269824413548682) (lf 9150620998433449492552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202317522141232) (lf 127558247759880) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1187975) (lf 837764092583575563) (lf 1044943978355015748) (lf 1187975)) (node (lf 8707709976289488437388) (lf 5771804724) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556937) (lf 134705744805900) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105581) (lf 882806691430170636) (lf 2105581) (lf 2105581))) (node (node (lf 12416458903) (lf 109960223064128) (lf 12416458903) (lf 12416458903)) (node (lf 11585104751532957909034) (lf 1116994970222805046) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701855) (lf 936856482887630916) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211543) (lf 7010555464011580047382) (lf 3211543) (lf 3211543))) (node (node (lf 4228128799) (lf 1035951068658057312) (lf 4228128799) (lf 4228128799)) (node (lf 5704818755) (lf 8265123232001670463546) (lf 5704818755) (lf 5704818755)) (node (lf 13208400238163494748198) (lf 909815090625380360) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195205) (lf 1071975469308297248) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3424633) (lf 1044939578966261808) (lf 1105927)) (node (lf 3288653861) (lf 94562295398444) (lf 3288653861) (lf 3288653861)) (node (lf 130305886871693) (lf 1117012562409111636) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007219) (lf 1044916486805815308) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 4295393291) (lf 127557846040656) (lf 2214731789)) (node (lf 11745452199) (lf 112155286831156) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 1103472079396962336) (lf 14698569875) (lf 14698569875)) (node (lf 141304358887647) (lf 8781559983183671934988) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 85231410240267290920763402) (lf 139646432968711) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 1035937872303685686) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9371954918371161129118) (lf 15571026043) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522847) (lf 999917874599149590) (lf 3522847) (lf 3522847))) (node (node (lf 12819095703) (lf 8043555121041219354652) (lf 12819095703) (lf 12819095703)) (node (lf 47834058006599) (lf 112155823800384) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266394310) (lf 909818389160312840) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457357) (lf 1044931881579446308) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155211) (lf 3408255) (lf 891817192172601406) (lf 1155211)) (node (lf 12550791339) (lf 981879282807078956) (lf 12550791339) (lf 12550791339)) (node (lf 5436465223) (lf 9372063005305799114848) (lf 5436465223) (lf 5436465223)) (node (lf 8523800631) (lf 7453178237092054122508) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 136348502523956) (lf 1204243) (lf 1204243)) (node (lf 532529) (lf 112155823800372) (lf 532529) (lf 532529)) (node (lf 16711885001) (lf 1103490771497566246) (lf 16711885001) (lf 16711885001)) (node (lf 3162371) (lf 1044926382947483668) (lf 3162371) (lf 3162371))) (node (node (lf 8043618171440365453450) (lf 112155823800331) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96114251522628260181950494) (lf 139646433148982) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 141302345490641) (lf 999876089398525960) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309867) (lf 972870988335497242) (lf 3309867) (lf 3309867))) (node (node (lf 15100813469) (lf 837755296490635292) (lf 15100813469) (lf 15100813469)) (node (lf 40136939708425) (lf 1117012562409111616) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906463915) (lf 107764488110088) (lf 15906463915) (lf 15906463915)) (node (lf 3424599) (lf 828755801064947750) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 8191237165519779430438) (lf 1335429)) (node (lf 15235113123) (lf 900805693018800156) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 981894675970048072) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 909835981346619400) (lf 17114718439) (lf 17114718439))) (node (node (lf 7527046280383705464964) (lf 900805696709787676) (lf 122060287705182) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 1144008871808499756) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465229) (lf 134705073340424) (lf 5436465229) (lf 5436465229)) (node (lf 141303956054201) (lf 7674611223571009454092) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85771907383428) (lf 102258876825611) (lf 85771907383428) (lf 85771907383428)) (node (lf 169328347742228) (lf 1144034160575987764) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101305051) (lf 108864000188486) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 5903651740395191353366) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638221) (lf 123151745466379) (lf 103914654638221) (lf 103914654638221)) (node (lf 6644392003) (lf 8486403096093294919738) (lf 6644392003) (lf 6644392003)) (node (lf 1859779) (lf 891797393312530440) (lf 1859779) (lf 1859779)) (node (lf 3506491) (lf 7674638256163890004000) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 8191291210914331230250) (lf 4630585349)) (node (lf 3691307043) (lf 837764092583641132) (lf 3691307043) (lf 3691307043)) (node (lf 42336231399437) (lf 1117004865827668044) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 6051198665889813790732) (lf 974931) (lf 974931))) (node (node (lf 1302667) (lf 94563637493771) (lf 999917877686157380) (lf 1302667)) (node (lf 4228259887) (lf 136347495350324) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322191048) (lf 1103475377126588436) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007261) (lf 127555697999884) (lf 2007261) (lf 2007261))) (node (node (lf 14563942549) (lf 9060384832) (lf 14563942549) (lf 14563942549)) (node (lf 105016045559979) (lf 5637668918) (lf 105016045559979) (lf 105016045559979)) (node (lf 105785658228184424664121374) (lf 1103496271203270726) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326231) (lf 8781442895090918227990) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 1144037459715145824) (lf 6375596059) (lf 6375596059)) (node (lf 5704884293) (lf 9371954898024021098554) (lf 5704884293) (lf 5704884293)) (node (lf 135805726957799) (lf 127554086502408) (lf 135805726957799) (lf 135805726957799)) (node (lf 3227975) (lf 7305658340891777351716) (lf 3227975) (lf 3227975)))) (node (node (node (lf 581639) (lf 3539321) (lf 972886382974910512) (lf 581639)) (node (lf 162730942447652) (lf 981879282806997036) (lf 162730942447652) (lf 162730942447652)) (node (lf 121510062301325) (lf 1117019159478976596) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859795) (lf 7010438364923710062604) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 112155286732811) (lf 127558248759390) (lf 3288473609)) (node (lf 16040452263) (lf 123151745286196) (lf 16040452263) (lf 16040452263)) (node (lf 186922681647124) (lf 134704671227936) (lf 186922681647124) (lf 186922681647124)) (node (lf 140204310388927) (lf 999917873928060940) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 87421711769747) (lf 109960223162440) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916332482716) (lf 1008918473160097846) (lf 103916332482716) (lf 103916332482716)) (node (lf 53332689952801) (lf 134706148212846) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 7674566195271317061658) (lf 3277089) (lf 3277089))) (node (node (lf 35736342749213) (lf 85765531271196) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217821735768226848774) (lf 1117004865827602496) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266164902) (lf 792726996127137800) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211601) (lf 118759605174308) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155085) (lf 3539327) (lf 127556101013566) (lf 1155085)) (node (lf 26941055131685) (lf 1144008871808335916) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 134699569741832) (lf 6375989323) (lf 6375989323)) (node (lf 17114800375) (lf 1044919785340747788) (lf 17114800375) (lf 17114800375))) (node (node (lf 10134659219) (lf 139646432870411) (lf 10134659219) (lf 10134659219)) (node (lf 97318457409680) (lf 1117004865827602484) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765696389844703002698) (lf 134705745018918) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293443) (lf 1044931880505704468) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236557) (lf 1035940071326973963) (lf 18143888236557) (lf 18143888236557)) (node (lf 139650796044462) (lf 1144037459110920246) (lf 139650796044462) (lf 139650796044462)) (node (lf 141302345441489) (lf 101165002031112) (lf 141302345441489) (lf 141302345441489)) (node (lf 3457325) (lf 8191147086930162090010) (lf 3457325) (lf 3457325))) (node (node (lf 1335331) (lf 981870486713974812) (lf 1335331) (lf 1335331)) (node (lf 114912455614661) (lf 1117019159478976576) (lf 114912455614661) (lf 114912455614661)) (node (lf 15235375275) (lf 14497021960) (lf 15235375275) (lf 15235375275)) (node (lf 3440987) (lf 972874287675736102) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 909828290939273254) (lf 155653)) (node (lf 3422871587) (lf 7379535384781250838556) (lf 3422871587) (lf 3422871587)) (node (lf 128107668906183) (lf 8043699260418551283784) (lf 128107668906183) (lf 128107668906183)) (node (lf 130857051963562) (lf 891817184522125320) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 95117487743109) (lf 9060384779) (lf 999906881764573252) (lf 95117487743109)) (node (lf 1351106279510458404) (lf 8486403088396713525292) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448523) (lf 134701314785288) (lf 14027448523) (lf 14027448523)) (node (lf 25233924214) (lf 972867688861040652) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013723795) (lf 5637586955) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 126450682986548) (lf 3691421747) (lf 3691421747)) (node (lf 122610379350171) (lf 1103489672657010736) (lf 122610379350171) (lf 122610379350171)) (node (lf 3514795) (lf 972885281584218132) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305586188) (lf 119852807913483) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356162593) (lf 918836583665762362) (lf 35738356162593) (lf 35738356162593)) (node (lf 8302034753247350751392) (lf 999880487445102600) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3424565) (lf 7453376403172240179226) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3408231) (lf 8191291208715307974694) (lf 1597575)) (node (lf 3557138469) (lf 9150485866255372320796) (lf 3557138469) (lf 3557138469)) (node (lf 12175256455500754599946) (lf 8265123239698251857992) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140203773452495) (lf 118760812396552) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647185) (lf 981870486713761803) (lf 8191237178713918963774) (lf 647185)) (node (lf 103915460010125) (lf 9150620983040286703660) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448785) (lf 1103469879031496716) (lf 5436448785) (lf 5436448785)) (node (lf 9187586568371679461560) (lf 7231916387398939181068) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10256777031044682629126) (lf 102263641784378) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512784544503578662) (lf 1144040757645852724) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832738461) (lf 134705074077790) (lf 14832738461) (lf 14832738461)) (node (lf 3260687) (lf 7674566193072293806102) (lf 3260687) (lf 3260687))) (node (node (lf 8117414157133615939732) (lf 139646433148939) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624729795) (lf 9150503897146556252218) (lf 13624729795) (lf 13624729795)) (node (lf 195719646969892) (lf 747685501624123400) (lf 195719646969892) (lf 195719646969892)) (node (lf 3375425) (lf 118759605141536) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3391859) (lf 118759605272624) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 94563771777068) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495237412451287052) (lf 9150566957436944203852) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811091) (lf 7010429357724455305228) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 1116987274648551468) (lf 1044949476047454278) (lf 1695879)) (node (lf 4228243495) (lf 102260219002932) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229187940496) (lf 1103475377529241626) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1153055660864929980) (lf 7453376395475658784780) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 972878685320429716) (lf 119852807749643) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015911276699) (lf 136347495432246) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202833862863) (lf 134705745313866) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326235) (lf 7674728322658879438870) (lf 3326235) (lf 3326235))) (node (node (lf 10805829787) (lf 1144050653854679160) (lf 10805829787) (lf 10805829787)) (node (lf 112163609419970) (lf 109956800512064) (lf 112163609419970) (lf 112163609419970)) (node (lf 128108608413863) (lf 999889283538255880) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162443) (lf 972870989006585892) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4899086345) (lf 3416479) (lf 8191291214212866113584) (lf 4899086345)) (node (lf 10994466657705893576714) (lf 8043618180232095678508) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8117504253868195217548) (lf 1117015860944044118) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023543) (lf 8781325796003048243212) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 119852807651335) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622125) (lf 109956800512052) (lf 35737416622125) (lf 35737416622125)) (node (lf 65427317907479) (lf 1103496268921569316) (lf 65427317907479) (lf 65427317907479)) (node (lf 1153061708849987774) (lf 7231799298206673846292) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 120409073885339) (lf 981894679258415176) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356211759) (lf 123151745450038) (lf 35738356211759) (lf 35738356211759)) (node (lf 193520556703776) (lf 747674506507681800) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309863) (lf 6494019610548032061466) (lf 3309863) (lf 3309863))) (node (node (lf 10625756950164884652048) (lf 85767544537116) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 927851487757353094) (lf 126450682986560) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15638249672) (lf 882802288551657480) (lf 15638249672) (lf 15638249672)) (node (lf 3391829) (lf 972886382169604132) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548875) (lf 3408225) (lf 127555698212902) (lf 548875)) (node (lf 11476967587) (lf 9150422815860589019164) (lf 11476967587) (lf 11476967587)) (node (lf 128107668971721) (lf 9371864833728054919240) (lf 128107668971721) (lf 128107668971721)) (node (lf 1957999) (lf 127556100014088) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 774704900767711243) (lf 999907981276201030) (lf 112711552868493)) (node (lf 1351106279510409228) (lf 918828887755554860) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13893198023) (lf 134703328296968) (lf 13893198023) (lf 13893198023)) (node (lf 141303956299993) (lf 7453232280287582666764) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1220629) (lf 123154362794038) (lf 1220629) (lf 1220629)) (node (lf 3691405331) (lf 123151745466420) (lf 3691405331) (lf 3691405331)) (node (lf 122610245001371) (lf 134704671359024) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 972886381095862292) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682651) (lf 136348502523988) (lf 121506840682651) (lf 121506840682651)) (node (lf 175926222913568) (lf 1035930175722225722) (lf 175926222913568) (lf 175926222913568)) (node (lf 9445746396616225063072) (lf 891795194289242120) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3359031) (lf 8191291202118238208026) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3244399) (lf 972874287944171562) (lf 1335443)) (node (lf 94569074278532) (lf 1035913683047972892) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698520779) (lf 8486511190180933402696) (lf 14698520779) (lf 14698520779)) (node (lf 24696963152) (lf 127557308121096) (lf 24696963152) (lf 24696963152))) (node (node (lf 647215) (lf 1144000075715018763) (lf 1044949475510583358) (lf 647215)) (node (lf 8707655931444491223180) (lf 109955995058228) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858317001) (lf 1103478675124649996) (lf 114912858317001) (lf 114912858317001)) (node (lf 1007675) (lf 8191147079233580695564) (lf 1007675) (lf 1007675))) (node (node (lf 10805764245) (lf 1116994970222805003) (lf 10805764245) (lf 10805764245)) (node (lf 34638576115739) (lf 102260219002934) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825498701911) (lf 130854232744046) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195157) (lf 1044925283570057238) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 1117012563684425818) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 1116994970223018042) (lf 15235375299) (lf 15235375299)) (node (lf 65428391780423) (lf 855771894291628040) (lf 65428391780423) (lf 65428391780423)) (node (lf 3506497) (lf 1044942876427452448) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 7305766433879904206896) (lf 11074183301)) (node (lf 126455045701766) (lf 1116987273641361452) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912724082829) (lf 136347495612500) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 7674512144379207122956) (lf 2023669) (lf 2023669))) (node (node (lf 7600842271574581133446) (lf 102258474123275) (lf 1044957172628963398) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 1116994970222805044) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 909811795379175450) (lf 6107619411) (lf 6107619411)) (node (lf 14093884496544902529086) (lf 972888579582279692) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269787) (lf 126450682822667) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 109956934729782) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1144037465621479630) (lf 1103512764549021776) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3473693) (lf 972891878788300822) (lf 3473693) (lf 3473693))) (node (node (lf 10671579287) (lf 774704901438930972) (lf 10671579287) (lf 10671579287)) (node (lf 112163408068740) (lf 1035937872303685696) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805726941351) (lf 855775192826560520) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375437) (lf 7674638258362913259556) (lf 3375437) (lf 3375437)))) (node (node (node (lf 221195) (lf 3539325) (lf 127557845778480) (lf 221195)) (node (lf 102815948431523) (lf 918828887084367916) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898083468) (lf 9150621008329054142554) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147447) (lf 828747003226963980) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027071633) (lf 123151745187851) (lf 14027071633) (lf 14027071633)) (node (lf 4362477613) (lf 1035937872303685684) (lf 4362477613) (lf 4362477613)) (node (lf 136904298930377) (lf 134702523793446) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249067233) (lf 828753600833699860) (lf 17249067233) (lf 17249067233))) (node (node (lf 6862900449933387776138) (lf 1144024265575612488) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576148527) (lf 119852807929910) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025179345) (lf 891789696731021320) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162411) (lf 7305676349792728727578) (lf 3162411) (lf 3162411))) (node (node (lf 123705863954589) (lf 1035913683047710748) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035941177349128326) (lf 126450683002944) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040960227) (lf 999895880608120840) (lf 16040960227) (lf 16040960227)) (node (lf 3539285) (lf 999917875538673700) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 1044939578295173158) (lf 1106053)) (node (lf 12013854883) (lf 1116978477548437532) (lf 12013854883) (lf 12013854883)) (node (lf 1044953874296258756) (lf 1035937872303784008) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8523735119) (lf 118760409694216) (lf 8523735119) (lf 8523735119))) (node (node (lf 112711552966797) (lf 837755296490422283) (lf 999913478834339920) (lf 112711552966797)) (node (lf 95119232770189) (lf 981879282807242796) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 134704133701640) (lf 16040714439) (lf 16040714439)) (node (lf 136905775325369) (lf 7010528436916257636364) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182981046450943836164) (lf 139647037456438) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 169328347856932) (lf 1008926169741606964) (lf 169328347856932) (lf 169328347856932)) (node (lf 999920078253801626) (lf 134702926594110) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195149) (lf 8191291198819703324692) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186381) (lf 119855827861590) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033746499) (lf 900822185827434554) (lf 5033746499) (lf 5033746499)) (node (lf 1892579) (lf 127553415331848) (lf 1892579) (lf 1892579)) (node (lf 3391803) (lf 828753601639006240) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3375473) (lf 1044942877098541098) (lf 872488965)) (node (lf 94569074278532) (lf 9150620974244193681436) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 9371981927318366765128) (lf 1679437) (lf 1679437)) (node (lf 24696717360) (lf 5534689831825006821388) (lf 24696717360) (lf 24696717360))) (node (node (lf 1302673) (lf 94567060209708) (lf 1044946177378304068) (lf 1302673)) (node (lf 1433647) (lf 119852807667764) (lf 1433647) (lf 1433647)) (node (lf 114912724066449) (lf 1103512759985618956) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105565) (lf 909828289194442764) (lf 2105565) (lf 2105565))) (node (node (lf 14563942551) (lf 109955995140107) (lf 14563942551) (lf 14563942551)) (node (lf 11585104751532957909018) (lf 1144016568389681206) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451415) (lf 118760410144836) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 7674638250666331865110) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 1035951066443415563) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 9150566947541339553850) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777123) (lf 936836688792256520) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227973) (lf 1071984265401319456) (lf 3227973) (lf 3227973)))) (node (node (node (lf 73735) (lf 3449251) (lf 972885283463266352) (lf 73735)) (node (lf 2617548809) (lf 918828887084285996) (lf 2617548809) (lf 2617548809)) (node (lf 121510062301381) (lf 1144034160575987796) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023651) (lf 8781316788803793485836) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 9328656436) (lf 1071975472529522768) (lf 3288473613)) (node (lf 12819226795) (lf 5637668916) (lf 12819226795) (lf 12819226795)) (node (lf 119860928987282) (lf 792721503602212896) (lf 119860928987282) (lf 119860928987282)) (node (lf 141304358887615) (lf 972891878117212172) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 85232590831888008332066826) (lf 139647037456448) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107373) (lf 1117002666804314166) (lf 12685107373) (lf 12685107373)) (node (lf 1144037465621381278) (lf 134706148081774) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178785) (lf 1071975468637208598) (lf 3178785) (lf 3178785))) (node (node (lf 14966579351) (lf 8486276978811053899804) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 112155958018112) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 118758396182536) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490125) (lf 855785095276511268) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1269899) (lf 3441023) (lf 936853188446388286) (lf 1269899)) (node (lf 12550758563) (lf 1008900880973955116) (lf 12550758563) (lf 12550758563)) (node (lf 6376005711) (lf 9372063008604333998182) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 7674539165976971395084) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 136347495333899) (lf 1543675923) (lf 1543675923)) (node (lf 4362477585) (lf 981896874993221684) (lf 4362477585) (lf 4362477585)) (node (lf 136354476007624) (lf 1103492970520854566) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195139) (lf 7305703368091958116372) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539877081226) (lf 112155958018059) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551866543) (lf 1117012562409111606) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025113761) (lf 675621309442588680) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375405) (lf 8191120065332397817882) (lf 3375405) (lf 3375405))) (node (node (lf 123705863938193) (lf 85766202376220) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120453641) (lf 1035951066443415616) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040878283) (lf 108863999754248) (lf 16040878283) (lf 16040878283)) (node (lf 3490135) (lf 972870989140803622) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 1044942876830105638) (lf 1597573)) (node (lf 8338730055520019054755) (lf 900805693153017884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50033081294923) (lf 1008916274136924232) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 936857579513495560) (lf 16040911055) (lf 16040911055))) (node (node (lf 7527046286980976582794) (lf 918820090991050763) (lf 15571026104) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 1116987273641639980) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223439) (lf 16443572232) (lf 6510223439) (lf 6510223439)) (node (lf 136904835801273) (lf 972870987395973132) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 30238650327059) (lf 900822184887795723) (lf 30238650327059) (lf 30238650327059)) (node (lf 34638307680279) (lf 1035951066443415604) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832853197) (lf 134704134553680) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 6272586621870053474326) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682637) (lf 126450683002891) (lf 121506840682637) (lf 121506840682637)) (node (lf 13356277955) (lf 9150485882748046737466) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 909811792090447880) (lf 1859747) (lf 1859747)) (node (lf 3522875) (lf 972874287273082912) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 855785096081817648) (lf 1409392645)) (node (lf 3691372583) (lf 94562295382060) (lf 3691372583) (lf 3691372583)) (node (lf 44535388872717) (lf 1144026463994544204) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 6124985642184786214924) (lf 974899) (lf 974899))) (node (node (lf 1433739) (lf 94563771711499) (lf 127557845942340) (lf 1433739)) (node (lf 7449485359) (lf 139646432886836) (lf 7449485359) (lf 7449485359)) (node (lf 8265082710607389065360) (lf 101165002874900) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007229) (lf 7305766414088694906892) (lf 2007229) (lf 2007229))) (node (node (lf 14564139157) (lf 5637668875) (lf 14564139157) (lf 14564139157)) (node (lf 105016045559963) (lf 5771886646) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658228184424395685918) (lf 118760544362566) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162395) (lf 882806692101259286) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 1144037459110920203) (lf 4228112407) (lf 4228112407)) (node (lf 5704818693) (lf 9150620990736868098106) (lf 5704818693) (lf 5704818693)) (node (lf 131407277777095) (lf 792723697592205320) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260743) (lf 7674593222366639472676) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 3187075) (lf 1044943977012838448) (lf 1237127)) (node (lf 162730942447624) (lf 1116987273641377836) (lf 162730942447624) (lf 162730942447624)) (node (lf 130306155323533) (lf 1144040757645852756) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 7231799293808627335180) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 112159514787892) (lf 130857454731374) (lf 5435957257)) (node (lf 16040583343) (lf 126450682822708) (lf 16040583343) (lf 16040583343)) (node (lf 1531270608053633044) (lf 134705744969760) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204310257855) (lf 1071975467966119948) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 102815008792731) (lf 109956800512011) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 1117004865827602486) (lf 1564735) (lf 1564735)) (node (lf 193520556818512) (lf 130857453969518) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326241) (lf 7453223280784909303834) (lf 3326241) (lf 3326241))) (node (node (lf 53328528793629) (lf 837755296490618908) (lf 53328528793629) (lf 53328528793629)) (node (lf 98531217821735768159698950) (lf 1144026463994478656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 101166478606344) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 127555698196516) (lf 3244369) (lf 3244369)))) (node (node (node (lf 42334217805837) (lf 9060122635) (lf 891820490707484740) (lf 42334217805837)) (node (lf 26941055131661) (lf 7527172396562072010796) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 134700240912392) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 8781343810401557757964) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 102258474139659) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409680) (lf 1144026463994478644) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765696389844703002650) (lf 127554489901094) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3318163) (lf 891813891221798932) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 1117004865827602443) (lf 15944730714125) (lf 15944730714125)) (node (lf 139650796044446) (lf 1117019159478976566) (lf 139650796044446) (lf 139650796044446)) (node (lf 123709622460577) (lf 882786895388639240) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506477) (lf 882806692369694746) (lf 3506477) (lf 3506477))) (node (node (lf 2617548835) (lf 1035913683047727132) (lf 2617548835) (lf 2617548835)) (node (lf 119310502125765) (lf 1144040757645852736) (lf 119310502125765) (lf 119310502125765)) (node (lf 130857723248842) (lf 122058139484168) (lf 130857723248842) (lf 130857723248842)) (node (lf 3473755) (lf 1044931881713664038) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 936849888703545382) (lf 548869)) (node (lf 6644097059) (lf 837755298235498524) (lf 6644097059) (lf 6644097059)) (node (lf 119311039013061) (lf 8265060189303468556360) (lf 119311039013061) (lf 119311039013061)) (node (lf 1941709) (lf 909831583300042760) (lf 1941709) (lf 1941709))) (node (node (lf 112709673787525) (lf 9060401163) (lf 127556503666756) (lf 112709673787525)) (node (lf 11068262641749675245580) (lf 9150485875051465343020) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448519) (lf 134701583253512) (lf 14027448519) (lf 14027448519)) (node (lf 25233924214) (lf 6272640659568023879692) (lf 25233924214) (lf 25233924214))) (node (node (lf 14161207443) (lf 9060401206) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 136347495596084) (lf 3959857203) (lf 3959857203)) (node (lf 121510733373595) (lf 1103490772168654896) (lf 121510733373595) (lf 121510733373595)) (node (lf 3383707) (lf 8191237155624174780436) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397525) (lf 123154362794068) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028272) (lf 102260219052090) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005191840) (lf 127553281097736) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473717) (lf 7674755346455666966554) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204363) (lf 3424615) (lf 1044949473899970598) (lf 1204363)) (node (lf 368677) (lf 9371846795140289593372) (lf 368677) (lf 368677)) (node (lf 120410416455883) (lf 8486484168583169130568) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773452463) (lf 127556905418760) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 90119) (lf 1008892084880637963) (lf 1044942878440718398) (lf 90119)) (node (lf 130303739076749) (lf 9372062976718496792620) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 1103472078054785036) (lf 6510223433) (lf 6510223433)) (node (lf 9445854496202495295672) (lf 7453277316283856453644) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10256777044238822162438) (lf 102260353220619) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11437512784544503578646) (lf 1144050653250650164) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 122058139721822) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 8191075027137100775446) (lf 3293455) (lf 3293455))) (node (node (lf 8117414157133615939724) (lf 1008926169741606923) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161600707) (lf 9371864826031473524794) (lf 14161600707) (lf 14161600707)) (node (lf 23891312676) (lf 765699900402040840) (lf 23891312676) (lf 23891312676)) (node (lf 3408193) (lf 127555698163744) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3424627) (lf 999900284157935664) (lf 10000375941)) (node (lf 127005338427555) (lf 981879282806980652) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724082885) (lf 9371927886321861476428) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 7231790286609372577804) (lf 811059) (lf 811059))) (node (node (lf 1433759) (lf 1116987273641295883) (lf 999917877820375110) (lf 1433759)) (node (lf 7449468967) (lf 981886979388424244) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 765696607303057434) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 8191246158425383026700) (lf 2089087) (lf 2089087))) (node (node (lf 118759605059732) (lf 123154362794048) (lf 118759605059732) (lf 118759605059732)) (node (lf 105015911211163) (lf 139646432968758) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862815) (lf 118761215451216) (lf 140202833862815) (lf 140202833862815)) (node (lf 3375389) (lf 972885281718435862) (lf 3375389) (lf 3375389))) (node (node (lf 10805829783) (lf 1144050653250650123) (lf 10805829783) (lf 10805829783)) (node (lf 918844288368394372) (lf 109956934729792) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143526567) (lf 127554354970632) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195211) (lf 828759099465662500) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205138888510980100) (lf 3441021) (lf 1044949474571059248) (lf 9740205138888510980100)) (node (lf 10994520702000933650442) (lf 9150422824656682041388) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8707800064226900869260) (lf 1117019159478976598) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523817079) (lf 6125012663782550487052) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 119852807651339) (lf 11879456909) (lf 11879456909)) (node (lf 4362477615) (lf 109956934729780) (lf 4362477615) (lf 4362477615)) (node (lf 65426780905495) (lf 1103503965503078436) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153061708313116862) (lf 7674539170375017906196) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 102815008776339) (lf 1008916276754251848) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356211743) (lf 126450682986550) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025212121) (lf 765688905285599240) (lf 123710025212121) (lf 123710025212121)) (node (lf 3408169) (lf 828755800259641370) (lf 3408169) (lf 3408169))) (node (node (lf 87046201075363972919820304) (lf 85767678754844) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8486430125394151096454) (lf 136347495596096) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136355080093896) (lf 891809487940616200) (lf 136355080093896) (lf 136355080093896)) (node (lf 3424597) (lf 1044943976207532068) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286739) (lf 3440993) (lf 1071957877524906022) (lf 286739)) (node (lf 12013838499) (lf 9371783744745506291740) (lf 12013838499) (lf 12013838499)) (node (lf 8560262142083443769540) (lf 109956934828104) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523735143) (lf 891820483057057800) (lf 8523735143) (lf 8523735143))) (node (node (lf 95118293049477) (lf 85765396856843) (lf 127556637884486) (lf 95118293049477)) (node (lf 97318390292645) (lf 8043699245025388494892) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 134703462531080) (lf 14966972619) (lf 14966972619)) (node (lf 141303956299961) (lf 8191102043237306908684) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 46732801187861) (lf 123151745204235) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 126450683002932) (lf 12550824099) (lf 12550824099)) (node (lf 120410684874907) (lf 118759067967536) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 8191246162823429537812) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 136347495596043) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 1116994970222854202) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 936831191234035720) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 1044949473094664218) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3285391) (lf 127555698245674) (lf 1597587)) (node (lf 11544076450) (lf 1116978477548601372) (lf 11544076450) (lf 11544076450)) (node (lf 14698537163) (lf 9150593976835685220424) (lf 14698537163) (lf 14698537163)) (node (lf 24696963120) (lf 122060286967816) (lf 24696963120) (lf 24696963120))) (node (node (lf 81605370723245044590002182) (lf 94561490010123) (lf 127557845893182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486540) (lf 112155286749236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573325) (lf 792710508485935116) (lf 123709085573325) (lf 123709085573325)) (node (lf 3113082) (lf 1044931879968833548) (lf 3113082) (lf 3113082))) (node (node (lf 12416376981) (lf 1144016568994218042) (lf 12416376981) (lf 12416376981)) (node (lf 34638576050203) (lf 1008908577555300406) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001951) (lf 118760007491646) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227925) (lf 828753600967917590) (lf 3227925) (lf 3227925))) (node (node (lf 2214846491) (lf 1144034161180262490) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1144016568389894202) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 882793492458504200) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 972891879459389472) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 7453340386469849055280) (lf 13221666949)) (node (lf 126455515504774) (lf 1144008871808237612) (lf 126455515504774) (lf 126455515504774)) (node (lf 112713566560397) (lf 139646433149012) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 972858892767887372) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 4295393287) (lf 1044949476315889738) (lf 1187857)) (node (lf 12819243183) (lf 1144016568389681204) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 134704671178778) (lf 5839151123) (lf 5839151123)) (node (lf 14093884496544902398014) (lf 8191264172823892541452) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50029859676187) (lf 136348502523968) (lf 50029859676187) (lf 50029859676187)) (node (lf 855787295844155546) (lf 981894675969933366) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1008928926708908190) (lf 134705074339934) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490077) (lf 8191291199919214952470) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 774704902110019612) (lf 12819095707) (lf 12819095707)) (node (lf 112163609419908) (lf 1117002666804314176) (lf 112163609419908) (lf 112163609419908)) (node (lf 131407143297191) (lf 882796790993436680) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391821) (lf 972874287541518372) (lf 3391821) (lf 3391821)))) (node (node (node (lf 352267) (lf 3359103) (lf 1071984266475061296) (lf 352267)) (node (lf 11611234467) (lf 94563637657644) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 9150621011627589025888) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 7010456379322219577356) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 126450682724363) (lf 14027202705) (lf 14027202705)) (node (lf 401453) (lf 1117002666804314164) (lf 401453) (lf 401453)) (node (lf 15101272265) (lf 101166210834470) (lf 15101272265) (lf 15101272265)) (node (lf 17249018081) (lf 7305658332095684329492) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043492070650799079562) (lf 1144024265844047944) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216705591) (lf 126450683002934) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345490649) (lf 909804095508938760) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195179) (lf 7453250302382673575962) (lf 3195179) (lf 3195179))) (node (node (lf 15100813471) (lf 1116978477548339228) (lf 15100813471) (lf 15100813471)) (node (lf 1646665) (lf 1008926169741606976) (lf 1646665) (lf 1646665)) (node (lf 16040960203) (lf 127555160375304) (lf 16040960203) (lf 16040960203)) (node (lf 3359063) (lf 127557845680164) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 7674728331454972461094) (lf 1138821)) (node (lf 15235080355) (lf 1144000075715313692) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874766045382) (lf 1117002666804412488) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8523735087) (lf 999906875724562440) (lf 8523735087) (lf 8523735087))) (node (node (lf 6346382602072256233604) (lf 85766202163211) (lf 127557308973136) (lf 6346382602072256233604)) (node (lf 130303739125925) (lf 1035922479140995116) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040845519) (lf 16443441160) (lf 16040845519) (lf 16040845519)) (node (lf 141303956185305) (lf 7305676342096147333132) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537312403) (lf 139646432886795) (lf 10537312403) (lf 10537312403)) (node (lf 169328347856916) (lf 1035947767908483124) (lf 169328347856916) (lf 169328347856916)) (node (lf 990912328639266970) (lf 107764488560708) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244301) (lf 1044949472692011028) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230797) (lf 119852807929867) (lf 121506572230797) (lf 121506572230797)) (node (lf 5570617411) (lf 8043681238323460374586) (lf 5570617411) (lf 5570617411)) (node (lf 15504007363) (lf 720660604922314760) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 7674593220167616217120) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 7674755355251759988778) (lf 1409359877)) (node (lf 11544076420) (lf 9372062967922403770396) (lf 11544076420) (lf 11544076420)) (node (lf 44535388921925) (lf 9372062992111659581512) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007735) (lf 5682263784414951669772) (lf 1007735) (lf 1007735))) (node (node (lf 1433745) (lf 94562295316491) (lf 972891881875308612) (lf 1433745)) (node (lf 3288719403) (lf 123151745204276) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 1071933685383413772) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105533) (lf 936849886958714892) (lf 2105533) (lf 2105533))) (node (node (lf 14564139159) (lf 112159246352448) (lf 14564139159) (lf 14564139159)) (node (lf 11585104751532957843482) (lf 109955995140150) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364451407) (lf 134705745264708) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 972874286601994262) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 1117015861950873696) (lf 2080595991) (lf 2080595991)) (node (lf 5167980613) (lf 9371927876426256826426) (lf 5167980613) (lf 5167980613)) (node (lf 128108608643271) (lf 118757993480200) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162439) (lf 6494001601647080685604) (lf 3162439) (lf 3162439)))) (node (node (node (lf 188423) (lf 3473785) (lf 8191237171017337569328) (lf 188423)) (node (lf 3288653833) (lf 94563637575724) (lf 3288653833) (lf 3288653833)) (node (lf 130306155323589) (lf 1117015860944044116) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023635) (lf 6272568601973985820684) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 109955995041799) (lf 1044957173300052048) (lf 5435957261)) (node (lf 16040452267) (lf 5771886644) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 101165808181280) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304358756543) (lf 8191291194421656813580) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 85232590957989897477251082) (lf 139646432968715) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685107357) (lf 1144024264971190326) (lf 12685107357) (lf 12685107357)) (node (lf 1144036915530023070) (lf 130856380227694) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211553) (lf 6272613645666841002010) (lf 3211553) (lf 3211553))) (node (node (lf 14966841503) (lf 9150359765465805717532) (lf 14966841503) (lf 14966841503)) (node (lf 98530627489893313900199942) (lf 981896874993221696) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8781695141208057757862) (lf 999890383049900040) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539277) (lf 891813892295540772) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1400971) (lf 3473791) (lf 118760007991358) (lf 1400971)) (node (lf 6862972516324592599178) (lf 1035922479140831276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 134701583917098) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 972862191302819852) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 136348770959412) (lf 1812111379) (lf 1812111379)) (node (lf 97318457409680) (lf 1008918473160097844) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794139) (lf 1103496269055787046) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 972874286467776532) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 981896874993221643) (lf 1286173) (lf 1286173)) (node (lf 140200551866527) (lf 1144034160575987766) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709890961617) (lf 720657306387382280) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391789) (lf 8781415875692177211418) (lf 3391789) (lf 3391789))) (node (node (lf 15100813457) (lf 85767544553500) (lf 15100813457) (lf 15100813457)) (node (lf 44535120437257) (lf 1117015860944044096) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040878251) (lf 111063023042568) (lf 16040878251) (lf 16040878251)) (node (lf 3359067) (lf 828759099599880230) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3506533) (lf 972886382303821862) (lf 1138823)) (node (lf 1351717) (lf 8043681221830785957916) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 1035937872303800392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 118760543928328) (lf 16040911023) (lf 16040911023))) (node (node (lf 139275) (lf 85767544340491) (lf 130856380727406) (lf 139275)) (node (lf 130304007577765) (lf 9150566939844758159404) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 134706147213320) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445854497302812360920) (lf 8191120057635816423436) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 47830836371475) (lf 900822189384204346) (lf 47830836371475) (lf 47830836371475)) (node (lf 30239992635415) (lf 1117015860944044084) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853149) (lf 114361558327376) (lf 14832853149) (lf 14832853149)) (node (lf 3162383) (lf 8191048005539336503318) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 136348502523990) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624713411) (lf 9371846811632964010042) (lf 13624713411) (lf 13624713411)) (node (lf 6644342821) (lf 118757590777864) (lf 6644342821) (lf 6644342821)) (node (lf 3162431) (lf 1044931881311010848) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2483134469) (lf 3506545) (lf 882806693846089776) (lf 2483134469)) (node (lf 6912663591) (lf 900814488306352172) (lf 6912663591) (lf 6912663591)) (node (lf 1495239061920104516) (lf 1008918473160179788) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1007715) (lf 6272559594774731063308) (lf 1007715) (lf 1007715))) (node (node (lf 1695883) (lf 981879282806915083) (lf 1044957172494745668) (lf 1695883)) (node (lf 3154468903) (lf 102258876825652) (lf 3154468903) (lf 3154468903)) (node (lf 941365585509941392) (lf 134705744871444) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1941725) (lf 7453340366678639755276) (lf 1941725) (lf 1941725))) (node (node (lf 14564139169) (lf 9060401216) (lf 14564139169) (lf 14564139169)) (node (lf 103916399648923) (lf 119852807749686) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025195727) (lf 134705745281094) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195163) (lf 936849887629803542) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 1117019159478976519) (lf 6375596055) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 9371981919621785370682) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 101166075904008) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 972868789983297572) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 3219847) (lf 8781541988576371720240) (lf 1368199)) (node (lf 162730942431240) (lf 1144008871808253996) (lf 162730942431240) (lf 162730942431240)) (node (lf 121509793800333) (lf 1144050653250650196) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 7453160222693544607756) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 9060384820) (lf 1071984269562069086) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 136347495432244) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 186922681532436) (lf 792723702625468452) (lf 186922681532436) (lf 186922681532436)) (node (lf 140203773386943) (lf 1044957168736649228) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120407194837147) (lf 109960223178824) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244535) (lf 1144026463994478646) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556818464) (lf 666609712007053320) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211559) (lf 6272640667264605274138) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293661) (lf 85766202359836) (lf 53330676293661) (lf 53330676293661)) (node (lf 113812943986883) (lf 5772050496) (lf 113812943986883) (lf 113812943986883)) (node (lf 136904835915977) (lf 909820588183601160) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260753) (lf 1071957877390688292) (lf 3260753) (lf 3260753)))) (node (node (node (lf 80999653353768227677749252) (lf 9060139019) (lf 909834889216999492) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 900814489111822380) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 134700912082952) (lf 6375989319) (lf 6375989319)) (node (lf 17114783975) (lf 6493974566855176880140) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 9060220982) (lf 12013707411) (lf 12013707411)) (node (lf 11879694480) (lf 5772050484) (lf 11879694480) (lf 11879694480)) (node (lf 12765696389844702937114) (lf 1103512761730449446) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3350935) (lf 936849887495585812) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 1144026463994478603) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019321196232862) (lf 1144040757645852726) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 141302345441441) (lf 891794094777597960) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522861) (lf 936849887898239002) (lf 3522861) (lf 3522861))) (node (node (lf 2885984291) (lf 1116978477548355612) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147973) (lf 1144050653250650176) (lf 128106595147973) (lf 128106595147973)) (node (lf 130857723248810) (lf 15570763784) (lf 130857723248810) (lf 130857723248810)) (node (lf 3490139) (lf 855785095410728998) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155659) (lf 3342687) (lf 118759605190694) (lf 155659)) (node (lf 3422904355) (lf 8043618171436002656284) (lf 3422904355) (lf 3422904355)) (node (lf 128107132035269) (lf 8486421118188385828936) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941677) (lf 118760006991880) (lf 1941677) (lf 1941677))) (node (node (lf 95118293082253) (lf 126452897726475) (lf 936857586492899398) (lf 95118293082253)) (node (lf 1351106279510458380) (lf 9371846803936382615596) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966989007) (lf 134701985955848) (lf 14966989007) (lf 14966989007)) (node (lf 3080313) (lf 828753600296828940) (lf 3080313) (lf 3080313))) (node (node (lf 12013756563) (lf 5771804683) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 139646433132596) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066955) (lf 1103496269726875696) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 1044942875622146068) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397517) (lf 123151745449995) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028256) (lf 981886979388473402) (lf 175926223028256) (lf 175926223028256)) (node (lf 9445746397716005126304) (lf 101165136265224) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506485) (lf 8781559990880253329434) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3457383) (lf 999917875672891430) (lf 1335435)) (node (lf 434213) (lf 9150503880653881835548) (lf 434213) (lf 434213)) (node (lf 13893214411) (lf 9150566955237920948296) (lf 13893214411) (lf 13893214411)) (node (lf 1144045712428351662) (lf 118761215098888) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 253963) (lf 1035913683047514123) (lf 972886383914434622) (lf 253963)) (node (lf 6936768500368374268044) (lf 102258474139700) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223377) (lf 1103473177566429196) (lf 6510223377) (lf 6510223377)) (node (lf 1040507) (lf 7674638245168773726220) (lf 1040507) (lf 1040507))) (node (node (lf 84023517546408279781031942) (lf 981886979388424203) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2031801) (lf 102258876825654) (lf 2031801) (lf 2031801)) (node (lf 53332690034775) (lf 16443572408) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 1044923084546768918) (lf 3326223) (lf 3326223))) (node (node (lf 8117414155484147122316) (lf 1035947767908483083) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235342531) (lf 981886979388637242) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 792721498568917000) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 7674701306558673305632) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3473779) (lf 127555698294832) (lf 11074117765)) (node (lf 95668720124038) (lf 1008900880973856812) (lf 95668720124038) (lf 95668720124038)) (node (lf 121510062301387) (lf 9150621000632472748108) (lf 121510062301387) (lf 121510062301387)) (node (lf 679987) (lf 7305577262904345001996) (lf 679987) (lf 679987))) (node (node (lf 1695903) (lf 1144008871808172043) (lf 127557845958726) (lf 1695903)) (node (lf 7449600047) (lf 1008908577555300404) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 134702523695130) (lf 5839167571) (lf 5839167571)) (node (lf 69826438225983) (lf 1044943974596919308) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118759605141654) (lf 123151745286155) (lf 118759605141654) (lf 118759605141654)) (node (lf 102816351084699) (lf 918844280247222326) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699612367) (lf 134705745363024) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391773) (lf 8191237156723686408214) (lf 3391773) (lf 3391773))) (node (node (lf 12819112095) (lf 1144050654123114616) (lf 12819112095) (lf 12819112095)) (node (lf 918844288368394372) (lf 981894675969933376) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 127008828350631) (lf 792724797103849480) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244363) (lf 7231916400593078714404) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1138699) (lf 3473789) (lf 8781587024572645507120) (lf 1138699)) (node (lf 102816082665643) (lf 9371783753541599313964) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898132620) (lf 1144040757645852758) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147495) (lf 6272586616372495335436) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 123151745187847) (lf 14026940557) (lf 14026940557)) (node (lf 401455) (lf 981894675969933364) (lf 401455) (lf 401455)) (node (lf 12618104422856248672326) (lf 134705745002532) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1148553160883421374) (lf 7674566191972782178324) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 120409073901723) (lf 1035937874518523976) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956087) (lf 136347495596086) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025212113) (lf 792710503452475400) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457321) (lf 7010528444612839030810) (lf 3457321) (lf 3457321))) (node (node (lf 10625756967207516225552) (lf 981870486713958428) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1035937878814244998) (lf 139646433132608) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136355080093896) (lf 909823886718533640) (lf 136355080093896) (lf 136355080093896)) (node (lf 3473749) (lf 972891879727824932) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548883) (lf 3490145) (lf 972881984257245222) (lf 548883)) (node (lf 15235063971) (lf 900805692213428252) (lf 15235063971) (lf 15235063971)) (node (lf 972891882211819716) (lf 981894675970031688) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7449927759) (lf 909834881834975240) (lf 7449927759) (lf 7449927759))) (node (node (lf 112710479093893) (lf 85765531074567) (lf 936859785516154954) (lf 112710479093893)) (node (lf 97318390292621) (lf 8265060173910305767468) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 108859906113544) (lf 16040714443) (lf 16040714443)) (node (lf 136905775456473) (lf 1044926382410612748) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 46732801122309) (lf 136348502523958) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824083) (lf 136347495612468) (lf 12550824083) (lf 12550824083)) (node (lf 999920078253867210) (lf 134705745100848) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326217) (lf 7674755343157132083220) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186389) (lf 139647037456468) (lf 103914386186389) (lf 103914386186389)) (node (lf 4765294659) (lf 7527172404258653405242) (lf 4765294659) (lf 4765294659)) (node (lf 843875) (lf 118757322309640) (lf 843875) (lf 843875)) (node (lf 3424567) (lf 8781650062872800903194) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3309935) (lf 7453340383171314171946) (lf 1597603)) (node (lf 94569074278532) (lf 1144000075715493916) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698504387) (lf 9371954905720602493000) (lf 14698504387) (lf 14698504387)) (node (lf 202317522141232) (lf 15571025928) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1187979) (lf 94561624227851) (lf 972886384317087812) (lf 1187979)) (node (lf 8707709974640019669132) (lf 5637586996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573321) (lf 882782501033508876) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105589) (lf 855785093665898508) (lf 2105589) (lf 2105589))) (node (node (lf 14563860629) (lf 1144016568389681163) (lf 14563860629) (lf 14563860629)) (node (lf 32439015923739) (lf 1035930175722176566) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701903) (lf 1103496271069052996) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162391) (lf 828759098526138390) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 1144034160575987723) (lf 2214846487) (lf 2214846487)) (node (lf 46734143692867) (lf 1116994970223034426) (lf 46734143692867) (lf 46734143692867)) (node (lf 13208400242012121219110) (lf 891800691847462920) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3547567) (lf 1044949473497317408) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 972881984928333872) (lf 13221798021)) (node (lf 1035923583015338118) (lf 837764092583657516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849485) (lf 1035947767908483156) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007251) (lf 8191020978444014092300) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 9060220980) (lf 999917878491463760) (lf 1140957193)) (node (lf 16040468655) (lf 109955995140148) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 134705744920602) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544365527102) (lf 1044946173620207628) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50031738724379) (lf 136347495432203) (lf 50031738724379) (lf 50031738724379)) (node (lf 846779546229620890) (lf 1008916274136809526) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1144037465621479582) (lf 16443572440) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3522845) (lf 1044949472826228758) (lf 3522845) (lf 3522845))) (node (node (lf 14966579355) (lf 7379472334386467536924) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 1144024264971190336) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 891803990382395400) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440973) (lf 8191147092427720228900) (lf 3440973) (lf 3440973)))) (node (node (node (lf 614411) (lf 3383707) (lf 882809992917844030) (lf 614411)) (node (lf 12550774955) (lf 94563771875372) (lf 12550774955) (lf 12550774955)) (node (lf 5436465227) (lf 9371981940512506298464) (lf 5436465227) (lf 5436465227)) (node (lf 8523800663) (lf 7305604284502109274124) (lf 8523800663) (lf 8523800663))) (node (node (lf 936845490254913676) (lf 136347495333895) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 4362477613) (lf 1144024264971190324) (lf 4362477613) (lf 4362477613)) (node (lf 16711950553) (lf 1103489671985922086) (lf 16711950553) (lf 16711950553)) (node (lf 141304291852512) (lf 7674593213570546450452) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 8043618172539944263818) (lf 112159246417996) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96114251527134608856825886) (lf 136347495612470) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025179297) (lf 118756651139080) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244331) (lf 7674611231267590848538) (lf 3244331) (lf 3244331))) (node (node (lf 10805813393) (lf 1144000075715215388) (lf 10805813393) (lf 10805813393)) (node (lf 44535120453701) (lf 1035947767908483136) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960171) (lf 104465953177608) (lf 16040960171) (lf 16040960171)) (node (lf 3408215) (lf 1044957170347261988) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 972885282792177702) (lf 1204357)) (node (lf 12013887651) (lf 7527172387765978988572) (lf 12013887651) (lf 12013887651)) (node (lf 1044953874766045380) (lf 1144024264971288648) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 13503584176538181550126) (lf 127556502716424) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7526974222789667537028) (lf 900805692213133323) (lf 1071971072872398928) (lf 7526974222789667537028)) (node (lf 130303739125901) (lf 1116987273641623596) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 14496522248) (lf 1712209) (lf 1712209)) (node (lf 141303956185273) (lf 7453250294686092181516) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312389) (lf 102263641604154) (lf 10537312389) (lf 10537312389)) (node (lf 1387137825643986964) (lf 1117012562409111604) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999919527894007962) (lf 134703463465030) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260685) (lf 999917874464931860) (lf 3260685) (lf 3260685))) (node (node (lf 88521223348365) (lf 123154362794070) (lf 88521223348365) (lf 88521223348365)) (node (lf 6644359235) (lf 8265042167208377647162) (lf 6644359235) (lf 6644359235)) (node (lf 15504007331) (lf 101165404733448) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 1044926383752790048) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483101701) (lf 3441009) (lf 972891880130478122) (lf 2483101701)) (node (lf 1368103) (lf 94561624293420) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1035940071327039564) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 5903624713299868942348) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 918828887084204043) (lf 1044949475913236548) (lf 1695889)) (node (lf 3288719399) (lf 126450682740788) (lf 3288719399) (lf 3288719399)) (node (lf 123709085524113) (lf 1103473178103300116) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007277) (lf 118759604977676) (lf 2007277) (lf 2007277))) (node (node (lf 12416458901) (lf 112155286831115) (lf 12416458901) (lf 12416458901)) (node (lf 11585104749883086422042) (lf 112155286831158) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105784551419033653416149022) (lf 1103512763743715396) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293463) (lf 8191147084731138834454) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 1117015860944044043) (lf 4228112411) (lf 4228112411)) (node (lf 5704851525) (lf 9150593969139103825978) (lf 5704851525) (lf 5704851525)) (node (lf 128108608643239) (lf 999887084514967560) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211591) (lf 828753601907441700) (lf 3211591) (lf 3211591)))) (node (node (node (lf 319495) (lf 3506553) (lf 1044942877501194288) (lf 319495)) (node (lf 3288637449) (lf 94563771793452) (lf 3288637449) (lf 3288637449)) (node (lf 114912724033677) (lf 1144037459110920276) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 828744804203675660) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 109960223064116) (lf 1071984268622544976) (lf 2214731785)) (node (lf 12819226791) (lf 119852807749684) (lf 12819226791) (lf 12819226791)) (node (lf 186922681647172) (lf 1103489671583268896) (lf 186922681647172) (lf 186922681647172)) (node (lf 140204310388959) (lf 8781587004781436207116) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85232590957989897410068490) (lf 918844284206678088) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 112155823800374) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 134705745477726) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 7453205266386399789082) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 9371720694350722990108) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 1008918473160097856) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 127554489204744) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178833) (lf 936849888569327652) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1663115) (lf 3506559) (lf 999903583229689918) (lf 1663115)) (node (lf 1417261) (lf 1116987273641459756) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 16443179131) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 8191048000041778364428) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 139647037456436) (lf 1812127763) (lf 1812127763)) (node (lf 11879694508) (lf 1035940071326974004) (lf 11879694508) (lf 11879694508)) (node (lf 52232909840411) (lf 118758396878886) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 8191147083631627206676) (lf 3260675) (lf 3260675))) (node (node (lf 18143888236565) (lf 1008918473160097803) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844126878) (lf 1117015860944044086) (lf 105015844126878) (lf 105015844126878)) (node (lf 123709890896033) (lf 747678904554258440) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440941) (lf 7453277323980437848090) (lf 3440941) (lf 3440941))) (node (node (lf 1008894837821505680) (lf 85767678771228) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1477224663142154248) (lf 1144037459110920256) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16040681643) (lf 114361557975048) (lf 16040681643) (lf 16040681643)) (node (lf 3391835) (lf 7305703377987562766374) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3539301) (lf 1044943976341749798) (lf 1204359)) (node (lf 303139) (lf 8265042150715703230492) (lf 303139) (lf 303139)) (node (lf 12175202411205714526218) (lf 1117002666804428872) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17114718415) (lf 999907975236206600) (lf 17114718415) (lf 17114718415))) (node (node (lf 253969) (lf 85770967367708) (lf 130857454469230) (lf 253969)) (node (lf 103915728511117) (lf 9371927868729675431980) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448841) (lf 1103463281961631756) (lf 5436448841) (lf 5436448841)) (node (lf 9445854497302812360888) (lf 1044928581433901068) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 47832447049751) (lf 918836583665713163) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307581975) (lf 1144037459110920244) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305037) (lf 16443441336) (lf 15101305037) (lf 15101305037)) (node (lf 3211535) (lf 7010483406417541988374) (lf 3211535) (lf 3211535))) (node (node (lf 6936696433977169445004) (lf 136347495612427) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161584323) (lf 918836584202731578) (lf 14161584323) (lf 14161584323)) (node (lf 23891558468) (lf 127553683800072) (lf 23891558468) (lf 23891558468)) (node (lf 3277119) (lf 882806692772347936) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630618117) (lf 3539313) (lf 891813893100847152) (lf 4630618117)) (node (lf 30239724199971) (lf 918828887084269612) (lf 30239724199971) (lf 30239724199971)) (node (lf 12248998395249496195084) (lf 1117004865827684428) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1007699) (lf 6493920523659648335884) (lf 1007699) (lf 1007699))) (node (node (lf 1302663) (lf 1008900880973791243) (lf 1071984267817238596) (lf 1302663)) (node (lf 4228243499) (lf 900822184887795764) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 101165137092630) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1941693) (lf 7674701295563557027852) (lf 1941693) (lf 1941693))) (node (node (lf 101165808402580) (lf 5771886603) (lf 101165808402580) (lf 101165808402580)) (node (lf 103916399583387) (lf 123151745286198) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202833862875) (lf 127556637384774) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244315) (lf 999900282413105174) (lf 3244315) (lf 3244315))) (node (node (lf 6375858207) (lf 1117019159478976523) (lf 6375858207) (lf 6375858207)) (node (lf 112713432342723) (lf 9372062984415078187066) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805324288199) (lf 909817289648668680) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342663) (lf 8191102056431446442020) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 3375485) (lf 7674755358550294872112) (lf 1630343)) (node (lf 1400875) (lf 837764092986343468) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1035947767908483158) (lf 130305886822541) (lf 130305886822541)) (node (lf 1108019663920054450) (lf 8191029985643268849676) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5436088337) (lf 5637570571) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 139646432968756) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 134702523777060) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153061708850118878) (lf 8781650055176219508748) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 102814874558611) (lf 981894675969933319) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244527) (lf 5772050486) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457250336) (lf 693631310173929480) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227943) (lf 828753601236353050) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293649) (lf 900805692213329948) (lf 53330676293649) (lf 53330676293649)) (node (lf 127007083520195) (lf 119852807913536) (lf 127007083520195) (lf 127007083520195)) (node (lf 136355080093896) (lf 101166881308680) (lf 136355080093896) (lf 136355080093896)) (node (lf 3342673) (lf 7674728330355460833316) (lf 3342673) (lf 3342673)))) (node (node (node (lf 81000833945388945089052676) (lf 9060220939) (lf 936856486981271620) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 8043681230626878980140) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 134701180551176) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 7674566187574735667212) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 4295409675) (lf 14161191059) (lf 14161191059)) (node (lf 11879678096) (lf 119852807913524) (lf 11879678096) (lf 11879678096)) (node (lf 12765696388194831515674) (lf 909820591472197674) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3449251) (lf 7305793440084505690132) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888305635340) (lf 9060401236) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 139650795946142) (lf 1144050653250650166) (lf 139650795946142) (lf 139650795946142)) (node (lf 141302345375905) (lf 936830091722391560) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375413) (lf 7674701303260138422298) (lf 3375413) (lf 3375413))) (node (node (lf 6644080675) (lf 1144000075715231772) (lf 6644080675) (lf 6644080675)) (node (lf 119311039013063) (lf 918844280784126024) (lf 119311039013063) (lf 119311039013063)) (node (lf 130857723052202) (lf 130854232637448) (lf 130857723052202) (lf 130857723052202)) (node (lf 3162463) (lf 882806693175001126) (lf 3162463) (lf 3162463)))))))
set_option maxRecDepth 524288 in
private def p35081 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cea11ac2350485498e03480d304fe00f403e424780ba00ac123526181e6048292fc2af24bb039417e525b805a0f2a92cc073039e493a8d3c05d234d495e0e280caa4ab08241184723816602dc2aa40ad8e4602b2929c4ed0b15494607684850195493e076924d890e032a925c02b004204a28e7d1cf010128064f883671401492616782fca48f0e0c0f0524580da476a921c7b50e0d1bf6029806f0dfa48a241fc83f0f5e1eb41c552418e7a1eda91fc05d0802170c1f4523d886612f291dc3930845470e07687b88f8b21743e247b980ea0b240654721815a470c091471d815a1c74390885b10961c1c3dc8065000a0f5291cc0e5246f017416580caa46b0fd42545231836e01ac918523381920be2918c0f7063e476a126c05d049948be0198080a45b02dc17e522988de014c1c99228a457014c914c3f307ad489e2bd84c08e4f1c9c056522580a6048a911c70b0fb5488638e80aca43b4874056484390c6210c324521f87fe130290ec7230f3f20b43cf51b3815a46cc0f3521b84ee0bd290cc7330e7d46e600880ad23721bca3b8c8050ee1485e06484c08f67212c3d9521584160ab23dfc7a10f7d473e8e780aca427011c908c293241f082c115471f8e3e02b2395c03500a6035c0bb80650e560442906d1f50715482e07282f4a413014c067807d00ca481e3858714a40b132c29384faa3db01748f651fd818a47f2130c06d04c1480e175838aa4030d841c251ff90e21e4e4318792a3fb02cc17e51fb8fbe1e8438d43e380be12141cd83e28e331dc44028718a3f3039414d82f4a3ef0b2c17e51d380e2039414d91d2a3eb21443d351f38596091a341c68323e31ab4427886310c147be3c2876790761d9a381c7030fd147b616591a6a3d7199434151e990e21fde43187f6a3cf100425e518585e20e123c8d1850f21214642988508e4b1c9405647e390c61f8a8f2c305062946361c2918d0f211b36337852b0d99478e1828312a3370c1c1b6833290db21bc436919a8e571cac42e8708a3c31224065476d84c602b48dc876c8ed7216c3b551df840216b4121475f90961d7a8eec7570e17212c38551db80aa02b48e18126a3b321bc3c8471390ba1c4a883c6490d5a441c42051d78e0a1b328ead0f110291d8e32487631029474e0238094a3a321743b651cf8e3a216c38846fd8f7e02b437e8726a39b1c8405651cb90961ee28e4c39309c20f6a8e3c077238b120c06551c1a38202b2399c84b0e65470e399884b0e414706391914d02411cbe42d872ea35702b48d58706a37f0b5c8dec05d048d1d064168740a37706d4090473d90ba1cf23dac85b0f6946e642e871ea36f1d4c0f151b581ba078405691b3a3561d4a0b7c07302dd1d8605982f48e6b1cd44168760a3631cbc42d8706a35f1d548d6c85d0e551d8e43788408df71bec3b142358ec602b437d8724845b08b400c823482e701cc0808172a357216c38e51a980ba0b5c8d3c209048d20e631687018e0220e2879d0f30d01469602f839b07cd468e00d802f04554686365870590da1c1442fc85f0d5943d6039817286f7199487a437986f603141bc5175a2ea1e428cfc213042a197a381c70310ad4676044846aa33719948bc5199909e1e0643187808dff214437f87a70709465e16f8384a32b131c26c51938ce60f4c273517b8192154a2afc6ad0abe45ec4305191901e1c0c3d58386a31f083c018518d8e0a1e8a8c5c4c7101a46263f284d8a30f19c436651858e0a1e8c1c351838f461e2e437878aa3030bc4889517f8ab645f63f1917b90c6202a8bcc6a70d991e0e3c183870dfe1e9a8bbc86d22eb21bc3bf5173862a450635691410f05211642286488fcb214c3f251718cf21b828b7c7fd10221e623fac86f0fe945b632487f910a621128b5c4e70fc21fb643787eca2d3214c3c151678a4602240f981a4a2cb0b4c13a51638c0a146c2158460a2c31a042ad84c390a2214c40644b9897202dc261515f8dd21a7a8aec67106ce0c8a8adc4c709ad456600b802d0789455e106820b069d445e1d191168d4b1bb4352515586a60d3a8a9c0b3016e15323cec85b0f39454602f83e2a29f1eec8a6c82d0e69452e2da85bf0cbd45260e98128a28f02f40618030a28b16948a1c6ad103245064298864841f0834107865ea27f017c24583e2a27b19e42a5513b80be1a7433d83eaa2731254065513781fe134a89ac51f08cd44ce243913183921532351c67b0d4544be0168118a25b14a42af47ff90b61ffa895c51f08d544a633086790d41449e2b99125890e1302891c2fd224303140fb511f81d20bf288ec4a90f6a216c3eb511b8cf219f42ef5119859e189a88bc077091610c22bfc57f0aee1b0a88ac5710ace1b0a2a7c077073a44522a5c54f018e152a88ac445090610c2889c6ad070a218443187a4a2231824327910f8a460d5c361510d8a461b0a885c4f922131ab43fa910790de217a882c21104e9440e34185a12203213c40bc863102d43fe14190fd8d5a1de441d8866a1f7023c35a86b30d6212d40f9846b009a06a287cc0ff0212068a87bc4af096e032a87ac6830d9643ce42690f190de21b2877c6690d0943b6084816ca1d7196432a85d70ba20b6412350e98cd61a12873c2ef0c654396355830706ba0cc2127c21105a2093a871c6a90a4e132c27c50e185de0a0a86fc23d04b1) (ReplayFast.packedGroup 6 0x4cd49a893598fa21fea9abd3510a3625e29aac305066d4d4e9a793510c0a25e29a8c06f00d24d1a9a7c7d50efa01a40368607269b23049a5c22505114d263558682a68f128422053458db60d2a9a1c06b00d24cfa9a0c06b00d20d54453933f83ba05fa99ed205266e1fe299dc7e526730ee426b533790a21a1299ac4c909fd4cce037847b0f854cc603880e301954cbe28d8514a65b0e6c1fd91508ea316bc4138750a657012404b5329865a0dc2993c04b046149360e480eb2499453e02a84e110d6453c093532582fa01f2991c5930bf54c860698439007e020298fc0d3087200fc8cd531d80720fc41eb9243a486019298dc3f120a54c6676885ad1d854c5e28c851f02da005c04b5315839604040b553138c1211a2988c50921d9162627685838b121acc2c152d380fa4b4c0f1530f83760c7c090530d81aa00fc21d8080a61705ac0b781090a1d49d62cd9274a61313d42a65307890e154a1d3c3a7074a197a982c57b09714c0e16692faa60348c41e25291890a0f92150c2a125214bfe1ab82aea5fb132427c52fb81da0bf297cc3fd07c94bde0bc81e0a5eb11cc3e1528180b60744065484580964a0442252f380660fd421d806525e3481c03f52ef8c0a18028c1d18307094bb630f86dea36f1cbc8db52eb86ae069a974c2cf05f1495e02d9256a5cf03b425e52e5819212ea971c1d506ed4b8619682bf0e761dac970800d04c94b8619681b702a14b7e16682fca5bb0b340ea924ea273075489c52db8c4e4b662c98600a5af0e3c1ea40f981f204a293cc1d100b649e296ac1e300fe4b4e3898754a5a348c41e452a1892a4a82967c49107d544e616d9138a59b12441f452cb8e5a1c52964c5930bad4b1e2489150a5431b7495047198066033c38c52c5860a0cc2961c43b00fd4b0605a80b306ed4afe0178230a57b12148a852bb86261e043d28384a5730ff48a852b78b760faa95ac73504854ace8a686f6a5631a6c2f452af854a0a8c36152ad8b4e179a955c30706664aa68ec885ea54f0e6c8a852a589c2049a951c7c3236d4a8616d8626a53f15ac260529d82ea046294bd29706ed4a6e1cd83eaa5330ca40a84233841e08ca94bc2db0dbd4a561c783d6a52712141f5529188b60262947c60705510aae3d686ac854f0aac35f82a6a51b0e6c1fe83c8a5171f5c25452898c0a1b0a943c6dd05b60dfa942d1430b454a0e2ab84f2a50300ac08c527f86520dda93ec0e708ae0262930c39b079149463b88262a477181c156471980fa1c6413152358d5a1eb41c3523187420e7c32f522f808e0a9422f8098a45706e43e1522585b61b4c1bf51298dd244a2910c7050d91482643091df901e156a8ebc0eb0975473e3e98860a3931a6c2f3512f803644ba8cdc069239d461e35391d68dfb11dc37e514981b648d289dc06f2475448e161923090df01648ef486b88f24722395c0f50e5521a6034920890cf198489d486581d2448a431c1af24c1217602f925090b706bc912485388e248aa425c069245d2126355919a908b012c115437b8d4e0dea41dc6a7230d20c602d914880cb014c03244fd8d5213f227cc6a909f105460358150810301a4040426380da098a0a9c06b02a5055e035815687af01641eb407d80d201f220fc06f083d0f5602c83d487b701641ed43d980b20f620aac06b02a9090e02b8242824f0154093412380aa048a092c0550249048602a8120883b01bc20e442180de108203fc06900fd20be250843c84cb01b4132442380de108a364c6a70d910cc6355833089ff1aa427f44fb8d5213ea19bc6ab066d0cd6355833486671aac19946cb8d4e1b2a367c6a70d9d20b64298844904b214c41247f190a61fc23c7c8530f1d206642988189023218c42447cd90c61f323bac8630ee91d1e43187468deb212c37a472d90961cb23e1c85b24411bc642d86f08f5f216c3e141c18f5e07023d6c7af0f591e6e3d7879a8f131ebc3c4477d8f5e1df23b4c7af0ed11d3e3d7874e901f204440747fd90221ff23f9c8110fe51fa640887e88fa720443e9474d90221d32413c83b104d1f4641d87d08f8320ec3e0481b9076206a37cc86f0df1208643788208f431e8441848078f42201a3efc7a10fbd2016402882e900720b44014759905a1d62379c85d0de51ec642e87b08d5b21ac356486190d21ab2424c8610d59211e43386ac908321943564649909219223a8c8470c911be6420864883831d440e040118df2004237bc6f700211bd637a80108de71bcc00846f18de200428ddc0f700aa46ea93bc1ad24ed48fe242923ea3e701748f952058d524812366c6a70d99459603a9164a2bf19848af46a58cc21a92351c6610d45449e0759126886301dc218409980e20262125c05d0495092602e824884eb01d413a510580ea441234ec6610d390f9602f83e48253016c094409780e2025a04ac0710129026e038809a8d3f198434f46a18cc21a82876c07321d905b6039816c82d701cc0b5417180e605c21f3c05f07cd0fa602f83e8a27f0e8c89f424f80ba093a93dc6eb0d8549e616d91e0a4ef01ac07a817702a149d62cc8030a4e7115c25e52718f0a1de641d877883431934300419f83421b040cf526f8c121182899c5732265487690e837087d7017c1f5526d8ade49ae0e48552a4d30d4c1a6526781d612f23e4c7a10f914996388873b90b6)) (q (ReplayFast.packedGroup 6 0x502aa0ec30522e5506e29484faa40f00cc03292071095506603880730a42505e0f881a48e071c0c26c541582fa05dc73954138e02211a8c4d189108150469cd84d6a81f1a04427940d902e204431e85a0a8172164340540985965002a03c0490131501610b82190cbd500e03682b50e4950061048248a7ff4e841ab8096a7fb154c9fdc0b3097d4fe607684bea5f30e6c97c53f781ee1c829fac06f08f21f0a9f9c0d301ba35829f8c1cd068a05aa9f7c66d0d954fb607493eb838e032a9f4c0e927cf072406553e589260fa29f1c2c905f14f8624284bca7bf082c13a486d90da21329eec4c909f544062d291010d014f6e9e180cb00e60d3a4abc3b9076e255a9ecc437086a39129ebc2ef22254f5631693d38e022152921d24307a94f468f484faa79f180c3028430a79b00cc21b807ea79713dc20e53c98b9a09229e3c1b501ee05429e2c80f10c14f0e03a82d301954f0688b93bf8c0a17f29dec0f301ee38d22b4c569033607da9ddc10721e91c8602a8720a77306d40a8921902454ec60278230a75b013c01853a78dd61b7a0fec2b503fa09e4131539183964dd60808128a6c7122c9d3534f839a0d141698376a69b0d148b242ff81ca026217bc2ff016a0bda666d1690f4d27062918093035126fe2c2858709da12f24d9c60d0c59269e2c785a0933716bc41088149297163c37c49298d9a15744078876914f13bc2908584910f03ec0b54791910e1d340348791114e01ac66647918f22221e44389c10d4e21823c8c7911336269a3c8c94b110e2704353806b00da1e44494897986c22306356879b06691e464a5888713821a9c034806d108e1e443bc93628f23058c9ba89bf0a3a230433089790d861bb44d9879100d601a403693b1131309bc73348ed85a60dfa460c06b00da0d544768929060a0cdc3cb877926991e4628e9375137e198444389c100d601b44bc86c31182252c0d381a902c6075c49483610f220cd24bcd34f00de01a43028988918314749ba89bf110e2704035806d0dda26cc4a593b91182024c4bc93510f9647649d6816327214ee64a5888713821a9c9dbc06900da4ed617793b3a1fa0a1a9d8c51d031a4eb6443806b00de01b49d6842b0c0a14542898f6d0cb217ec16a93af892a189a9d6c88713821a9c037806912f24eae25091cf08814ea607384bea74f0e8c1f253a58e9e06021e6c6070d850f0e1e1801b07994e8e42387010c654e860738098a73f0e741e2539d86061e24189539b8fd221829bad375110e27049ccc6a710214e5e3f188170b3e190c26b498992f24dbc4c453958fc6135a9c9c3ad22c54e46494938f86c20cd29c6c06900da4d829c5c51b0126058c0d353898f2a45a48f2538784de45529b3c51b26cd4e0628e9380a70b1f8c29593839016156a9c0c1630a214dfe29484fca6e71fa442b8684a6e301ac0379335099246243fc53578c8e0cda9a9c2d306f94cee427868498eb0bc4319499b8ffa4d5a443cc750dd626cc99d884f10ae203c3e6881710a2221c4cd89a70a4a156c4209351092e18f44bc9163075a167a443c887134e266e4cd884f2675266e63a86eb136601ac3fb920513354cee63a86e926e626fa765c4d909ae042c1d681a908d6075c650c4970ac5221e63a86e9137e1bac4d9894b0d661ac4443806700de01a465084c50cb2266c4c48669267625e421585130c0217ec16a861f26a61d249a188a702ba032c04484671d9612cc279535398ea1ba499b89bea67731d437589b300de01a4250933b0f9e1102650cc750dd626cc4a586b300de01a42878511085625e425084410faa1f443a7884726861aac9b84c75994226cc9a989a70a3231d29bec6a922114d4e354910926a54dee1a986c2a3eb47d41c3537983e607ac06553719252058c453534d80d201b41ab934ca6c723049b0c2ef050d4d6e3bc8796a6a732844d9935326ae269c63ac53f26c625e463a85130a1e193c32a86590dc61b7c0e682db194226cc443806700de01a4036861f01964d6c2f78e9701ce4cc42c3535b86b632844d986010d860ce449486ab26b531d69b18979131232844d9853f26e21b8c36f835b0bda17dc63a89bf0cc21b0c9b0935aa6ef04340c0536180d601b4355936119894d6e035806f00d22184356874d0fa61e6c220935b092e229c2c381d702fd31d663a9375909e4dce3408669133531d61ad806b00da1e4c408833518ea3314494833b0d854dc603780690cc619e44df8685109e1f349b7c3b908854d8e65089b30a7e4d8c9b3c42b0a1d4d8e2158ca1136614fc44380670a26195437181cd0dbe0b6c32786050c3e1b0c065833b096a4c2c0f98586a6c30cec494535780d601bc9b0535380d601bc28c9361134d4d061ad8386999b0604476810d1311331e8ec8744998709bc2fe4ca1a6a6221c035806900da4d5c9b189a712964d9c49493410d86193c3308651137e4db49a188a702c632842888cc30696331c66685490a8e0b4c998813b03454db63a4874f10a24dae35686350d094d06034806d26820d4c3a588c111da1de49b4c22305114d9e355806b00da23b49b2c85f060a476419b53638d5201ac037910926c34cd44c4535f84de0d229adc06b00da0d5419a8928a6af4d5c9ad88a6a6af252c9a1874b0e9e1f449ab89a70d521ab29aed1cf26a14d6e035806f0a3a148c4c489a712f2) (q (ReplayFast.packedGroup 6 0x3ba42b58f0a9dd30fb4a5b4d839b060fb478094b707e63bbca5c8ee89ddf01741298eee9e030fb46c183f107e63c14780856b2a0e3c0a782d5071e090e5e06180b10979080e10282030df10e562d682c5239a472c1ed800f072e0e548ed8321063a540e34086f91099360e6bc8d831aea04f46c04d839b06016c1f680230026075c0a090570ad6540c6bf54bb87da030c0588557094a52eca8684c11afd54362ab84a529760fb406180b12a1a13046fb550d827652ec06180b107da1294a82c4c11c4d534600f80130a460462a5fd4d11bad52eea5f9505027652eaa85c7c50eb954262c7859eaa0b52fc25283ed018602c402e802109825406810932729cf094c7f345d9898243022eac5d90ca61752a5fc4a507da030c058805f297e130478454bf894a0fb41f894b71e03541c78054bb894a0fb406180b120ae130484853f7a10e4c761f8907e8ecf05f43b352cb885617ea8afc29f05e941de304809308d5415e1f6864909e541161c9841c9e5f06d49fb4d95909e35863c083129a03089c8f14c81863e47024acc9591ac205ec6ca495982fa05dc6af477f845216923b3c07f2596044a324d4bb29ce1d9c34d8649018202c402f805d0efe400417e94be8eff0fb4011801307e60fbca80468fa9fe37ca324d4e70ece5414278895d0cee256426389650d3624c43bf868f018202fc058805f00ba016c17e82f11fea3cbc8228d01063a0c7c32485e32076163494385da8ecf52ec3b38c81094a2512640d4bb0ece0fb406080b10046004c252898507920bf41db82f120ad1d9ea7380c3018202fc3b3896706fe32044b5950520ee24c2640c4f129cd259e33c915e8eff016c3f4880f232a157408581d7027d1d9ea7394bb0d2613c4498896512b224044ae88d70606131c11383130f0e1fa440784d70aba1dfc06f88d706060c4c3c287670cee017c02e801300421e2c3f684e708e20e3ca848967263a175c2c6823119021be2a84c23d06460e0c86f55078046004c1e454cf86aa533aa82c4f11201540e1e48d7aaa030f246f84d7b80be35ec1f983f51dfd35ee02f8d7d07de35eaa7fc3f307ea41eaa7ec2511b8153a63f4915aa9cf0304058805d0026008411894e91ba6370412894e6a9d30304058805d0026008411894fd1f7a095ca7454fd818202c4129825505fa3f3295dc303257553ee17e8de4a9f31e94a7ac2f1071553b61c7931c9fef089c4674fb980be01746e78fb904ae3fdaa5dd4bb018202c4009802105fa08c4a7a94ed29ef09441298de8a3bf269ca258312907b477c41e54f58026008411880b101820bf402e94e59ba653947de54ed9b823f9c12a94eca9e7389ca78d02129df095483054ed8182004c01092fb29d708c47e654e985fa3fe2a73c2fd1bd1539612b8ff8a9c7094c7e654e1a5f641a2a6fc90b047a26c2a6ec90511c20954129831f063a4aea808c3672021437612a90689c13090c39a81269b23016c6c8831f1c11432e81490cb0b5a437283bc3670aa641daa6dc87722f1536630686c890ef477c43b54d786ce20eca6ac38529a71eb443c54d184a237b24e0c3571381533e28e81630345533606080b105f9532e28e86c2a98f09541298fc4a97713c4a5d84f1018602c402e869b298e130481254c98606089c18954c7818602c40098021046213047f494c584a638aaa5dc0c3016252ec2608df729870304058825505fa4102a60c05f1be6094c7ea54bf80be37cca5ec255207d52ee06180b100ba130480254b98026008411854b7818602c426044478186008c2238505086152d638687bb07e60f540028064a96717dc2fc85d0a953196432e821aa4cb03540dc817b09ee4b0c93294a8a963451c1f254af89260f92a00c5c3280152b622694ab873a10c2a54c0f502f6054aa53c2bb01a64732284c50921e952968cf91bca947025404c910d86aa4432a50c4f702ad527e0da80f7024d52761d5865ea93702c4057839d009a00c2a4cc50b222d525e15e8242a92b01341e55493820a04a2443c18f110d524602e8249004e032aa47c84f102e167aa46c67d0dbd522e3338680a527104c9498416a91318e431d9430a90f14842c35485838e4f0aa41c3b7272d135632184d50b45520641a8632a8ff1afc35e81a50346011404c547d885611a2a3dc6b30d62109c2335479a39e20baa3bc3570c12024c156525b802e496aa3ac22505d60a2aa39c367070d4b6603b807525b151c616f862ca8df37247ff83f1200151b640c8836a8d721048b48312a8d31fb4274546786b61b82a32c49f0c55518e2c79106a8c301dc039851d0a25517e15e87c2a8bb128490453c5a78a1572a29c51f00ee01c401480150c0a514aa2dc7e909ad51662918466a8af19ac34154558c161b2aa1dc5192875514e234846709620f22a28c10d2817502c18a544f80e201d4a1282a6a89b1684a25c81b0f0951261818314a88f0c0ca058312a88b0db41bd53a5a74a1ab2a21c223288345048f1543f909e1e048f1543d8cd64d22a1dc07700e614fc2895439a3ca1e2435586aca86f132426c54358f0e1fa426c54338772136aa18c4d9062a50be3c487ea8b6716cc32f542d908e1c04315542b80e2005403a802704620aba41cc839108d50a6423881b0b3d509e05d80af05f9509600a80270461508e42387010c5d50863558810a83f0a7417c540b8f12) (ReplayFast.packedGroup 6 0x10c932431d80be37cc1ca813d1b5e016c6c584ef0ada387c27183950dd6017c1fb8e1b191e030405894fb0c521a0c408894d138621c41c186ca840b0bcc02f83950aae36bc1fb8e1b01be1f0464683ed0162004c2c386c30a4a541c706820502ea05f46b580970c120252102c2f30086017c1fb8e1b01be016c6c581af072a155c079805d1b9e323c02881e30eae1cb4399811310c6131c1d7831d0642139c3f787f31086215c102868711121bd23e0c05f00b6362c0d780f300ba373c06080bf0f82078c3ab87550e661cf49878e0306ee0ca419d92771b311f0602f817d1ad602fc058805f003e004c0ba81772a2202523b3c17d25a90fde1fb805f1c410fde02f839507ee38722b8c03b01a21d9a1fbc05f092e37cc1f683f70f822154343805f0d3615e405880c3097a147c02d8d8b00ba373c646890f063e380c9818de50ae236243614571818202fc1bb951706a6230a1cac3ed018602c4260805f1be638741f6802300260e5434d83c90c610e5602f94bb1c390bce1f680c301620bcc26083951e02017c2b88df31be20fbc6fb45719e020e542b8463180be388470b83ef1c5515c66e98d7685e70e5478082f30ae218c46bf857b027635d2318c571072a3c04179805f1be637c46d483ef0af637da2b8c6310aae0e5478082f30ae20fb402f81b31a2e32246bc8df31be211f41f7838f1bee15d46be8d871ad235cc0ce95189b0f1c6c06180b100a2007c03480d1007e1c9c16182bd097a37bc6ed843300fe05d40bc93f11b2d35f602f8df300b6361c270847d018603043df880707b614ec2d385ad0d8a189c6ff4d17872a0bcc02f8d17027635f26b9c5791ae61b0a6c4c0c301623b8a6b9c0c30162116c25e4d178ae20bcc780839507da016c6e98d7309c2361468b85e89aff04ec6bb4d7b80b636241f78d8c92af0fb44ab4d779af635fa68bc69b1c2e0edc4bf4d1587da016c9588d928c630e54179805d1b9204ec6bb439585e6017c02e83950c62400409d8eec8c630e54179805f1a2a18c477f85750af23bcc77d8d170d865464009802106ae08aca604ef38182017c09d92fb04aa3bca77fcee90c6318c41fa839505e6017c843813b1e11345668a863107ea3c041f680c30162017c9fb8ee38c0a12f268ac3951e060304058805f04aa094c82d941f1fc9221613f80808c633c041ca805f05e641ec09d8efe872b0fcc1f885711e020bcc1f680c30162017c7718f0727ee130402e8fff1a2a13840de847d00a215ec7cf84ef01ae221412a899d072a1a1c9e986309e0f0fb41798f0107e204ec9588f069dc7016c79d813b1dc53c2e3e2841e9e0b095471f4f0385e63bbe34d8fe29ba704ec1794d818c1a0d9c9f7496f8f120c62179c2f307da008c00f801312de147c29083c5023236024b7c96f05e60fb406180b10976114c6e98d8180be360478583f11e05374e17983ed12de030c05894d1097536d60ee856292df15c402f80212a1a544c6da896f1e0a3bba6dac5251b6a04dc02e802126360fcca804db5826e160a179c05d0042533417995131b6a37a46e9932729f936d6a78805f1dde095482c42f39b6a0fb4a6682f307e240741f695071f79407602e9507202d36d602f805d203a533402f905904aa0bca64bc25520850bce6fc8ee91b0253342b8852507da030c058805f00b6546c6f48e1d1b1e11f40de84e11c5e12f43028c95110a01746e98c9700b6363c02f8e1d00a21b0c2bf86970dd624f46da899d13420bcc1c1839506f5546e35a81370b09544e02f8d811e160fcc788550d80be37e484483f32121538e1f890baa637016c6da8e271b1e15646c1c4e1132d25be02f8e1c8bb30fcc868457187da03042ec896f2a1a15c4a8d83f307e24c6c6c194e3223e162aa71c0c125f54c6ea8990b90ace42d27dec2552635360e6c1896f2a1a01740108fbd1ff24c9ca714fbd9b0625bca86805d0042548499382571f79548612a950caa3f0c64a8ed44b0b490e5e1f68396a9e30fcc02e94f0aa3725bc02f8d832a1a017480e80211e09415e06180b120ad546600f80130231545e177894caa2b0b7c12a8fb89f93094c7e44571aa2a15c402f94cd20b115c606083f329c215c4a669060a9c35384867551580ba54541f98255204e15c4810551580be42243768326aa1b25bc6c18021264e370402e8dd3299a5432436c86d23d5544e01180130a3e0f12a88cd992a1f0d4c0b5550d84a237a2851c6790d39415e22a84bc92df17646c1905712de15ac09d8dfa92df360c82b90a312de04ec1f78f011be1541606080b105f125be82b95051b05255e4ab83b512dd541609d8df6a147415c6c1805f027637ca82bc5d91b06428c82b4449818602c422484bca1470fc41fa83ad00be54142b590a2aa0b017c09d93f6a0af17646c183ed00be415c2b5813b2a0e53fc83f50a38276422a82bc3ed20ad4156851930320a9415ea83813b2105176682b85d8a9770fb4279498584a63f5a2ecc5d907da030c058950d130a384c1f79504930b52ec32489b5130a543402d8d8f0bb20eb4343884f0fc6136c26f8996aa1b17641f6950707e20fcc1f680c30162130485a45d987da030c058805f1e02415c70e90af07ea17627f1c3ed0bd13c3631d83149e0b4c9c1298fe29ddf017c02e901c9b07360c02f8eef1e1235ec780c3ed2a0d3bbe02f8d831e1a)))) (q (q (ReplayFast.packedGroup 6 0x16c06080bf1e4a06e40df8f191e3e220e19d8376872f15ec02d83ed072e4ac4793439787e20fb402d839711064ac47a4488380b635a49588e60872f035c01a85570ece10cc1cb488181463454271463187da008c051950700b635ec1f883f31e8514ee0c380968893132426b4447a1e61b221fbc03b0ecd0cfe17881e6847f15ac98440a39e02028a0fdc50b02d9028e68b853b09c60bcc01189590c6207ec774813d067e0fdc07985570ad611241c78043072e06bc219844b047e028c23e87671ae108fe02e8051088e371c11f8d66888f06bc079805d01ba1d9c6b184471ae111260d7805d1b9a378c70a82b701ba138423e872087ef03cc1f680b100ba004c63e8da31b4e0adc1fb94b70ad636dc0de847d09c21c849f9844b27fd0fde22480c301620f4626083af8aea0fda0fdc0230a76345c318833f12b2138c09e82f301e6017402883d1110211dc1c981fb1b9a36b46f18e01056e06bc06e8c8083f703cc02e80510086220c6d18da71b560adc0dd930f063e470439893f30de60ebc0fd8da524263682441c04301e6017402881af110637846e3930f063e0b0c39891c10de60ebc06881fb1bb2359c9098dba910706bc07983ed00ba014406e88831bae372c34d8383057235cc94181e6910703740d780f3018602c402882b72382255c270929f1b2122061f6805d00a236c46e88de71c0a06bc06e82b7070635cc0f38557296d0f46011853b1a2e18c419f895909c604f417980f3018201740288021110236c46e88e0f1bce06bc1c7804301ba0adc1e8873d0e261bcc1d781fb1bba36fc441934d04ea366c1948177278d220e13b8293264a35b2440c4e3004614ec68b863112b20bcc06080bf08ee220444183770d761ad435f80b100260d4ca5148838d821afc19f813d01e60fb406180b100ba11a425d856b110637346f18e15056e13846d68957835e037439048838d7e1b0444148818046138c29d8d170c620cfc4ac813d05e60fb444094b70aea15e44ab86c30c0a0e5a4abc6b71916220e2348956910311dc07983ed00ba3ba42b58395193231f46418c87088f06f427080dd056e1c8219fc447067e01bc1f680c3016222042258c91072a1302440c33f07da030c05884bb11020e5444183b31915111e19f806b00de01a41f680c3016231e46af8d6d088e112426083f78af21b0a19fc06b00d201b406080bf003e00841fb8d5f1aca0cfc13a835702d50fde035806f0162004c1fb93ff0896366a1e8c73107a21c7a318cd170a76138c77786309ae71d5c3a987330f860f461e8812292b3345c29d84e300460bcc1f68959256218c24acc3ed2562326c1f692b1027a030c05884bd098254142ba856b0af2182406080bf0162007c36182fb06ae0a7c1a9816b12b2227c2708e309a2f345c01183f10a76138c09e83ed1e024ac47d54d179a2e14ec1f680c3016235cc2ba84c09ae7345c01183f105e614ec1f680c3016235cc12a84c101ae03cc06085570ad615e46bb9507035e03cc6ba87330eae078c0be92fb1d4535de2ab81af01ae030405880131ad235d4399875703c6094c0ba809505fa340c9578fc69aeb0c7498790549ae706bc06b8d1700460fc4179853b01e60fb402e94b70ad613bc6b98d75063a35a480c4d758aae035c058805d00261ccc3ab81e302ea025c22b85e9203535ce29d856b0aae06bc17980f3004601747808e89203205f48db831c9a2f008c29d8d1707da541c29d84e300460fc41f990b70d3652ea68bc4ef07da0fc41f985e92a0e42da29dc02300ba345c1f9853b20425334a77453b85e6042c02d814105e635cc2b985570046345c079853b00460fcc060805d204e0954a70453b818202fc02e81bd08fa138418e893d0e72201c482853b0d8a0d9c1bf94dd201d35ce1f680c3016213040118d1707e60fc478090b49adf04344bf4d1785e6042c02d81410046345c71383ef1e02384a68bc02305e60fb406180b11a2e13026b5c80f0f55345e07980bf0162007c00985570ae638b40de847d09c20c7439c81f1100e227c29b84f502da36740bd84f71ade388c225809689c7345c1f684e31bee008c1f795071be1138e1f680c30162138c260423f807601a407981af0642034438a87110e661bd43e1823f0241138e2718d170af637e26b4c0c3016249ca68bc02307e6017468b94c32009345e01183f1018201747808fff04aa4bec81e4c8f888a12f218ec1bd09c2048a011c023299a52e418e48c3a1620fd4861419983321b0a3f7c4c70cd21a049ca884e8f83146c23344e385e6042c02d813e87ef02fc058801f0026064ca878094863b545402f831c872b15d46b9431d9f923ee2011c05f05e60fb406080b100b632346f98d8b01e6008c70e831d1b5e06bc09187330eae0e541fb8e1b0aea138c06880dd1ad637948af8d7289c715d42ab805f00b6362c0d78c8d03c61f040be8d731ad50fde2ab805f00b6362c0d780f302461ccc3ab8739100e323405f80b1003e004c06f81e30f8205d40be81771ad6366404b809502da4c5c30484f50d8615b470f84730a6d0c860be8320875f01b410086f28643034403f431d80be04f470e402380be008c70e42058e5a1cfa011c05f07ee386c1ca8df305e60fb406180bf0162008c00f801309de04f418e82050aca146428f85211c3e05b41e28431012e36647068e191ad6) (ReplayFast.packedGroup 6 0x456a777c5db0ba617748a8494b8ce6252a776c5dd0ba53ba6027846a87830f042354ee38c1a4fba751c1c301953a668b494489d23089c8a24e898d4e204442791ea91af008c46b4e6185e24e8a72dc2c905f9388ea1783189c3f19e43714e1b81f6046270cc1c303ed385610582309c1f1364706c6470629381635593649c0704349d24e01a3e21a1a6f3c6690d053536332866b1575336666c85591a99379602783ca9bc7034496943f781a20fda6f0c0db2969377603494a69bb7121c9fe4dd9837a453a6ebc2bf26511bf606d86fc9187125c46149578c0e255a442c03d1109374ea7190c69ba306e4a504dcf8a3651f2453c1f1114d373606a92c29b9703b49f04569839215a26e3c2cd27d936fe07b93b89b7700ec9924db786aa4e2a6d8c0d525e536b623b913a90df0b04437486b80b221aa434c03310d1363e28e8d8e9b57084c1254d63809e358a68bc46f1a2d32460e78c909b53073c0fd463181ca18c2190c03b0641369e29190769b4b0b649e44da386ce20ea6d0c1d5250d367607393fe8543039c150486380aa218a425c0cf109514260e785089b371ba48514d99839e4c426c9c6e922e1364616891049b1f058c2894cff82c6144432e834e999701ac0369354998b12544c3c2d501951f56248932c89fb12842ad417f850a05fc6c7806f00d233fc30384fd0d5a211c3be87d1271a332a27ecd8f19fe13f43038cc5130e01bc03486a70d521f542218d91077226426c8c53f1b211f563ea87d10efa36949c68d98998b4d443ea874f0efa4d0c9c6888a89fb181c67f8d8f00de01a427e938d198a211c3e88ccb88860ee445c4cc58d521aac66288bd02c6366a27ec5251b1e01ac03780690ee61dec3be87790fea1f4c3568da309fa4d4422186a7130e33146658d918772260a665c53f02c624ba662c06b00de01b466585f1198933fe2928d8f00d601bc3038da70ee61dec3bc87f50fa613f49a88943130e14fc4aa83378d4e211a0bfc28502fe3644035806d19fe246430383051b4e4d6c19b4cff9b26181c67f4d938faa1f443be8da099ff363c037806908860ee449088b912b7368c3e7c779271905fe6c786bd0d6201ac03780691b3a1f3c2218441092e127c2c3858103ae0ee44ad889d131a4db40bf47cf8c0e1ac4037806d0f9e1f543e888510efa369c4238da5271a364c36f85ed0bde33fa6d3c06900da4da445a4d9d8c0e363c21986b100d201b44c384a126a21f3c3ea87d110a21df46d28dab1b4e1b7a6c8c6bf0d7a36440b185110a2619742f8834e9b23363c219806f00d236a44c386071b5a36bc4238d911b3a211a6d7c6a70d5226ba6cec9870d7a1ac424b85811b1e127c03780690ef21f44221895b07723674353884110a247ac4c64dad8d7a1ac4035806f00d201b46d684970b0e36bc2f685ef1d2e061c7b64daf8d7a1ac46d684970b0e07cc30386bf00d201b436f86e50cae194c1b982fb1b620d3c6d78ea10c523a426d8c06b00de0d142f88f870c523dda6d6c6070d6201ac03780691b5a1b7ca4686e50cae194c3c883731b620d142f8824f1ce23d847c28f870b5a4e840738f83002651fc24294849b631e4435f806900da180c1a793c11b5e3a647508e95090616b49e78e85005e09226d7c6030c0e1af435881870b0e120c9d0801b279d36b6303806700d601bc034806d0bda17bc310861f206a3a5c7b693a101ce056c00980ca9b53363c21986b10aae12849a887cf0faa1f44428877d0c0e36946d486df1b5717bc037806900da17b430f903527523a5a6d4c06900da181c6d3d3691b25369642386a71b3936863038da09b471aac4234da1908e1aac6cd4d9d80d201b49b488c69b3701a403693691161261e6c7806f00d201b430388bf04520a243bd87d308860ee44c34d998a7e22f26c9c6630cf21a04462495b89d60ee44ad4d918fa211026c7cd910c0e363a6c8c06d00d208a4144877722d21df418986410d59363e30288b69b1b089c2d04285850a181c17688ac850b181c3028285115a23643bb8225103236342d2428580d201b41424d8d8772237a142c607115a08941424d8b844a269a6c4c2cb04991c7601580170461002e38e80010016490a6c3c209049535fe9e785fc9afb46c40324d7b81f205226bcc0e7013535de10094969aeb1bac3714d73809604626b8c6730cd219bc63948c387e6230a2ecce2f0bb2431a6b6cc590772311a6b4c5a51acf51b43164509821214226b2c6c10d7a09b41574d63851a483a6afc5970061111e33284469a2f0e4421a841c852b16eca57422f809e08bc2f48291052a1a541d786c308a612e268ac1090a1a43d2660c1cd26e932662de824c992312342858550990318142cc84290bf5266e1128227139125660e8837e92af09bc15448838c1a1b2c439878f104a0c8c32285ae9103163c4d3860d13351d9e90c81568c630a3c271c04901290bce333858f291e1a02051c303220d008e02d82f30146008c27183ed07e2541c7a244e380b6363a179c2f300b6028c271802307da22041f994b725623d3a1cbc52303510e563d7841e85e7028c271802305e60fb4318888107e20e5c44180350aea15ac2bc857b0aae016c06180b10d860e5482b8f211e8e396c06b81b3247a1d9a441c05b2a0e33021cbc56b0af6030405f805b072e255c0d681b103663c744418f4092af)) (q (ReplayFast.packedGroup 6 0x2cc2ae7c78f10e557362908fe2ab9703f407f865eab9313c434e55998cca56627dec1ef1f794c4e2919312ab8f147428755c586ce2ab2a1fd43f23d5570e17894d6ab831a6c83f55bf847a31b2adec4d10a2156ee554836d157956e625284a1180556de1788838ab6b056c1a655b386ce0deaad8d51d062556be0b18514ab5b410c8488629213956ae3368c64ab5302d4059837eab4f2a8c1148b20ab4b16042c5854326f1568e166837eab430d9c1c2558d87725632acfc53f270156768278e0704aa403aacdd54710bd5666337867116dd565633d9594ab2f075ca5b55958dda13acac9c5dd0d394f46337853309964f4436455918cde4682ac7c3670e0a3b8aac6c3b7181153c61dc94f0a9d353a43c354f1876e300a6afc4b124a5312e2648c4a896b0dcca788348895b12d425680ca8b2b16546af558b82c60d2aa34d46910992dae334866b16d556263ba87a4a83714a4a0d91e91075561e8fd84a8ab0b08a4a9655838f5e1c429dcc66b277130161dc83b71809437e40f876921bd560640f88170f5a20d41c2954d0c5955fe33784cb0a664f448bc557d811e0e5aabdc819134d55e60a581a2aaef089c5265575876e30eaab9c63909f555c6178862ca2ef368c8bb93248eff19bc3388ab0851308a43bf82890efa207aab7d5530c6520fe41f8632aadb51b4319556b85de4f5ca5ac81106b620d4a5a8d92aad30b546c95567847a16baab2c6e91b26125470f5563891a1532259c4ab09655586a268312aabf29ec5a3932915c15576113830323bd556e8b49328aab30894538555785b25292aaac04f0455554e38087a8a67b19a499e53f9818e12ea919d3f901da48caaa8c60b0a4a4d32aa7c67d0dc15536305835b1b254f4e9e98632a6cb4d94356554b85da18b2aa4c2ef1071508e1779422aa8f1fd427d5385a70a456a224d17f089155162508d1caa8701240d348ed869e23b41a544d3805600bc2695541904220caa9fc2eb0c5954f617682f114e554ee17594d6aa7302dc2a95537902221c436755358766456aa99c5250ab554c61819172aa5f45a4a6e415181ea05429eec3b3093a135c21e86f78fa21f9a0a8c1510e821bda884d10927b954b69b587890626190431d8682a8371324a0d552b8c820c4aa94c2ef0dfd549e335866716c90a0e1768282910719c4441552585d60e12a91c4c728210076039801d2a215486a838348a33b03ac8ce4c97a00e325c6fc551b894212945705519891a123c9a655178cd619a45585515aa2a2c642938b10aa2b14ac2948b08aa27071c0d1551186960d3403a9506aa1f01cc03a834caa1b15648305507861a0c3c018550580e601c40d3550383de0502a80c685167719ac3348b3aa6d721649b554fd88d253ee07384c0a9e30b5437054ef8d621b82a71c5f50cbd46be08991af03c540d6293903521c54e769ce8312a9c34f548f554dd84460c4aa6cc5d70ba653462499150a9873f1c1b394d4a983206c6c654bb86b61b92a5cc6a9279152de40887a5071552d6305862ca95f128403d8440a94f08a48a24d618cca35829a6c6e92699440e1778229257535868f59103109e19146b054a3808a0252a50c7490e9e45a435686410629527626584f8a92f0d9c366548f84524c22a44c5970cbd51fe299852918c551f680282551bed516e32d8348a89701ec99f5435a27e1752a17c1dd28e5507e1b391128dff1bfc34053ff86ce4aea625c4cb18954ff640d8d8aa7ef089c95d53f3a8b620729f7c4c718c14676291919c8f7b20143de53ed877250429e7c3b709ad4f262649410a7730c0ca8153a587724e5a9cec30106914e561dc8f26a5074a0c40e538b8a561b229c1c16706ea144432a86e2a6e3163c33391028df30c0c33a86f8a32f0d6c8cb536da8960c629b4c1dd07154d963d69202a6b7131ca1a9448a6ab143432f4d959b2a43a298bc35502c64c5a9a6c6790dbd4ca6114932586060c4a67fc51d06aa33fa98dc3a9293925be4b786aca62f1444988c64f0d854c269ce86aca5e7043470752d5808e025a969c1dd24694b0e16f82a8a53f120c2c04e0fa912383a943c0e7012d4a0e3f484dca4e713cc8035265843a0c4a91ec4d102d2144226dc7870f121fa4356863f09b538360868e0d09b548669cd84dca41b14ac9e251b78996441a8d8c1c3038e0d328ccc349039a05b28bac327027d45c68a185a09b2b0c0c6ca515f81220ab28a7c10d26e144ee24184c0a20b19ec2ed50f3818e0dfa851c63922f1130e2ae84c30d0141ee3748e1e9263008c498507785a6415e0e6837ca0ab35ac1c550358fee4e0a80ec14b26a9406e7658686a03300ac87a44b38966032a7f1c6610dda1b0a7e4d20d0d093f1e33883670d953ef60f480ca9d97148c42788570fc6203c7654fb98fd220727cfd1e5233247aa7c3d10926693e1633e85da9f0745dc3654f4f839604040b64e0f8d0a213c3c087e31c1d3d2607584c08f071e0ca244f47896216027a1c84f0d0d3c364088841109e45a478686809e8307740c14f3b8b1e50a2711ce2309b13c9e9cd84da9e4b19b4a6c4f21934e18b478fc2510b5d3c7633d85d09e332b3c1b38aaa9e1313c42064f03821a3c0a783d397109d3c0e0ee9449199a0e2a780c01b046135ee6bd814685570aac1c44effa6aa45d48f14efb8ce61be2494c52b06c207744944ef3876e) (q (ReplayFast.packedGroup 6 0x358443e891311fa3494223886d1e7e422c80481df058e11fc1b484df2096080c11a456191d243bc42690f1109e1e04334805d00b60c0c2b08953264a502c10e810b027e075c44f8fc88ac301742958f390d9914c62c989968a5f002c74489a08017002c06180bf0aa623a4011852f0c9213c46f9452f9386360c478894d0a5e243c8bb825129ad14be808894c8017002c06180bf0aa623a402f805d00b614bc35385310cca47ac42690f10ac214ac36690c5204e3d4478b94df0586137c82580f30376048410192b48ac314c429788e90016030c05f855311c220244c9897f004625748f588590f5a215c407884f0fc6017c02d814103ae158c70784971ade103c1d684d7127a1314af285609013008c02f805d00b643148138f511e2e111c436904b08fe0f6407981bb0f76453409145318a5e002c06180bf0aa614c406080bf0162017417e837f2c525672298c8e900be017402d80510a56192471690c5204e3d4478b8889006a03cc0a081d71316137c337852b0d4e157440588090fc643c4101915b0d9a0e3c959930e8a5f002c06080b100be016c4d0814103ae14bc4e1864912a60bf41788f3509c24162297c02312d62684474805f21de213c42b87e3101e248c4c7400b8016268447b810b003e004c4c78119232a1fac3f4878910ae268406180bf0aa603048f2892d06aa43bc4e1864913260dfc9c0822b82c619741a5400b818602fc2a988e900ba007c0098021023205d4005852b1c5a409c011825504a641a47f5822b04ee0a6c4348ed8801723a408588e112fe2674298852f001508ee11882fd1b79002e06080bf00be0174b158137004624141bf96291f52429c8078e070476035c005562b818202fc1bf962920e926763248e0f13393ce679c9008a68b195c32a816327020d549a250119386030405f805d121e0dfc8084f2b8d521a0a491d15b1e56158a44fc2df1b79158644f93811245077e42c87ad10ae203c0ef856101c20e2a266c0f3099a13a2b14c93d06ce2412adec16306aa0d2aa6fc05d00b6409c18f8f50a65f10ac9975469829e4812a2dc6a91c01511e0869448a6bf0c1419951dd844e511a836c4c709cd412e2d684469fcb21b418f946921dd3ce602d831f1e7d3cc606b81e123ba01926eacde11ba93cae1d68497081d26b61f890b6932723a44d6852b0a52264a6f9c95d0a5625aa6c1c9c30a5626726b0c9050a56244a4dcc793066126d60eb84c292cb08744d349459b9216b46f947038e061a02485c30706ba0c8a474c8e91216089c4b289b5128a18646b089b893630d4c9af496580462594474890b00be016c00980210c92177411882271e56360c7f2490b936223a42c782271b1a207c3c4932512153c862c7887110e621d440b88250e023c82661c99704de516a4cbc6071985251602e805f128a175401189650bba26d44cb890a928b251417880b101820bf44d88f310bc20bc402f805b0c9214949a689b90c1a41746c18f389e63017c02e906d20b616b47fd4997928a1a1c42690f105e202c406082fd0cfe01744cb94df0bc23fea4cbc945018202fc02f805d00b6164c7c2899713720dfc1b38da32096138479848818cda22026ebc1b71bad4c4e0499312ab5f1474ad7495786a6255a442c0d31109373e3028dce914f1bb44534dcb8802372a2b4c0e30ad136ee0688dba9c3f1ba470f51c18a3a56f25dac6a7176908be203822e88cb01548e0446388ca1af42315243835e57c26f0c3f50072019242dcde107e6453442d800f0006490ab0cc6eb0a325862b13c04d260158963d291849c3f19e436f82db1c3d588e39387a10c2d189633e86250dc14f4e9e98684ac4304348f2561f809a0f12b0ec0eb23c112d637082d5096a0d34083816ca3eb47d4340438985de0e22b0dc2cf27d1586629f8586ac2f07742ae56158a5220eab09c5fd1b22176ab08c07100ee11a26e9cdd31c5d583e23c84f7208900761aa80b901760dfc00e560d8e7a1c226b8c6651ae1172e2e5865eac1714942c2560983aa0df2b03d353038e07340d255ebabd62ff2b02c1c7033d580e7fe82531bdd5806018815f2a2157fe2959208abe70c14afd4bb58d521aac5da53dd84be4b128e7c6b5035140ae1b09524887b12749ee843d0c7e473a80cd01904e93f0e03b95f29d3707541a54e839d0640ac754827d1f993a0e741827904fe3a6a741ce8304f63f0aafec36706c2293aafdc361066557e69838512abef0d7455d55bd82c256f2a86c2c9059e17f29fcc0b327f13e6ea868f9a8ec303143b04dcd807e3732afac1cd21e9437671690dd204d57ce1ce8030abe303cc09155ab875210c26b8cd712b5557be16b8248abdb061c0c6814887cb12441f24f2f89c23cbaaf5cbbf06ba2dfaaf2c361070d574683a93efa1321b1c84e4c4b98964fbc62854c7aba257aa828c03500c93bfe1118efe9b7b41446de94c71f6d09661118258abc702d4059837cabaf5794849527d809249f2828d5e32bad404e24384ba9c1741447058255202557ae5c6836d168557a68038fd904a637e2af3c36122f247fc19a55e5a12e1b1c83955e384ae09446e449ad937226b429389a0abc30c9c84d55df9bfa411caeec2552015576e04994589f4741d482183831f4557661b08330abaf3fd4a638ddeabab0c44918400b80b2002aae9cb8506da2ce2ae8c36706c2) (ReplayFast.packedGroup 6 0x74409456df824239340d7813d1c6d495e0749256ad9311bc1c8841ea807169cb648e4b05a238f41658e3f05b2394c02a82b32806201430b80c9018a1b143638e4f0aa65b762b58e4cad930b2c71f82d92d9138260dd8055063e00248e691db0ebe00341214009800e0024704549f84861cd4a4f56db8b7a3942b6cc0ed1c965b646ae82531c7602d4b6e8e472db60922b6ec0e91c6e35740d7806d00a603b472580cd07e6216c27091c51c9e1c1c38587c32da60b0472192a11ca55b6e01780b707d55b6623784711c92270c723567983aa1b742fb96790aa95b5e14682f6adab06c415c87c2ada701b415f91cca3870adc15e8e3f238638f2b68c4890dba15ac2a953ada4624eb2b67c2571c7d5b360948e32ad9700bc8a856c98c52394ab63c6291c955b1671e934f1c695b0e12a8d5cad83095c71c56bf826a3932b5ec1311c6e06b49c88e34ad770ce41ab9164ad730a6c93e45b38b7216caafec3fd05292ef6a928ccd29b92df65be8e1307e642d25bec3ef07e2389a5a0cb41177a0d745be4b2f96820d9c1b08b2eabd757ac5288a5f06da29e2af5d5fd14ba0d7453354c7a98e57aab5bcb3f06da2e22b4dc3532d352f965f28a13021a2b72b5ac3590d855ace29184609e1f5acc78784391c955ace21d84351c9136962498da50b9a00bc1f556b181e61192903c0cf240d5abe0228118aca70124b2956ad9e161f62b55c04d0231594e1ce9652ad53124c1f556a78cc20c9c64456a58cc20c9c69356a380924982b50c39d0791003e00783d4ad3f3f6c80582531bf95a76277869cad3745540e68348ad3307b42c15697ab5610c4b39865ead2b07b42c24ef9843a255a778c36106ce2cb26c2cef91b0a09547785693820e05aa5d6cb69175a0d745f34b9d8d4e1aac5ce569187e60fbc70b568f89de152ab46c3c9005e5552b45c019005e0f22b44c3612c795a1e2508562ad0b01dc03a8073069a0d44360865d0a295a0e0869172a4f7148493d52b5a56a368a9cdd39b23295a0630392d8a21f1824887567f8cae196c2e8567d843a0a9ab3dd2db0bfd59e62a985190a2959de1b69186aceb1d0c3e48422a4d305e40f1524180ea01cc934486b90d649046e856378cfa164cb1b5673805e00b418854898cfa5222b38c353051e0b341a781cd019559be1a9966f04d65482b37c03102d25442b35cc9b2cd6351ab34d669160959b62528ae4acd70fcc69e566987722be2b33c0db29d959962859130acc7036c06c8d06824b03cc0925661844a292ab2fc225148d4afe02792bf07915976113952aacb7191418956598cc217a2a95c5a5103e1e24a9591448ec71d8c2cf565783660fdab2acc11021a287ab29c44d0795594622b932aac9f036c6f051f58cd647d2b26c6b90d5e12dcb25c1f50b15592630396478b2617f2a1fc227287d559e33a9566a3df47bc12c56458b26590e30c85fcac830d74872838504be4b0ab1fc35d2c7b1aac8895467870a182ca3355c1ab8242d299dd397267558eeb1a85daac7309ac8aa56378c321742b1ac2d7294958ce113952cac631aa4420562f88324c8ab0dc4952c3555b630c934ca97f55b42d24ffb8856363a74dc1cf1d353f0633e86190ba5310629185210a3a31026e2cfc1297e37127e0cfc104aa094c7e84fc19f82095c7fd4db381b236cab16ca791dc629d26d9c0dd01c236ca82ec47108ea41720f2c55903c93e6606d80d71f3158ae02980d9056a02b2b14c02f004e008400c83552a4158361049326abab4d3496e8d92ab3b19a42939160a35f03cc0d791aeaae71464290816ca9bf011c9d0516ba2b6131c8b5433186da0c1c1985355a6aa0d3aa6ac60704de0d341a4865b020e36a43004bfb81f603fc2884b8b80ea0b54b0e4b4197f62e2c1b68b40a9a706c406f8726921719d411e890aa31b43941ae918ca8e73f6c82382512015503e29490f10fea55cc36453a9876a167a95ad4d328e54ace2c080eb0b094a969648626a53f00b409451d5844e089451b51c5806e01928d9c03300f9048e07b8122a117083c993504b81ee054a813d40504e94046246850b2955403e0e6834526153fae27a816c9fcb50148b24fc9857246ca1fcc3f907c53ea61c9847707ad3d4601980649e7f19a45a54f398166031c25e4f1783a6524a76cc307066537ce036806b1ccd3756017802d2ba900f601e807e9b070d5c30395cc9adf1bb42c54d6184220b448de49c389160e8c1f549a19dc60bc4a6a499d859e48b488c4993890211d42ad498f8a3214fc288498b85b209324bfc53d253e143a4b5d40f0c6e18d48b8495d891a10c2496c42f0a1d248e77191d5134d244e0278fc2921f112c9d4490580b65444080803091ef13dc7af48f18b5a4232470c6052219066e0e1807301d647120ccc19b0331237630482f6913f467c1254889806a03d40bb80d702a65834032487d87d600bc125487b88ee0e4c1ea480981ea06b40a9456184ea08642fd452f820236a2223c1bd254908d607384830896025c00d843083bf089c8ef400b83be23a406180bf0aa6002c29788f721de213487886cd0a56111c163887b10ae203c3f6884f0fc619a402e805111ba131c8ca915b0986156c27484e7099a06bc06f8471239a11943858fe51ba9077e005852f03be080e33f832683bf23a4877884d0cd2030c05f855300be017402d80510ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x13841c080f11bb200248ed47358e6a38dc42e8e4702ae38d42e78e33070203c49a78e3d00da21ac06b8d5c90d706f427087208e6b5b0c71f885d1c8e1d7472985ad10d6111e42e8e470b9e38cc07882c9059a38f4721831f0e6a111a435d6c3100b447c71f475dad8638fc2e78e33037a217472384e1070203c41678dd10e421716036806f100a38f20abc75d02ae394c7828e3b0b9e38cc0da806b10ba391c1c080f1003e00940d582cf1ba2171406580ed1c9611c479784651c9e0c7c6d08e428b8b055c72985cf1c6606d4035885d1c8e01541c0846d091e125424487271c92393c72587bf072613842e283d4900b17dc724475d9c7e3c1411fd6c31c75055e7828e3b0b9e38cc40281571c7e5b9cb3c8d5d063e5bf47214157900a032442e8e471e0a38ec2e78e33036a03c40d582c9059a38f47218201065a0c7ca4f886f2cf2393c726875d22461cf4725823f02ad201642e8e471e0a38ec2d685cf1c6603c400f80250356201406691231bb2032c725831f090e120c7218e4f1c9249fc43548058b9e38cc7828e3b2cf20c7c721885d1c8e11fc0da838100d6015439288050b5a06ac8e1837eacf32174723847f2cf1376642e8e470b9e38cc078801f004a06ac06691230196392c24384831c9e37647244f059e0a5bde015824aad7f121c2b5854c9e0b00ac8df8e431ca216f42db8f04acf3173c719806b036a59d6078838108c93c1642e8e471ca611fc2e78e33036a01ac02a838101e200b401593d91c7e5b9c8de8d610e3e032471e873d065a055c27a8d7e90bb3574b3c85cf1c66007c01296f71c760c7c721885d037a06bc7278e370922371c782485d8b9e38ccb3c96f71c760c7c7218d5d2d7e59d42d38055070200b400b801f004a06ac64f96fd2d8638fc42e8e4b06fe0ddc89186c50cfa541c72885b50b76197c72981091c6a01acb1156fd859a3c12b7bd6750b863942b5fcd5d2cea59e42e78e331ca2170c2dd8e3b1ca60c7c12a84751c8638fc9818e4aa5bb173c719801f004a06ac96e80ed1c8648dc18f8e3aaceb00b4b3a83e6acf359e42488e4f0b9e38cc23681bd090a392c89180f10702122c724806f08c959e601691512ceb5bdc72847358e6a35da9ecc2cb048d470e36286169ba3007c01281ab019a448c06584891c95173eb5f8e408b97171c2e7865e87030acc01591bd070117161f98d5c884317142e543819c760af471e82c31c8659d41a28381058a394c0d584211c9e1b74b3c84d10aa9108671d82bd1c7a0b1472985f71c920b0c7219675068a38d41948381003e470c72580ab01e213dc6e887430f92108c210839327b25bee723932d1c9959d671d81ab05660b0c1bb8e42870338ec1618e43056606acb7d8381058a394c2478e490926391c1c984951c9e0af471e82c31c8602ac0788329068a38d427b96751ba15bee162861f1ca5470e1628e53035612248e154e38db2538ab7cc6df0ca617eab7bc4031c995bb620092bca93f0b1427085ad293d5bae23a847f08f6392c7238e4900ee2172b6dd123193e3784722923100ca0fb41f98e471ca2170c1f356ad88ea0b1c8e6530f9c8606ec71981b1026238da8f0c5bb1385375e16791e09afb5b0c71f42638582098a37dc6fb1aed06ae6ae81ab2dda392c6eb8e47018e0fd4b758e4c83575bb472591231bae391cb6d8e3b035611d4239846f1ca6393c72481d303aa073c1d18e331c8638d418f8d5d23764534728870d2bfa378472241ab9aba5bb472591232db638ec0d5806b0002001c71a81cb039a38cc7218d7d261d06ae0d58e50a5731f7c25441ab9bae391c0d58e530b7647267208e4d080647220d5d6ed1c96448c6eb8e472db638ec02b81ab018e0b148e6870b1bc23914958c39b2571448e06d8d5c9e1f5ab42544dd7adda392cb6d8e3b00ae06ac06380c508e2448c71981d10396074c0e28e431c6a393c71b82c300d6156406f91cd015a1f0c8e5879f0fae35741f984a925623934b7b8e532df2169c3138e510d8a10247228f0f0bee08f46eb56f987ae0e3c72884091c895bdeb768e4b1aba0fccb6d8e3b00ae448c71981c51c6e037c23881cb1c6a01ac0d581d11c860b0c8e6870b239616b4b7ac065000a0f5a958ce4d1c824ac472853bd87de4b5a891d6ed1c9611c4b6d8e3b0356448c71b80df2dea138472781d5039e390c71a93bd05860c7c0358464adeb5bb472591231c6e11c406f96f390b63572891d6ed1c9611c4b6d8e3b038607240e38d5d1c6a393c72180db09c2448ab76d6ed1ab95bc612a8e3aaddf13042058e4caddb5b6c71d80c504aa4bec71f56eba65a3912b74c5930bee174ab73c0d91ab95b8e23f8e52adb7357405980c5237a082471c825705fa38fab6cd1bd1c755b3e1ff913e9baf375c71e428d851a0be208ec2111c7a01b41048e391c665b8c16b84e11c9e07540fc85a7193e5b64b6d96e71c92047472580ed2d9d5b9e05b821104260b5c0ea8597005e5b94a44837eadcb141c6bf56db9c7238cc2708e4f03f2009c01080cb090e12347258e491aba04761c98059006e48a437e87b7023a1bcab6cd6db042238f41048e39005e009c01096a91c8e13847278e4d092a44e436e81d52db249b4b6880eeadc7084471e82091c7200bc01380210582394cb7191391c9e138472385cd2d515b8e1608e53056a38fcb6d96d8adc3) (ReplayFast.packedGroup 6 0x50042de96e31c8d000e00380031c7600162e78e330012033405a8d5d237a09348d48e3904ae38fc72880ed01d2170c7258e371c8e047442d4003800e173c7198009019a02dc6ae805304aa38fc72880ed01d2392c71b81af05a21f0c8e68707239637841218e45000a000c232823d10a64ac472342d180da01acb6242438012033405b8d5d1bc2019472283f32df5001e2e78e330012033405b8d5d00a6390c0dd82431c7e03b472582d11c760c7c1298e51000e38e2168c2431c7e390c14ccd5d23da38e401b80091b12173c71980ed1c9606ec066805323e6358472882131c7a1704b69870b2db5090e6ae825704aa090c71c82091c75090e00480b51aba0954b6c423f8ade1cd2006c2092759001e00387c3239a1194383875f000600346f08065048639141f985a725f2391a003c00901da392c2e78e33019a357403680071c7a04846b1914d1c8a1c346f040f18ad64492004c00901e208fa131c50302d903c600480f105b2394c13196c6851b472c39b42639ca2098c91f8e4684c7357413180091b0e5b02131c0f105b2394c1688e3d00da0b5c72182b301920024122828d1c9221bc722838f04c50a367298e3d00da0e4c131c5a708fe5b9c6ae805304ae38e472093b11c8a0fc41eb8e4d239604d48e681bb1c6503c600480f11ab9002671f8e510012098c71d85c31b11098e1318e4b1c7e002402f81ab05f20a3423a846f1ca63924167807701950a3671f828d2492394a146ce3f100a0a3471e82bd04c6392c8918d5d00a615fc03691cd0ebe35dc39287710e4e1e841008299059a185c132836d1c8515fe7208e3f25be4c3a17cc28d1c7a080415e8d5d1c82098c72591231c7e002402980c908da12442498e4f1ca60a64b5e81bd1c650a6603687250ee20be2146cd5d04a60a32131ce3f03563944004848504c638ec20084c1048e372c46e82f71aba094c71c82991c823f8c19342638596170ca4840099afa3944004885d1c8e35741318e4910de39141f88e471ca2217400482631c9221bc722838f0b8a394c23f88051aba014c1eb91cb260615fc17e8e431c6e0b2406b86fa90df101c647457f8012394442e8d5d193e094c17b8e39053a0a642bf96ee84c7391c00485c51ca611fc42e88051aba0e4c43780d71c6e32641eb87b723a20bf417b82c904ee38f4100826299330fb4260857b1c9921be03780090b8a394c1628e4708fe3574029930305fa0bdc72082c904ee4c3c71e872504024942004c85d0012326471e4009801239247238e4b10de35f68fb8e3a90df20146ae92290f6e474410082bd0dfa49247208e53261e098c166921a8013391c72584711aba448c42e8053001206ac03b92371c76326471e82fd249239041668e531c864c3cb69875f10de0c7cb664c9983561ee6a6687b890d735848f682ae90bb032417e48059ca2492472988051c7616b472385a7239120162d38d88851b38fc71c82c905191d7615d91cc85f30be413b82628e6f11c41f792948df738f40d896d28b8b17146ae83811c7e3944b7880b5193117161c08e3f1ca212240d5823f05b216f4a484447873657f21c0c2cf25f5091e25e851f098108e630382b082af06cc9fa412781da375a00fcd5d003e049ca668e3e803f055c0d5801f059e493a0abc009004e005401480771c92394423b8e470b761004a58412780ba5bc200fcd5d1c7e095471d8d5d003e03c68d396c0803f0b64b784009993e217472381571c6a041c084800908fe11f423b84711ca6393c7248e4b0be6197c36b96dd192100260048e4f01e2111c11c81571c6a217472385cf1c66007c0938e3f24b2392c12396f31c6d091e0788805024f091c11f40f18472091c71d885d1c8e173c719838101e21d7472985ad1c12171472140f1819208e41238e3b0012393c42e8e470b9e38cc078809f22465b9c7258e3f25ba0b3c16481271ca638f439b85ad0df51d7611c82471c76173c719838101e20b6c16a8e431c7a06ec18f92448473091c71d80091c9e217472381ab1c9a08e489196e7088e392c71f80c90ad64b7416782c90a9a394c71e85ad1aee542c435423990ba391c2e78e331c9a091c71d80091c9e055c71a80f1003e009411c81af0376047c71b8e430ade1d746ae87351ca639242d683931afa493472588530f764534b6f8e409afb15bc05a80c92262058470c4239848e38ec7828e43047217161668d7c847308e42e28dd91ca508e62e78e33048e38ec6d68f051c86055c71a8055070206ac38f91d104725b0c71f934f06ee38f4194826104ee0bda6d6cdd11ca617146d64f058b9e38cc1238e3b070203c418f8dd11ca617142324dd19ba2173c719838101e211946ecc85d1c8e091c71d85ad0c16002472781571c6a007c01281ab00da01bc3c88e3d1c92123428580cb0e4617e47c24dd1848e38ec0048e4f02ae38d442e8e47035603246d6806d00de38f472482d50a16394c2aa85f90b5a3e143c84dad8b9e59d47194247848e5bdc1658e3f2dce173c71982d71c8606eca01486b82ae38d442e8e4709ea142c6d68e488ebb125436e926c8e6b1234b324447803e00940d580cd2246032c2438e4a801300ac0048e3b237e390c0048e3b27b238fcb7385cf1c6606f4015824b280646f2004c5cf1c66002418f87351c850026b618e3f10ba391c3ae8e530b5a111c2e78e33037a)) (q (ReplayFast.packedGroup 6 0x5c26303859b04da17f2b83c35304de48eab49c10d12dd331603a8cc4a45701ac915528b88de037c0ab928a942b07341a19692941b02cc06384c09403280450a8a0c96172c7c2998b0aaaef14a42938c20a13f0894abb48f1a13e23c48055705885a146429e8512ac371b84b0d86e2a4ab013c92a570380da0ad48e6570181da1302b7fc4db06293a5603680691d295bf632b865b0ba5138e23384e308c15bee1ab835314161aac92689ecadef089c89156f38856001ab78cfef0bb5460e35486ab1589242e1ae918312155bbe56b89dd029e2af20b7c1cf02dd45be8b7937ea7ef0bc49fb56eb8cd6502ab73c4a10c6559f603c967cadc71064b6fc61926455b6e29296daadbb123c21856db83ae4ad2b6cc071054d5b4616d837cad9b097cb2456c982621612b62c61d2645599655389f1021a2caa946c04f251928065008a15acca5b1450a56c7a2b25aaab62c36d13e5582e0eb960aad870d9c1b08aa6abef57dc56656c1957a212455456bd83ba1aac1ae9234acf30d84353885f230e476431d95faacef1aac700567581a20202b36c35d1db159961b0835d13fd5076086941cacb71294927478383ba04343c14e999d321d22b28c5f90cbd0b0e16182bf1fe159364bf936cabcb05dcaf2562b82065b82b02c6191afd5806265853309cd1b361b686ccabfb0db441d4b718cd619945b855dbab3219dc5bf5269835a49a297ac59325e94f6607593d89e8f147c7a34889835a2222ad8c1d52da14e2e337938aa9ab0d4ca6a558f80da58aa4bfc51912fd411623b9044aaf310d4b6453bd88e24ef2974c0ed25d148e603892389f83164c7e04f9981b23e627a8c0cf1ea1542e276964c921f120c487480982ee20226b8c6c51ae100560148014a0531bac8144df380d237ca0b9c1cb02e5536e0739650845f082c11744b586e612d2777c3552c01007633d8eee802b005400e4d5f8a3e357a9c1c54927054c5e28e931687c744fc1f18466930f17ec3008493130d5336071932a8a77038c29d4d5d8a1635728c7c04b231d49a60689268824706d409151b384f646ca64fc1cd2785098e0e780fb0322098a5becb7d193e42ba347c68f210d500616b824ca677163ca0042ab8d560aaa725c3b9267513e6264886129721ff472584f89e0f3c1c34354c58cce1a0aa58c2e90c2218b2a4fc2df092e18caa48c58f1f731d7c7dc8dd69e4b14aca6d48638f1e0c8a37ac52b1e4916be17894b6848306bc1c780430eae1d4c8e587330dea1f0c39b88630482164430885aea8e31834a16515f8c120d1c8af9506a8ab14acb3b54038a52536aa00d3cb22b54a6e20b929b08293c960ee92b49e4318347908f24a7f7053cacd53d5a7aa1a029f5c10b2af13d1e2768f46a7cf18249bd53e38b1e559a9ecc48905f14f2e7dc859e993f327c86053b18a7e4d329b6d2b3097a160299ccaeb159e48fc5554be797ce043450a46e78a924ce4289850f039a1954373530fa61e4ce635e86b32df14c3e289850f0caa1964373934f0c0543f603d90fd0515359e1768d66a5eb186499186030c0e364296ec6010bf64b4616a862692271834489476d80da1db28ebc57b23ad4b2e02683c8a56359cc1d3421b84e6086a94bc6191b254a561828316a50f089c9b68d8ca4ff3fc41968ffca4e31a54361526d8b1e375a928c4a12745493e0ee883ea49b089c8fb52458d560c1c421523f8d4e563a8fbc8470d5a206c3c491f6a46f08a490dc8170f0247deb2d85a0a3b7163431b94550bf9473e37d91c98cb24cba8e1c3610d99467620584b890b711c442d5131835e078a891c3052b6144262de898aa05319f42a186230dbd05c60b58171039e143a7f7c3a722a13e5e16b92e29f232b841dc8ae29e5f01349684f0581c6026a729c42b1c66458c3e0865b1ca301249684e4fa52e1b8a726c4830861392e21a92089c9311e49e54e47818e4fea722c1a5008a068a721c04b008e069a05cc0af017207da720c8411c7f18f42cf4e3d81f605b271dc045250d38e602280969c6f0e9c1f34e35acda2c2a719c605259538761a285089acf18346b38d8a9c33181c1378353055d3826250862a9b7336e47c88fef0ab23fa26dccde11b72094c7cb8559205136e66dc85591c613786a6290249bb329146c58b149baf0ee42cf4dd18d6611aa6e5c357034536b617783892aa618b26bec6351c0135de03b848d27cd358e258912a9abb073cab14c9f96fa0fd470e4c998b26177a647c6090979244e2c7862b28da167a006c05d001923761409271062521be1ab815f069e0a4c0cf485d86ce5492402c6072c920aa430594708ebf131c99c475d8126373a39ac1d50aa51c96303826f0c011bee21592ee8b9f02c48ce80eb1226119a2e2c6a9221115fe30495da88cb11cc0df87c285f30b6c9f542d181ba1d7215bc6b3239d0a660e696048487037c97a41ab80923f0a08ec627091e180200fc07106aa007a055c0e5051e4f8a00fc08f2c01002621380078c0a4c8a002c3270d360502001c0031aba001471d82b7057a094c71f8e3d2dae38e2002c0030156001472182b9053238fa002c00301560012001c0091c7e357412a8e3b001238fc0018d5d000e5b02004c003003e391c00480b7016a06ac07696eb1c96394c2378e4907464adc728401f88e211fc23e8e4b1ca6007c72740078412002405a82491ca2) (q (ReplayFast.packedGroup 6 0x2f1c4b0895f0eba18d461389410d02213c42a88590eea1c043d689011932265c53f82ef21ce480c1c284a12b72126c25381b103ba0b1c302871f0bfa1c4c12f90e1007a0a1a480c6350d0221643d686a9178e25844af86ab0d4e298461282f1070a0e2c6888901047a362467d4a6192921aa45e3875d0a6229fc17782f71a21047e354811f0cf2309c530860b12812986354875d023e194c4cb8a7f0cf2309c4b1c22512d5047e375875d12a6047c2a192ec92a70dcc31086e0929b480caa9953e823f047c4a4c6a90c32309430586a9178e2d34192c63d05e25504ab3411f80161aa44a48c2712c64d346c98545019603343548b4d06b630645e382f10d522f1c4b0895f0c8218d435383850f4e1ea43c78701064a0c8c3168633023e0b1423a87270f4208f430b49498dd6002c3548bc712c61d7431a868110b21eb44a0860b0dbe1b840ea835b01960e1416f82ef14fe181c1379707132e17fc045859912b9250631a86a9178e0bc49ea475d8d561d745c0493d8c3252323aec6ab0eba2afa49cc53f0dd6161248ec3b91a611d763558b910eba2e6c320891d0f020c4c18a810d1406088c35486ab172a14745ce86e90cc224e41e68a60923b1aac49e8b97173a1d745cd86a9172a24743d2880b128214942a385492c2e156c50189491b260d6c1c286ab127a2e5c5ce875d17361ba4330973505de443c53049498016125c31080cb2e6a10ac302808928b12506355893d172e2e743ae8b9b0dd219843548b9520f60d6c1c3838503ba0bbc501893914c214741e6493d8d561d7449e8b9a8ebb1aac5c886ab0d522e5431f863525e61a14501884f0fc6135c1d683b92b0a2e3c3ae8a60927b002c35486ab172a14645ce853f123a19e49d884ef2e2d24e61aa835714c1158e8c88562926b002c67f938104d65c92498c5930c3217f4358948c920306c49ea93d3058e11d406f921c91fb178c6cd48e98d52442a46bc00b0c0e5c1c13787250bfe196cb4d8126919f03a472d48838b26181c3018d91220921fe1c783bc8e0718d431f87028c93422480385ad2139139e23894ec8183089c6ca40b1847a220a02fc6ab044e510202ec6070bf9016e13797290047196c3924021876e163c9e58ef2802713d4218400b80be008c48088d700260084118800b018202c417e82f1044e017402d8f2925760c7c7da44cd86065baa261c3032ac109061ab84c280bf090402f44c381261824158405f80be030405882fd064e13c402e8013004237a47fc825329d5027e04f806484830bc4005423b8dd6553a101c1190281030eac085a0817f06cc0f1405180a23f5202fc0c10162017400980210475002e06080b10026008417e8231001601746de40518b5a3f72005c2030c92002c4a6893d11d219a4340884d0fda2154413884f0fee1f8c43f80511272233c26384c3232a2504ace84fb22b613a427381af01be133424d817704820782005c00b018202c417e82031262017427690dc801719244a6893d0cd21a0442787e30016254c49880bf0a7e2504b9c8939099619a402f805b0e06456c08583ad081e15cc0a040bf8c92080c06180bf0a9a233e474894d127a19a43408857101e13f449a884f0fc624e48ad91610df30eb424b91628c9324f400589531262080c32495951292030405882fd1b8614fc4a086a90996233c2c78d8d102a1be447e4dc380ba004c01082311fee3f3c6e182551f7d080e7a389490b1e1494101894d0016254c9a6860b119e363440a88212ace23f27a3c9310406253400589530dd219e42ee95c88407002c4a982031292017c02e88b38b2618647c242038a4a199c340884f0fc6080c474800b12a61bac49e89311e8e24d43af89388407080c30884810c16199c292893d0a4e14b44a088b3122f38cc32c936691671a0442b880f109e1f34005895310fe02c40288013126a5a1c25093d301ba0b7c3e1875303c205d4a108097261e245cb838419295e22ca101c93d0cce1a0442a8701109e1f8c7a9820311d13d4e7048527126a250449c915b075a458c24b862a8407017c498893d0cce1a0442a8701109e1f8c276862b092e103c1d6915b1271002e0058f53040625327a9c6c51262030c060805f00b6565427589490c4e19b4306893d21923d4c2708f20ae7313b4498400b8d8a002ab3fc273069d550e0269542aaaf181c1379387069a194432d81d50d8648944cb49ad8cbe0d1c81348c3918638ac4d690c28baf196c32b865d0bae555cb3f57378bf6180416a9026ad23106487148c391865a447105735894a12845c7554daa9a0e12b99cfc50d363f32b98c4db062a19043238f26aa835504316572f886e212ab2fc2272cbd3b9eb97817b02f23b9ab97c00302ee39faa8ac14f1c093a8e0398ea2961754545858b12ae5b1b1c85450c7a176431c1f790d09f4f06bc0dd8fa69ce301a40378e70ae57141c24695aaa5171564945572986a60d225b8c66916e147ee2378437095247ec0405721ae421532b93c6eb0c495c9626884cf00615c8e84e86292085358e3048d62ae43155437586e0ae3f071c0fb5701a5f60324b80571d894218bc305934d0a4a13f2b8dc0ff1ae55c662c581c90b015b16b6292dcae2f1bac6ba858527b21602b8ac6a91e75117622e932aae271c942478996ae23011c118570f81163862b86c1f501dd5c2e35386ab177d) (ReplayFast.packedGroup 6 0x23042fd86b7204e198c36d858707722d245c88c13181a0c1c2c791b691831b74a718ccf1a8613dc6ab482b86b61f063ae803d0c0e5b7c26d878f981e30943c1c3b91e75136e26d87832a2a2e423c1c03d099204349ca475d807a300c5c7814f11811b4e07384bc862f0b4c18b86b70c0e409c33e911b0db600f43698a7b15c2523c5a346d3807a1b4c381cc0f184a53c479d46d3878600f426d8587077229f4a478b488b0f42f485984f71f01136e5718aeb1f224cec572431785a60f0c18b82750ac2085c36e861929c6198426d431786b6097c01e826d062e198437486c32d76280c4ef92a925890c5e1e183170c9a17ec36e861909b7177c6a18ccf1aae34d427b94f1181d0c5e136835b04be0c5c3699323007a136c42f91d9258a2e54a2d8b9a89b700f457694c515d50c5e01e86c32d765bec6f38a1a850f0d4caab403d8d4e00f460b84db185e273c2c3875d050e1aa4614842b045653545438a250c8218f4577810d0452513418b422b86aa08acad745878d4e00f430286a9185210ac28d896d0eba48f49b38ffb0a261964512816725de38cc392827304e22a1c4968bcf03ba0bbc2b1916300921f022b1c00b2c3a4ba466944db8d4e00f43548c290a32305c3ae86410ac618142c386610dda4f9c8868bcf150e289457782ef021a08a418b878509b61de41d6828b00f2373a2c3c6a70d5200f4614875d186a25ac3818aef021604341148a251b6e2a1a2b1c03d0d4e308460b8c0b0c7a3ee2253d50d24150cee2b18345265d0a1e19d81d5050e129c33086a7007a1aa4614875d139e146c21586050ac60d1428a85532bf2195424a8e528ac7181421586fb0bfe164c950433b850e1d7435386a9007a30a44e78339a6ce3fec32c8898850f0ce4253803d0d4e1aa461486ed0cc21d74277833b1b420a1a19dc03d0d4e305c60583c3077234ca19cc6a70d5200f46148519094e1bb43ae856306760ce4b8291cf09de4db22b1c03d0d4e305c3ae86a918521bb44b48a250a3219847f1878f0c0e302c1e18a87077201ec6578f051af2161a253c03d0d4e30d42538c2f15de158c2928c170d4e1aa401e8c290eba18d4707810b021a28944da94ce8ac71a9c01e8c170d4e00f457784a7186a1aa4614875d1c1e043451286ef12d1152624a8552894f00f43538c3515de305c35386a9007a30a43ae8e0f0216043451281f1299d0c96ab685e281f30d54a65403d864a00f429f85250eba288c25394d501f22f0c5718a19182229f4b0b8229281a202a07cc0f9094e364c30c860b064a1d7451194d5007a15242a3853f0cf21ba44a985628dab20d4a9f45638c8218fc2b1882b0daa28822b1cacf15d2277c51e81dd1299129e5118325007a14fc29280f90dd219843ae835b0dba257c14385630f060f0c25c8a7f094e247450b44a78c7e04342534a7f943e2d3c602965509b6511a511c03d064a14fc3ae80f90dd2198447089cf9292273a48ec4a11239273e25c83c315d23e44a8d8d308ac72ba44ef951b03ba158a44cc51b08561bec80785128f0728646088bff03ba12842b1432581f241ec4af835b0eba00f437489692ada288c1928c1318562d44510878315d50c9607c895f269a182c44c83251691226651180f920f61d741ba934d0c3e00f437489690cf2254c320863f0daa20ac07c907b12be0d6c9a6860b0dd2198401e875d15ca2ba4a4881dd15c236b428d93e714791b56005875d0c82226450d89df0daa032c8ef9491139e0874b878a16944703e401e84ef14fd20ae08694308dab19044ef86d523bd0a36ac68c1481f3288c279803d0d4e2a142d3867d0b2618647198d55078612e46998d4508ea03e43708d2d0d620b1c9918617227e20ac1468d3a950b177c6a8492d80165c94496803094ff1464375853f088219549b3964c94c3146429f86590ca6143c2f98900944700f4375853f127a0c9c2ef8d2892d3363c98b85f119fd1b5611489de89b3002c93a4441801614fca1d9717120103e6193895f0eba0dd41ad803d0c6a348407c936b0d0a1eb43c4884f070e1f8c0eb844109b2349427985192c3248f40948cbf0daa138468c913f257a133c28746d596962b9450d9447181913664af835b26d61eb41c28c77007a1d7436a86dd0a7e34ac3148d1d050e12e2220c75d0c8218fca67810b062a136457140f99a42257c01e875d12d2298422080f919fe363c27985f7120103e66928c1f0eba0dd401e8a2301f232fc2708d19227e4c3c30c93e481f303e49c88133197633240bb8cd494c331dc01e875d0daa1b7429f8287185a302425c954492bf2b3c4a4c6410c7a089cab0444180161d741ba837306b600f432a8653268a1b6436d93671446265c9878c09150a106421682ef00f6032c1c287a50f9a52bc2208c2d092e07d4b0c49418c3214c2480c53f274d1e3e28d9288894f13648be9616850f146c21586050bfe0ce4361411fa316585a01ec9490d522f1c3208635007a1984374934d1b260d6c5a68287023e356c5308385184a4b343d38d3f0f1e16b4191411f8d522f1c4a4803d0cc21ba49a6811f050f1aa43ae82df05de29fc303826f132e4decb8385ff0b32113c4ae411f807a1aa408f8c23178e25246c9835b070a1ea438086332b720a1c2c985e2850f00f408f8949269a1d743028d9306ea17eca8c854c807b2524354811f1846)))) (q (q (ReplayFast.packedGroup 6 0x110600590f68063002c0184333801643aa18bc703007a110419984410db61ba43308317007a23845e083b91d222b3a220c44111fa1f0450781dd007a16ba507c03d249a2ba24efc1dd240526d60ee94f491fb1b6c2778d9b0bc620bc1ad9296905f00f48c0482b89de23f2220c6db0cc20c5c37489df11c200f4415886110821fa440791692abe00f41dc8f3b088255b4292882e90571b6c33083170dd2277c470803d0c0e03e441583b9136a52e461149df93be1b6a501c53f12d1277e290803d102220d44b6849718e925fe4209169264a512410e810b0482270416f9596929713644cb488384525a4a3c7c53f26cd1d8e00586eb2b49157689f85da8883301c3af8c1c862f0c5c381441b892e439a199c8610fd2283c567810d232a2f1218bc55d0ec600f418b8a0f0d5a1e24b108ace862f0c5c3b1841b08820ccc3b1841b007a0c5c35687890aba252c3c78a1b2c422b923c7c03d0dd221843f491950f1e0434441478f807a277c3c78aaa92972ba4b108a1e8abb106c37483330ec61574330910f14d200f4a218ace8abb0c5c20d876306661ba4330910f0883252c292803d1022202c41a844106b6364c30595490c5a2a041c1855c929741ec1ad844185e258f218bc41b062e0ccc33c851b09de1102262d30b0a250cce20d8317007a0ccc29f8811101620d42628317066614fc292803d10821f94408880b129620be3af84fd18350cce20d8317007a25fc408880b106a0ccc262cbff1786280c6084333862e106c4bf803d269a182c408883506662f047048bc886670c5c3b1841b12fe2874600803d108e1f4442f91d910821f9483d835b0772504426e84c50c8e0ccc0a585170a22106428e9235105e05dc50f4a1d807a21043f2875f1295280e178971c92ff1ba4277897e88371d8c18b841b09b6280a50bc00b012627046d393130336069a501cbcd007a217c8ec8b53139f59b4872814b04be473a4bfc5190a7e25fa20dc9cf083525fe220936d0caa25fa4e7c9cf007a302442087e50ebe307a4e7c03d28ae21043f28b470ebe2d2a4dac3b9272e202c41a84fd2aa238224b6c4ef03e235ba4afc5932c25235630296429183097c2fe43178e061b6c18b87631182235401e8a69159e253611491f691ab00f4356878911aa340451e48d5807a55aa460c6610dd200f488788c115ce507450e48c18dd210cc441814f099200f4423885f27f61c043fa91d90a4a4cd49a6907b0c160d6ca16862d26be0cd415a8acf11aa4a2c91a48838cc2443c3e0c03d249a277a3c7c35d25a51d8e01e924d157d1b6e26d8aed0c0700f492644db807a515c79f86da88373054b198ae2865f182404982ae862f252c381831708360cbc33c86612ada164c28481cf2776197a20dc78f0f820cbc4604317862e193c32a86590cba106c374876309b655b430c96df25ea220c1d384910039136e4a5803d09b60c5c26283b90c0630949f995088837106c3c7c5e90f1d1ef69d28f428f1f58dc7e0911725e9106e01e878f083623023b1c6552b565cac976441b862e13141dc803d28210c5e18b86bd08361ef42c996df222e1d8a3dec7bd129700f4415d24d15c11ef61978703807a136e9268ae2865f0ee41978c252a1220743f4915b1831106e18b86b90d661af420d867d0b261864b6f86e1222e58ea20dc03d0f1e0c5c46085df078600f41dc8f810e060ee426d814f129a106a381cf3b1849106e5108521097230ac25090b6862f0c5c20d86792a321c0a3b1c6610cf2186488296351b251c0e21883ab0cc25a5a20dc317222e106c60486db0cce1c0c603441b862e445c20d87038bd258da20dc03d0e0600f4415832f877252e218bc31707ca0cbc374841b0f7a29ec3b18c068f7b0f94374841b007a1c0c1f2860314fa304c3b1c03d0ebb4ff44234603877200f49e445ab8c3e4d3220dc661007a181c30086c30b1a0d5c20d8c03171e2ffc6038ae118021324182867328c5106e2d58c0f183253c4263841a8b5700f42d58b9118262b8c606885f060a132c77d45ab89920ee420dc03d129a2bac510810d1e4d0cbe18b83e5007a1e3c1f283c3007a0cbc38143e58b261864301432f807a177c41586c5007a13241dc90330b0e3e04859841b09b60cb419790a50dba180c85f858d0b320b043b183e5216216ac3de8fa889b70ee45cc933b17250c5e12f8317123a136c33086e90cf2364c83d94050c4217bc2fa852504ea1b0c32f835706021d746018b8f15c2545450b475d807a1c0c4a5875d09920ee44a6803d27f62e624a6c03d1e75252e01e8a1b1432288442f84c71295136e18b891d007a136c3c7cc09298a301a26dc31709b61e3c48ec67d0c3253bcb6f478f807a1e3c415cc15298a304a3c7c3b90f1d1ef63de86168f1f00f479d9145150608a457544db84be20ac3c7882b0c0e5b7c01e87030c0e5b7c12f84da9057181cb6f882b0f8330243e08c069057181cb6f803d0e06181cb6f891d0bbe0f0c415491d807a5bec1ab94c5144120ae30396df007a20ac460cc150f82304a415c607077234d42c386c30da217ec2c691431bad1f0633386db807a1a0a18bc25f06b60c5c36d86610cf21f047f2478f98062e3ca8a8ae08ebb2e44a8a8ae28db70c5c169835b04be00f43ae882b04ea085c46086db0f1d2306a4486b72dbd1b6e16982750b36085c1e1803d0bbe) (q (ReplayFast.packedGroup 6 0x1106220858a8da310ac28d932f0a2619643688e32a36f0d748c04b6fa36e2dbc3398b7aa36f19d433b8c64a323146429f86eb2c3204f42c04a638d521aac5314e4d8962393211dc6eb0c32592449e823b04d246428dac0b50981436eabd88409f533ea418b428da1b60a325e6c4ed179946ce35486ab170d46462a28376a31f57d487a81cf0dc9462e2fe85ff0b3210c2607cfbf00ea136460780309743125496e4899974e392c5d0478f8a7e29843c788991ce145f6a94863527ad2de65bc8ef12d6d457e40886ad0f4a1e6cb20514780f64eca890c0ed2241450e1a4837f22770d240e6834ea2731bbc47e81a48bd7166c2f55123985a1312890d50d05f52ca6594836d06ce2e0a594cb2906c22cda88dcc751e91442e89d84688bd713642f580751f7d43de094813e877f0efc302842909625aca879c1630a3a133c21785149773032487944d5908e4864a08881b09a92de65dc8bf706ba2de285dc0b5016e189a2f5c4d90bea17ac05d90ba90c719c4365886310e543ae353922098a71a9c3548c5296eb1a9c3548b74a1bb0e8c1ee92dc975b2eb4ae9836106ce2caa86dc3b5076e30e2864c5550b0542fe2de85fca17b1aa43558bb2a17716647df91470c4d42ce21492ee9aff0f842c98d7e9f7b3ef47174a89876a0edc5444fa98bbe3ea27decfbd0791429624384bca0f30b2ca52503b84a64082712c4f71c4940ce01683c8a01f0edc9c24ff7890a1302717d0bb21a20fd47174fdd9b9240041f990049fab04742fe4fcf85aa09d27e1cfbf223204742cc91469f7f17f42ff807709b13706a7294f71b8209547e64fbd873617622dfc5bf1fdd3ee621d9206800700d401980029be3035c0f3468f8d1e37c498e8df69f6b436c835862921a13ea66fe909507e642327c2d2cd27ca4d327c0c8210fc137c6a7f83ef1be120f641e86329ea703ac25f4f478a5636b27a1c84710360edc2cf864328213cfe94195089e530c5c5774f27abe657948f24f2196561ef45944b7196e21a02782c6811c13213c42888171c8124e628c893893270874a0644fd89423824b4384fd0c66264c15d81b323693bee03a8071055d3bce18194509ddf0874b204a2986ba461250cca2914560f4c50c4eb186ba59b40bb91f49d47100c2048ddf207e599c81e4a6f85da29ba74dc241119e0cba748c23d15b539c632a8d749cb7095481d4e539b4e29ec2bf4e51844e089451d4b9d973a090264fcc9f163d383eac28a54982f0c5c60b4dc7810e032a0b2c60b0a7e52ea012c02502c933eeb428cfa97ff1bac5ff4935a8c224d26e1c6692bb536de33796009b5b19b47904d8f819e46ca1d4c48d0751079606f81e490b7035c42d496d8a4225b25a3c06b1ce1173e04485ce867b0cf45a34d778dda5a7255fc071157d12d606284b4887b0ecc21e486f861e21ba6adc0dd2da9090e0d9824287530ea4b7241e583660792482d50f120935563559440950f49045434a81aa1e2a025c9c6551725354691894949a8b0d9c83c4d3f90b21eb442a870105de519ca9f4a1d86ea0dcc50e4d3b96e21a0a699c6b10d6a0aa217fc29b05fd34c6265853327f534b60e692249a57197432b94a52df934960af80309683105420b83df079528960b38a250a26197474d4a2582ce14520b2c353005a005c5408a2504ce05940654b2f965e2d022ebc6510bad2db63338b6c9a335bbcb604cfb86aa29a4ac54cd5860604341dc96fe96db19a43358b6c98ef31dc1544cd381c60ab24dcc9b910e1333e22a83c2999b19a43338b0c99935aa496786de9977093c65d41a9808e012c0d44cc594fa06a2661c09325d52f365e68543170132fe5c5850e98431ac46104cbb84920b2c1544caf816a032425f4c9f958e0d8456c4c99839a5b4263bd2d5055931d605b80c703ed30d60869188985f09bca3b45618ac217fa616c0b32a7130a61cd94d0984b0aa4b8882ac98471184728846698431af42c54147a502051a1fbc3f705152f3627686eb17fe11045e64c1fa3c633349004b818dd62e0260ec6a72341306e1a98cc2983315fc6d3804f2d41285e2918a16982b09bc1a64c13a46a582c8c34c118a3e162a607c42f0bf530361ab80930a460692605c529230d301e0a78c0698130bc4ad04c0790be47644244c058b264efa601c52103e2068c0b981429803186c30e80ca8abb15749914bff8a8a5a525e6d64b01952e065c086de978f16342cf4bc58c3232048a89636978702d48904bc197822f0c21b84351d612f0e83e843b1d652f0675a908f087241fa5ced49f1b4d2e6e1149122973319e45c0934c865f0d5c1974b97a4be0aa25cad6731fdd2e4e32c865d2de12e460e695128ec714843b1409b81ca026a005c00b19892e3e0058ea29717002cb924b8180165c5a5a9c00b231d2d3e005961a930f002c4c34b4b80164f625a4c00b193d2d1e005915e95d3002c6bb45958016165200fc00b003d2b8e00591c68357002c0d54ae180164eb2093c00b024d0be600582f8957f002cb384a87801659ba542c00b2ba92a0e0058b8a9503002ca90419b8016066a53fc00b1ddd29f60058fbc94f7002c7e144ad801612b2259c00b096529a60059506944b002ca884a2380165212510c00b27d1287e00593c2943b002c9ed4a1b8016371a507c00b266123f600593788f83002c89c470380164962065c00b0195) (ReplayFast.packedGroup 6 0x1b9c33586811b2a087421386f9099a0434ac293e928ad1b9e33586812b0a36544278855043a205c38084270dce3cac4e846e78c0a10ac37396df075a54244e946178c2e0bcc4368613232e1e8444784cd0cd61a0442787931d620434a2b86a9174d223e33591b30d051e86335868110ae203c4278793099a04343c787a11d6218dc1d6916313e22ea23d0d4211709185e436866b0c26465c30b8a070d05185e3c7866b0d022154380945727261aac24b8a090c56182c9e1916085e721b433586810c26465c44782f30df219ac34088590f5a21343f688550e02213c362843312d6204410e86a90c7e109c56b88e511c62914a94953f21ce480c1b1836508ea037c0ee94d30fbe201c3d084a90a72185c8c98b088df321543808e090dcf10ac28d860522c6373cb08849701ce18ac30589170dce17fc2a3921885e7223c436866b0d0221643d688550e02184c8cb89dd05e6279c35493c885e718143c7842b06725b7c4e489df21ce1be4179488f90da184c8cb888f0cd627cc8c1868293e719ac3408857101e213c3c7863728420eb45638abd22c627c60ee8ca0911f21b4a1e89da90db223cac28613232e21b44f8952d043a27cc2138a590d524bac70744278c0a0d4c1378e190122022c859807114d22a0489d8a1d23ee109c2ff49f3a32e5614786810d067229524f8d1971396250419c89fb13f2199c795486d93e6184c44789f1232e1814786810d2cca2d84355814f0d063814436952693e7184c8cb860508565b7c5b68681109e223ca1096651e1927c6b3b89f0911f184c8cb8aa92cee2a9c4478a3712820ce46668f2b1565223e177888f15661aa4976488f93b21e3c55a81dd0f4e0e2a436c25f2c89184e8cb8613111e21b4ac289f31b2a08744eb8a9893e7223c353945693af0d4c13789571c3242cc038809114d22a045dc8abe90db19ac34088511d122b7c4368a4d067258c458c486d8d022154380884f102e1814a9f93d921ce182c28d842b092e38cc4368460911f184c8cb888f2b0a3a2452e833916ea34ea447cd4d268a2aea309ca39018228e44eb82770c26213c5b8461396e21e044f988590f5a184c447917d2c422da2447d399166521b61d68bc68c271e4c3c089f3140227c44ff888f070e0e14436837b258a478c06e82e90366184c110876c93e72d1459389f31f3e043459c4a39a32e3534340884f109a21443c990f11472293c52f8bb51081297e21589cf159a56cc9d88d80949f2b7c55e96c11a324e9c0a591c894733534340884f28422a9a4ebd1970cca1a04427884d10b21e043c990f10f161eb451c95852bd6293c2668a5f13ae3ac47448a6693af3c144eb4a5f94f2297cb168593274d293e52e89cb14a23c9c5274a398cca1a0442c87ad109e465c8158a630f26502c4e78a3910ba2b32a05d39915bd40ae5548abb154e40ac51b53fd81220f2268ccd1915bd4fee343884f290638049f4c6a915254f6e1398a80a787149448b46658cca19ac9e18d4ca7b31a044278ef3ab0a20443548b189c130eb47044a078d52281a54cca5d15323bcc4eb53c9a8ae27629e1d58514b9298e408940d230608a45315393a72638229d9c26701954ec63058006a75b182c298433988561c9402d865906714e9e8f5884f0f265114198936b8c16097c9df525984de14c430e9142a4930874a96519782ca08744b5421b861a086a8bec84f10b21e043c987ad1e4d457643c8fc68f4f1e943d39259102127ae4d8919712ad277e4f58a4913be2c6a4b1c60d27c505968ae816526d619ac340884f10b21e043d694c92646258c70c895701ca0b7c924917d0709258e4b18a3ea6d758cc55651dd89ea445a8aec165166e19ac8ee8ad082cb18dc1dc8e892c6619fc1938aaf0cd6515c34086a91a522c1c2f0915d02ca08ee4a0823aa5ab097caec517d86b6306a8aec66b0d0221643d68ad325aa2c044f181dd07160b7c4ab920326d53c166ca83032b4209448ae46379e0a18dc31a942882cb21543808ad3160e290457f86eb22fa0594a9f53959e562bca9c2c6a710814c3e2a3842d261d4e06995840e9e1b3c3431a864128150f9633e83e48437166c10d4a1786ae285a1d4c659075142ce2cc90b298271a9c60953798d52566a979c66f28a93316a828cc48b9f148c2e7492d8d563cea19dd2f312590ce619d83389e4b19bc792536d8b26581219ec07306792afe0728abe95132a2417952d5909e4b5442787bd26454dae51f87bd14814d163538682a66f1c94b898430a66319ac5b45323a8422b0298ec10d2a3d305e1dc83b5182d4c5e176828a953f3a2454f8810a5eb59cc98d52f380e601dc2894cbf819607d40a04a7b94f632fa8fdc0d523f52a7e3548a9e9b032b345648d8115793bce3358ef2a5db545c34152eb821a3c3296ad42115854b4e7ec8df904ae410a94bcaef093e2bea503c6ab140d4a0e2158e330a361c9496e8495018e131293ac6c10561497e0e780ca829305240a281c50251496631a933689c710ac71992dd21761224271524f881213ca920c6a915fd303e6008c0e91ab580c7e943e58b2623541f24931815e02ec17e944e87cb164c32f89312e560f922aec5930ab947d617891f4a443109c065521d93865aa42ff521984e2032a8fbc6210c3e032a17fc04705fd47d61768a76a39f09441914d7f87be35fa8e3c2f1249d))) (q (ReplayFast.packedGroup 6 0x184a051c4b304de2eea020c63b17f22dec1b2835b16de1fa46358c6509961bac2598175137a1e4432b86e30a4a0c0c35480a30d5a217c8b988e907321e243fa831309f607fc02081508fd30d6c2598bbb17f256f432e8b7b2b3e0d9c639463b97f214842598bbb06aa1fa46358163139e4f5c551923503ae533c722810b126a45cc31d85250a7e461c63949cf89662eec35389cf18e5457e5fc8aa32b4e0bbc95d8b7a8fd31aa48c08bf889671fa4259835717f22dec59086ab22fa1af46aa821d22bd45f65fc8b210fd212cc5bd835d06ae1e86355885f246a1ab48ec81d70f4112ce5198b2109663162317c35b0dc61b84292860b0abe0e0c31747e995463bcc59047a18f121e82259c10d2c421e1c3f4919518c90f0630484b30782394a8b0c67106da302a8aed32904461e143bc93168f2b54bc3ca513b8d4e507a89ac4450785447606b92a2a22b4b64600510ba2161bb4773869d0cf64f92885c6ed0b02147c1e18b7d0b06445437685810a3e0f0c5be910aa22b00f40eb85aea21700f49268ace9e333c6457750dd89d62e6243bc52b10ee4e2a864c50b12b940ce01980cf206542fe1c8843920673924ac1807ea0572b641778a46a03713d42a54ffb93f6143a7ecc2272cc1331e6639376907719c419195cf10753f0e176823d23de4ca2572c03d249a2b927dec88f266d1b5691b86d48507089c14187778eee45a440c94dd0c8a36327d9c6072c9215766b0855c9f5f0bc49ff4fa3ab524b7a7cfc3f300053c9e3d687890f363c9a001c00300c9395e72b831f1d0d3e7653483509f2f0164037847723993e5638a91cb0e6e169c2f04dd18d6237426fdc519219137d68848e0e9b2f37d46fd84f71b2d3c16635823d16e5374e71792911ba5138e28d86052506138a5d3cba726d643fa011c023270d307e1788c1e944b191496a91da940721e48e149cf8dd6280a2a0c3550a3a181421589cf1ff628943278659222a1502780c3b528ca51b42d24ef3844635525cacb9522a136762c785b0854b011c6ce94df054a4452774c43b223a1cda773c5bb27c93b9606292fa81a7034cb814ec788de10d48a44eb786864eea758c7af1a2d11f6036945e801f1cbc3da84e108fa003c18e4e9b80720194b2780d71f293a3e269820e838f071c0e4907a874f0e9c6644e37853a0bda537c2f114dd383e6c98f9726993826064922c9bcf35846c482a69b43005c8194d81a63610c26bec0b525c935367178b7d0d2238da69dc2cd1b253466a00898b1b25334e95390888dbf4b349f286de999b12243134ca1a00211f48044c179f5e3ecc3148f9c919f0abc46782b098073b9c7ac8ee7282a3b925e3ccd318ed2ed62499380976314a48bf943697531a9c6f349b98cc21ba488746cb93721b2a283c5070a992e9ea09954a930f122c4c34ba18b26364485f4b75aa1a3f0a5b8c607085e27ec19d42ab85be0aaa5a2cc59021a28ca120c32f04820eb416492fb1b4d2ce652c9410966750443219428964f089c5244a9f844e08945224a99a21612e226ac3b709a9299e7a183b714b1298e1db8af094bf1a9caff4a5d8d4e51c22d1d13f07c611a226ac4d50c7a18fc9f985a294b318f431f803d27964f3a527cc4907723172526cc172ae928e69b38e330df64cbc61681cf0015287660085d289571814215916309564b7432c932f26ce073c9834a0998024efa503cfbf0c02123c17c49ff84da0cea4f9c26b2c51277e38e8d7293a701d4b6c46658a4207c492944db87924b2cabe44d98a46023c77443c18a46023c1e043bf85e60efc4ff867f064e277c84d43bf93fe199433f83bf096217a4af043bf93fe199417981f10cfe304435a89d109b20efc26d85e91f791366179866513fe07c460886eb28a6160c35a89d109b20bdc291867f064e08b484d8fd90d0e178442785930fc6281c4f989d2940f07c41bc8c0320ea3e8c0858bad286e55624ffc66509da19fc2f483271a5238024e9c6f91b42274a2a0c605226a17ec9778089001514f60af834e89b31814215853d0a8244d404480cb2d8a196426c8161265d27ee5d085fa8da310a4018446b81260d5c30285231d360cbc12089c1034a09a413692fb01f60bf4a2c949b08d51526368854893f3057c7df466585e61994049867f064e277c84d89f90856373c2bf840509e5277e0498277086617a44ef83ed1d6e481c6fc49f985e619940498605140e3802332c60505e627e42158a092dbe19942a489fe93f327e426d8a091afa18142c9867f064e27ec341867d0c3259146908d610bb5282633f83270bc234a45b68682940f25ac10e8e190c7e1aac354809306ae2e9c80d8bb093ff1a0c74486ab159a5614533454986aa273c32c854893f71a1c4278e891de62a7a4fcc687109e520c9fd8e012b0a4902368c6050a460d543689311139d1b460b186d0867714748e0833a8bb7176c20185d2922f164c48b49f382be04540d143df87be437206cc0e101b237da4f8c88f16a5277e204840b1b4d274e64093bf04e600c248bcc01122d274608b957c939f10acad749178c0a4efc2fd827124411526291842b1c663fec512854891c7148c215815d0a25223e0178f0090db47dc60d47a1a3ca4fac9af46f9a7b629fa373ce8f0b5a3b1a30bd6451ac23f02309c22921fd13364e78e330f36182c8ae42f3a32e184c43682f30c2e) (q (ReplayFast.packedGroup 6 0x34c802822f10a63fc415a86fd0b4e42ec805900708120c5a429c04901ca48446de48038c5228ca370c5f720190f560718f93036603947fa805901a64014239822f019a1b8425486290866402c80685f71fe25c0c40191cb07a9200e1c78fff200e0124204939e87ab08bc069900501ca3fd4314900d08e60334254843301c63e4c0d98dc9016e02cc1ea885309c2169c79685f721763fc4362958f100614e427a929f08611b860718f931b92034c802822f019a26f40728b20883f402455189ff2006107c74380e50dc23fd220fd009083e3722590cff505760ad4519ca332019107e069900508e608bc06680b716421c3c3ef841e964308bc7a849ff81a64014239822f13fe1f6c3ec870b0f8a2c847fa80e5126a3a1a590c2bb05be577c80680d3200a111cabc8ffe93ff08bc0699005019a12a421b84351d0e3ffc0728ff5057627fa551c0d3200a402423d8e8701ca038c6e48ff5154618a4370900d2016400c2238ec71ffd2a8e6e48f9301a6401411780cd137b014c3ed87d70e16090c00080648dc3034c8028629201a4784805447b81a640148048473045e033405b80690dc23cb402a81bd0f8611ea370c06901a640148048473019a02dc05a80af0dc23e4c92b8dc91fea014c551922b08ca3d7c4de8ffc93ff4034223900a937b04046e480331fea08bc0699005019a57747a887090e2626f431489fe954708bc0699005019a1f5c25486292bba27fe21d900d088e3ffa442cdc90066014c7fa806901a64014239822f019a02d421b91fb095209dc13d87d71b7a3fc4915846527be3d7c1a28ffc8dc301a40699005201211cc37082431107014c6e446e1845e034c80280cd016e11ee3eb841f895210ec7ff838da65a401a117c22f200d0b8e77581fb200508be11780b705c64cb47ff42e381a6401414ac3f51b9108be7ee80d3819a33ac07680e701d63fd47438f931b9201a4019805308f64034069825700ca3edc1f689ff2bba325c14a900128de1b8411787131fe244d415a900308ee1c7a14ac47b201a03b47fa8dc901ce3a1c06995dd0066033403283ed1dcd034e23d900d1b9203ac7c980e71d0e03b47fa8497019a1c1c384870b0f5e1c4c44183ed13fe0b8c7758aa32012034c1fc8fff201616ec14a9363071a400c21c8479083d034e1f68dc900a600cc034946f194201346ad80d31ffa3fc45908fb7110a498c219817502f245649f88f5e96430f0c219920f15c309dc0404aa39b92401c019856b154651bc026900b233a10cc44280811f6e09dc13d920f1fe12a8e1f68ee7201527fe4ff900683f705d40bc8f5f01f607ea540c27b146717dc7f84883a00e11ec8068dc901d63e4c0738e8701da3fd424b80cd13fe0b8c775888307fe3b9caef42e38e1a1d6438487130e0e014c676817d1b76078c0f08d8f05c63fc42fb920902ae400a4ffc1b303624024ad88ffc91074004386875908f640346e4805301d63e4c0738e8701da3fd4066888308ee3284801856b2b6235747fe8f5f07064bda441c70700d2356c7fe95b1201214be007812f1e5911ee6e480e71d0e00cc066888308f651bc032847b200211fc4ff900901da3fd415d8dc900a6039c743806901d63e4c06687070a5e1f0c0d68f5e88f7401c4ff900911063ffc0768ff501ce3a1c05b80b307fe4544b5f913f071a13d4801847b087210743e4871b05da4c824ffc0eb1f2606cc0738e871b9212040768ff50576401c4418fff00a63774385900b081624d4a378dbd2dda44fc801931f04ee468a49acf511b9114be38487130e0e220c7ff80ed1fea0aec6e4805301ce3a1c019806901d63e4c06689351ab61f0c7fe81af1e5a04044de84392006142c297817302ea363c4e7c3451fe126f6040807f04f605d49f88ff0926b02cc05a80af08fe11ec80090032932142c25691529107401c1fc900108fe03b47fa82bb1b92014c0738e8700d203ac7c980cd080a220c38f87131b7a1b8602780330dc2468c13b808108660f0a441c0eb1f2606b40d787e99ebe1c0e9c88f2c8dc30f1c965843306423baa31fc6e90cf24d3497186e08c7711c406d84a90fb6472c38596f4896732f436142398cc21ba447040a38126373c259842b0c1238ccb8485ff0cb2196c326865304d24cbc0518ae10471184e0d3825f203907fe0b1826f03fd134634d905889670584268932e8483089c7d7422b8b42167c10e82408307181c1ab82b1251e02344ff4181845a0bdc7e84151943e002cb9040a38a4615fc381850e808301045198c59014612cc5dd815116422d14a509731075a0edc6b68c310a3e12c46b18079030606040eb814b050e16220a8cc6d008228cc62c80a317f212cc5dd8b21168a2deca238f030f0e0b7c3a6970700f23d02051c04114662a8c62c8b21168a220c31f86412861010659084b3177601040a880a318d643cc0b1851d0c26311c5518c6d06aa08a48af835b045633ec20c8d6d1c86550c6709478814701046368613188e12840a88bf915460bbc051461389662eec020815117f22a8c17783550a9231ac59095a70d52184c88986ad04be0d6c3c4939c87330d6c540415189662eec13781510d5231ac28e816303ff0a1c67f4151a49a2c82051c6a927450106590863b17f20104639836716f5010631d87e918d60d6c2598bbb06aa01041a480a31546097c3548bf905de) (ReplayFast.packedGroup 6 0x37247fa8f932b1e15641c187591be10556045807d02ea28547fe8107016605ac1a38ff101de40240df80d3200a11cc0668dc900a628ccb69407d81a64014077900908e603340aa8e8703ca3e4c0748dc91fea401c15c81331e5a01f4825838d1ebd01f6019805300d21d0438b80ad05c201f21c6c0e91fea372411785b310d10ae60779009037206f43f441e582aa3a1c069900501de4024239808b045e03342ac81b303ca3ff4b158f2d03fa3ffc15c8537100e1d6c0f142b981de402405b84e1071a40020fec43b2b0e37320f2c0ef201206cc06990050ab2055474380cd03c603bc80481b301a640142ac806908e608bc06687530eb61ffc3ef853909521b1c21b900d200617dc161847b0f860164800415581a64014077900908e6022c11780cd01ca038c6e48ff51f26014c2ac81552c563ff41c182b903ca1d4c20f84650b12251a0aac0d3200a03bc80480e31f2615640728ff51b9208bc06680b71e5a44c43ab87530e16003c74d83d5200218a47ff92f90b764032077c08b045e034c80280cd03fa3e4c3b580ef1ffe372474d80390e0e1c24386873b0e261d642df8f5f02aa373479881e31d0e155c07291531fea13d41c181531ffa03dc36b415582aa3a1c0fe8f930b7e3d7c0bb8eeb011603f41ec96ae8b7f03bc7ff822f01a607f46e48e9b0e0e1ebc1ec808b200a02cc083816d1b5216fa0aac0ef1ffe08bc06981fd1b923a6c38387af07b23e4c0459005016605e40aa8f5f2006041c0b684f51a2d0f661ec8f5f02ea03bc7ff808b03fa3e4c3b5822f01a640140668dc91d3600e46d887070e1a3cc4743873b0eb203940f18ff50aae0e0c8a98ffd09ea58ac0a980f71e590f660ba80ef1ffe022c0fe8f930ed6196c32b865d045e034c80280cd016a33ac6e480531d3636c43858e8701ca0f6404380891fea26b4a4c8ff1200611bcb81476b836206bc7fe86d7ac563cb2077c0ef200d05560be8154856b22247af40ef83fa3e4c3ea900101de0394024808b1b7a09fe10682308467040c09441fd84663ffc05780b7016a28847fa80b3141e3a1c6e4808b0cae197411780d3200a33ac7a887070ed60ad4219843720060e748648f5f04fe21a40bd8eeb01fa01340188b53042e3edc0fe8ff084ff022c05a80af04ee09fc13d8fb71fe208340278a6904e90ad611782b4846702bc05b80b514423fd40598a0f1d0e372404586570cba08bc069900519d610ec36b8f5f1b62481c0bd827704fe3bac7db804b04651b5e05980b5016e283c74380d3200a10ec0578a211fea37242d9884b0e22401c3d7856f22a635742dfc4f50b7d16ce045865b0cae197405a8ceb04ee09ec2d945bf9a2e400a2d9c9ad1fe10f566e4822f1ea23a1c07295de86bf55e480142b5a40e09dc13f827b1f6e3fc4027920e83f711bc801415583f63baa045c08b200d047671e8f5e8117022c74383d520020ad46e480ef023a034c80284710a4a08bc0668ced1ea21c3c3ef93c50951047615a808b015e02dc05a83d5200203bc7c98a211fea10cc0458e8701a6401415a843720065cac05a8ceb0c52402c80685f30bee16cc2f6865f0dae0472077ce871b9200cc069900508e208bc0668ced03ae28cc07787150e7e1d5c3e387db05be3d44383852d1ffe05542549269086610dc171cf5f2022400a0aac06901a640142388059019a155c8a984f505c610dc801850b1ebe05e40d681e102aa1f0c1af963c85c70334059832100fe4114171452d9ea21c243d887070f6a00cc21d93bd06424e6c43f408b87aa0ad407283d91ffe01246de900b08120f0c045968c883f0e0c4998d5a87b3038c7c980e51fea37240699005200211c402c822f019a00e4a7680650b4e1c1c38587af0c5240349508ffd03625b4cabc89351fe10f5615a80b719d6402c20185bf25990ad605b8ceb056a401c1ea90012016100c77383e91726452a1eac0d3200a402425083d5200602cc05a80b701a640142ac8f93141e3a1c0748ff507b209ec40143d9816602d405b80d3200a15647c98a0f1d0e3724019805301d23fd48038473045e0334425871523965774173919b0a5a4ef41ec8fff0b4e10242f143d581a640142ac8f9301d23fd405980b5016e283c7438dc908e608bc1c9843705da5cbc38a871123961ebc43d852708390ad60699005201208bc20f9001056a3a1c4008f9301d237247fa803307aa400c44282e123f50f566e480e91fea0f54069900508e608bc066876f09521f643898a8110951dbe0748ff51b92034c802822f086610ec2fb8fff1fe22c844ff876e96430e740fe8de51f6d04ae0958f2c900301a402c80d3200a11cc06681b310024734551ca331b9120064008dc8926b17dc801480183660f5430580d3200a11cc11780cd016e33b451987db100212a421984370876400c7ff94ab0bee13d416185392b2214da1eac0d3200a11cc11780cd07aa400c1c984371e1d0f5680683d51fea03a402c893507aa3fd40748f9303663724069900508e608bc06680b70c2218547748fff14661f6c40084a90a7210cc27a94aa946708bc4ffc70b1ea124d67c9806901a6401411782430e0e24d21eac0d30c52401215ac41f20024024069900501ca3fd41ea82b510a718a480642b5a0063724069900520121bf415a8ffe8dfb3b1c3ec87c52af10ad680180e31f2606cc0728ff51b92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc09c8557052a593c9119148807f04e42ab8175007e3a1c0cb818d1f263d7c0d6812b1ffe05ac80280df03c606163ab870b2c9e37220b5c12b1ffe00fc74381971f2606347af81ad033a04e40ba855700fa33ac6e4803901ae078c3ab870b00ca0fb4a379007090a12f422d83ae825700fc74381971f2606347af81ad033a01140ba813902560fe46e4855719d6035c0f1875902d63edc12b8ff5200e0a841d7416ba4fa115c67596b905260a947fa8ff11942563a095c03f1d0e065c7c9818d1ebe06b403581750272155c80280df03c61d5c3ad870b0fbe04ac800805908e24a8c6e48fdd238a05ac1738fb705fe3fd2095cdc9007e3a1c0cb8f93031a3d7c0d681390aae05d480280df03c61d6c3ef87570e160674290807d025647147db922f1fc605ac17f95df07fa17a20b5c433089a07ec254412b873600fc743804500e20fb4805808b2d1600c201fc1390a4205d42ab8079007e3ffc6e4812b1f26061480280bf07da05ac7ee86b107360f8cb0f40bf819e3d44171870d20121d6405f4185830a3d7c0c7803f1ffe04e46759007080a333c1d744559fe2363c7fa418582563e4c6e48033019e00fc7ff8079027214840ba855700fa052c93481a50eae1d5435a870b0e661c4c7a8807f07da10cc0b58185214a16120c2c1390ad6587c804812f07363cb480080f7063905ae290858b290e1f547ee412b807e3ffc0ba8139030a07ac7af812b02d63724067805300d24014805845508a611c4237900120060ff489f4455a00a372406787110e0e4f347a8900307da44fc7ee4453836a1cbc39d87c323764f1c159836b06520ddc7fe403f807e09fe0678dc8807f04e4803827f1e5a00fc1d681750aae01f46e48db1200a15ec7c991310eae1d5438587131ea201fca37900b0866107e24291e687b33d4406792f084ff04bc8034139827209fc1ead00b0816401a1c6cdc91ea2577cb4f91d31d0d04e609c900685c7037c0198f510e121c34389875900fe4f34934843305c50d1e0d980df0fb61f744de870b0eb23d448e28df11d0e0b947db91d31fe904e613f813920020ae6201900a827309fc09c82638812402a09cc12f1e5a04e47c990051b92216c270900908e2037c13f83ed00fa33b47ff80392c9e0e3ca7687070e121c2c39787130a5a3a1c15c8f5f031a098c6ae94a324de38e215cc85b09be13940d7805301be01ac07b91bb0de60c242c888430ea21e34b568322852b01f4219843b1c723a1a13fd00704fe04e47c9427f857201f48038dc901ae09fc7ff803924e644bc0978f2d035e0a5495e900128de0194572870709c21cec3d79009202610cc18b93072d1e073c27a8f5f209641140bc900308963a1a14ad007057204bc796807d1b9209fc7ff8039021633b480282952c9e2b9438387090f620d1c71c843306be400c89f900110fe137c8c4435f8f5e55e21a3cfff200a593c38487130e0e1ebc6768e870a5a400489f835e8573372413f8fff02ea0ae480283471b623a1a1a3c29502ea06347af806b035a037c03e8dc900a600e4b278f310e0e1c343ac81e309361f0c15982e9067f0bf47fa42b980fa372406b83471ebe0cfc15c87070f5e449425c84c1121e40242429003200210ccb0742b984fe3ffc6e480390572019219fc27f1ffe372401c8175067d0d1e13f8fff1b9200e40ba818d067f3a1c19f807f0e2a1c2c15c8f50867f01f4219843927f235f45719002857309fc7ff807d052a51bc7fb900484ff401c07f9001078609fc22290030726115c743845508a610cc6e484f31b42013467582b92012402c34a86c3023205d40c790331ebd0ae613f807d224909fe1e181391f2604bc7968dc909e603fc80090051fba216c270900925960c5c1cf83a114725a3a13dc4571d0e1114801900b08ee0e4c13d92ad07b509ee6e480cf006610cc02687b70e2601fc0ba81791c363d7a07fc04d24c1022e07f80fd073633ac045422fa27e400a0fec487097d07961fc900082d715ec80341558c224032077d42513e1034e7fa844710a5022e8a583e6810304cc796407d80fa3a1c6e480e51fea03bc80480811f26034c80280cd023a3fc404582931b7904760d9855908e6563c3ac833e811701f47438dc900a603947fa80ef201202047c981b301a640142ac84730116196c32b865d019a02d4675821704ea26b41a08f5f1ffa01ac1c18fc880fb03bc80480811f2606cc06990050ab211cc11780cd02aa12a43ee875903c605ac77580811f2601f4059817502f204720aac0d3200a10ec0aa8ffe82d7034c80280ef201202047c9855908e608bc066803b02fa07f47ff81552b0e01fa0aac07d01a6401405b8433086e52ac801408181de402404580b7016602d450780e91d0e3fd40aa8eeb02d61cfc040827704f616cc7f88f5f0372085c13a817b01ea4a62040c16b0e2a02cc05a80b7141e3a1c6e4803300fa034c80280cd261a5cbc0408fff200610cca55416b816602d405b8a0f15463a1a0aac08b02aa09fc0748dbc82ab03a415c407d89ea01f40aa8f5f02d63a1c0bc817b1f263bac07481e50573012c6de41e5811613d403e81551ebe05ac743817b1dd603f494e416b811613d40aa8f5f00fa05d40718f9302ee3bac07e96ae82ab01f40ba80d3200a03bc8048473011602cc0838a1502d63ff41a381bf1fe2055474380e501c6) (ReplayFast.packedGroup 6 0x204802847102f23ffc1c7805901aa03fc29280551f26037c0198eeb00861064676964f29da1c1c3da873b277a19cc04c85571aba3d7c03580f5035a05dc395815324ee1bc4a4e84cb060a16448b64099810240140bc8fff2c9e1c343ac847100b203fc02a8f9301be401c03b80331dd601f408e80cb056606147af8d5d0a1643242b68555005a006c1d591f7231e265c04c418580d606b40bb911c81ff01547c98081200a037c0bc8fff00663bac80481b30ab205ec0f181771ebe37241fa964f0e0e03fc0fd900081ff40140bc8fff01fe401a0bdc179030a3ffa06ac1791ffe0fb41f7913f2001020602a8f93200e5b3c06e4055a00e01f402a8e870102120c2258196819f0b1c37082c28103401c8028081019e4002040d007010211c480380d502f23ffc6e4964f0e0e1cbc38580db00a601f418e90090ade35745748f5f056601ac0da91cc81ab00cc77580f3010101560bc805507da44fca374055806605e477580551ebe05ec6e48fff00860f6421981b680ab01a480380331dd604cc79680f3047e40240de805503360acc06a90011942138413f872081ab5b3c8034055a00e04cc796823f201206f40198eeb01e6015403481791ffe01f4802803901aa05d40e284732002122c89f8b8f07da100c15991ab071907161f7847103730c7427087390f7e4b5a0bcd00700663bacb298e87046a40040bc9005007203540be817b1f263d7c6e48fdd00061c1c0998f2d001e08fc8044179a00e08d42418405045d04ae2b984be817f12441d19117086601dc0198eeb00fa44fc96783ed017e04740e781c903aa1d543a9875b1ebe3e4c7fe87130fbe05dc0bc92e1200a3fc42fb84a908ea403205fc593019615342aa8a09143e5c9a01dc0331dd607140e582b51f2500e60198eeb007203cc79680f5007d00e6803827b200a03540198eeb0076372401c9003086e4f341ec87151fba1cb48058111251a089c7db40399b9209ec80280d500663bac01d8079046a40047ee8f9f07b21c1c384872f0e7646b408980bf1f26128401c9009063a020201cc03301aa01e411a90011f3e1c3c3ef8471073a01dc2b780391aba04aa05fd00500663bac13d83ad037202fc80485571aba52e44048f5e84f740147ff8db11b9104ae27a812b1ebd08d61fd913e845f111406e91d71f2506e60198eeb02fa156405f412b80663bac0bd80f50e0e1c2439d87130256054a0dbc0331dd63d7c0bd8dc900fa3ffc6d89005200e120c0cbc57b097d04ae0198eeb02f601f40dc81b720123ff42468a231436115206ecdc901ba40040198eeb01ae04ac383870d0eb2065c0ba817d1d0e08d4a6d850b28de40240fdc00f0e05065e241807d097e155c2b581e303664022095c0d700663bac01a848300fa01941f684bc81bb00cc7758f5f01ea05dc0d68dc9006a035c06e87570eaa1c2c39e806502a604aca3740dda002372406b80331dd600d47af81ad02ee120c24b841900fa078c2ab84bb07da101403288891ffe1c1c38590350f6a1cbc06e812325ae3cb40e98ca082f300cc7758433089605ae1908e8681bb01f4571848300663bac39f927701ba3fd43dc82cd24fd03760198eeb01ea06b439f815309ea01f4571816b201a03747fe82d3200e05e480083a307fe4f042c9929082f306b4035805908fe0b420b5c2cf05b63fd406e8ffc825713d42a740dd81ba491a045c08b200a0e6c09594d1201a4544064807d0c520cfa09cc433086e0f140248e8682570fec803411d80663bac0e981c9039e3cb47c98f5f02ee44c207fc6fd2006033e15c913e8117401c7ff8557200a372437e819720050116248913f1386142c2018fc10aa900fe9c88f5e807312344ae94ad08663a1c06a84a88067401c01c816b006603fc7ff4033811601f409c8dc9008a3a1c01980cf00d2014c01c8557023a40142bd856b090a3e4c80481b30256400c23c8391087205e47af8073045e37c401f87c90e3607ec393403fa00600fc20e84f51c7a07347fe83830ec23fd2117c0cf006605e47af8073087206cc029807d0eaa1d4c38993f503f759d415982e101963b947fa417982f242fa095c03902d644fa08ec16b00723724095846f045d022e0228e870072372413b811d200a022c1f683fb240e10ec7ff408b8116400c89f8038811704748028277027200fc6e480451d0e00cc01c855708de47ec09583ed1ffe402c04596aa823b09dc03e8139007e37240228e87006600e42ab8ceb0af615d42b58579090a0ffc7c99009191e06cc6f1937b02f23d7c89f92bd01f60e940b8404580fa04e401f8dc919d6528c71c8609023a3edc0229005075e0a7c12b8ff4808b125c09c807d007e38e428f94a300720114937819789da44fa022c04500720e6c1fd83c8823b04e403e803f1c72147ca5186091b9233ac8e98293054607ec9578ff51fe20ebc804857d1b66401408e8f92807301f409c803f1b92155c800816b007240147ee847101b604ac7ff8197086618ec25485a70fb61c2c8058f51238a3a1c7db94a308be147c1518fe30bc907ee2b2856d255d065e0958fff01b600fc09c855700fa4cacb0f8e87073a3d44801870f086e4ae201cc16b200204e401f857b0ad63e4c80480391ffe04bc2778f2d09c209ecb634039827215ec7c9856b2012372406b900107e200e4032852f0e0d05ae27681388257)) (q (ReplayFast.packedGroup 6 0x1d5c0f181e702ea05dc174809508ba3d7c7fa828f053604047a78a7b2952143a022c2b300fa011419f408b80663bac079803b1ffe010c045803e81430acc00780391d0e01f41608ff1051e0bea022c00f200a18a4022900c81170c746149000808b00cc77580f300763ffc01f800f200a156406f81b305d2402c0f384470eae4004399831c808700ec7ff8263200d00ee0129003007e003c8028559017d003e01f81b3004a400c0198eeb001e3ffc021803b200e01141f683ff1b92400406b80650e163e5a022c03b001e3ffc01f8025200600cc77580451d0e034421c83210e22220c0ab4045801e0114800946f01410116022808b200d028601d80331dd6003c7ff8043007e06cc0129003019e3e5c38580651b91022e012807d19d64af41d2801b005a121404093e108b20f4435a819302e24dec04a408188b6323c9d04045808a0094801800f1ffe0e4401f80331dd63d7c27b88090e861f2472483b3023901160198eeb001e3ffc021803f004a400c0228f5f01ea05dc27b808102250116067808b008a3cb480385750aae00ec0198eeb001e3ffc0218025200600fc23c81b30a4a01bc6e48053223a47340ba870b1e9e0194287946f099e4af2022d007011615d42bc8557007600cc775800f1ffe010c0129003007e11e40d9806f00fa33ac07991af008a1c840ba8e8709c2400495e802d00360e940b8809727ce0252045c03b004a400c0078fff072200cc7758043007e11e40d9806f00fa12e42608433090a400402c80cf239a1ecca3783bc81030814404403b9b920f54007802500fa00eca37900b090a0fa42dd800723cd00ee00782b300663ffc01f81d700fa02048008485257a00a4065803b027d020605082b3004a400c23c94ed0b4e055418b8ccc8077009480181cb11ee00ea007c03f036600cc7758081001e3cb404592430e661d5c06e82b30142035206ec03f001e3cb404580331dd603cc012900308f206cc03780cf0e41022e27081e4801f003c1f68081004a400c01f8479036601bc6758dc900a6035c06e8f5f0396402c80383f90116400427a83931e9e05cc078911d1f2e155c29391cb07b6169c2f3869511c212e2078c07300fa0acc0658489201a0b1c16089cf1ff9022e1fc900101ba3d7c04580252006003c6e480d700a60fb4040803f08f206cc037911d0e3e155c3e29045086612e2045c1cb00e601f415980cb0912403415d808a81bb372406b80331dd6014c0408025200600fc23c81b300de13dc40487410e7602b43a982b301ab0784172808ba5f63fd2007c08101163d7c039800f039637240129003007e11e40d980331dd601f4029803501ae0194383870d0f6a1ebc0ab87590566078c065848520020e4c43d85270845003e01f80331dd63cb46e4803501ae0194383800f03c9022e01f8025200600cc77584f7023902060198eeb02ea05f4a6d8e86808b10e42b8403fa00e4024022803f1fba4024040807d01e100fe804808100663bac03e808b1b9200d406b80650e121c4c01f84870ad612ec219845702d500fe0198eeb2012372401a80d700ca1c1c39d872f004a400c022900108ee016403780391d0e00fc79680f3035e04843e180d5039e07547af8ffd06d649da01fd00900723a1c022900100663bac6e4803501ae019438381d301aa06b401f40d580e20094801847707261ed41eb805900de01f43e182b3019612540aa403980663bac0be8038819f035c6e4408b80fa022c2438081019e1302045c025200601148008477072602047ff80cf01161c240eb8e9b1b91033e7ff80252006155c2b59005017f1bf46e4408b8f8a0094801807d0132401424384bb0866022c20e40998f8a345c045c4f5062e152a040c2630102102c80540819ffe0094801804520020e4c23b9005086a3724b278055872a1c1a022c1d7057201f4022808b092201f402290050faa3ffc0198dc9027e0fd40e983170aa50116248856b243d00960198eeb200e01547c980251d0e05f401c96cf004a3a1c02a8f9300663bac0be803902f23ffc021900701ba10cc6e4946f07b1009602a8f93004a40240d9808108964014012809902ea0204225900500aa3e4c01290090ab211cc06f843301aa03fc2544025804a400402a8f930102112c80280df200e00cc775913f008a0fb420189c31ebe372444484f5017e155c7e0854a813301547c980df201205ec2ac81e2808b073c022402580663bac02a8f93004a3d7c0bb81ad01ea01ac0b680990102112c80281791ffe01dc03e8ced02220acc06581d5019e3ff2088c471071e016406f80430f8647348dc87292396044439b822121b500960b6808108a2113c8038ceb004a064c361856d1ab9009604c807d00ee05b40e780cb0a1636a40b78017012a00941b9855482db0204225900502f23ffc1f7847100aa3e4c06f8433201205ec0d9855903c612a40ba80ff868e372204cc081089640140bc8fff07de11c402a8f9301be10cc0198eeb091a1094804817b036615640f184a902ea05dc3eb8f5f001e3d3c796408180aa3e4c0bc8fff00663bac03e8081200a037c04c80c708da122c246848f200240240bd900d036615640f1817502ee025c7af8dc9002e593ca76816d0e0e13d43ff860d0a71026607f8081200a01547c980331dd6035404c9001222e526427a8f5f023b22246e440999b92) (q (ReplayFast.packedGroup 6 0x37e81580df163a0bdcb2f822d2e6640ac17b965f045a3f4206fc2f302ea076c58d8667148e239c475868110aa216438087ad15b252c4a9f952921ce480c30781b101be4a8a0edca47156a19ac56c81db163e0d9ca9441db8d8a2b641df8af5156a19ac52385a711ce23ac815952927a64f541b183650932128cb1141d99216066a0e9c6a90d5a1e6cb3c95fb271e14d4103876c82fb1ddc11482ef0516450418c817d26c9072e70492e68337072c0cd8bb683972cb40608ac683934a1c31e924c838b131c71141b99dfa1a6c78841b79bbe1a6c6f641ad844e0bc412e921b0ec9066e5c4819b00b22b1a0cdcb89165a2de49fb8ac682f31e04a6441718c1a5382019c53f0dd624f4019817109de24e2019c1712c3224e429f84ed00663ce4471878e806705c40bc80330caa263c0cbd39122e900ce0b8851902f214fc37586e300660ddc91e812922e905ee3738ee082f305c4b0c8179091205c449c84ef032e05e40bd81712c321e3c71d85190a7e2fec49c86eb09da26fcb638d731e7203b40b284c50bee177c14685ed054e34d4b5a419782f205ec0b896190f1e38ec28c893928761bac9c181272e0e13bc01c41798a7e2984375934d12021b9432a898f269e05e20bdc17b0caa192c33c898f031e1bac28c83cd0071061669e83f11a6905ee29f86eb0dc605ec0e681631c9d05ee375853f0dc625a496085190a7e144c48081712c32122421586eb137d05c6a1d853f0dd605c46ba86e50caa263c0e181f523ed05c60b8853f0dd614640bd81f3256603ac07192c1030a13ac7c283170f1e0f0c2f188c2830b5c1c01c417ba87614fc375851902f60be416d8b4b0db2124c2c08bcd09de46447d4417b92021954329898f269e017429f934d007105e602e803882e350ec0b88e09143505c6074853f0dd614646ba86e50caa0b3c287848f287614fc5c782f91ce2263a0b7d1f7129505b61128a5a82d70bc4b4441578d5a4e8c3d684970716075c6b74155898e518a0a9c51f27cd04e6b3e933e8257543492e4121acca0c6208ec10d2e61044e371962b0cbd04463608349069a0c3cab941019cb637ba028c25300a103fe4cd965f03ba394207ac1d903b62b62078c267078103762c988c081af300429840d58cde14ac26386a7241a4e6c52f886121d6461c0d880df0fe611d416396b109d102060d28e4501ce0202069c50d21d9033e82a9616817f148c1ab80930c260cba050c08d0559027e28f8fe2813337fc12a9048811725146ff407d8d4e4932024cbe116c60124045836700fa315a045cbe116c64fdc580407d96020166178924d2b0218f46c64055a1be269a024cc552c662c02022c51d03fd010e113924d0c82477a01cc03b12d600e201dce5105e200ec01fc227008500ee01d80390cd200fa01dc2f70bd200ea021c225148500fe01c868110a20bdc02185e1007d010e9e993d508ea182c2d38327208e3a8cb91403f9a22210201dc327208d00e617b91f5045a3f641938fc4806714fc48082db1ae90096126867d2949003e803800f057200ca007c025200a00ec0078f9300fa489c8034025804a400c01c8fff1b920fd4b2786fd0e0e1c242ab87af01320c5c68b9577201100ee01c8fff1b9200cc0129003090a1244802900907ea593c37e8ae50e0e149c758403980724014019900b0736454470480d280730fe4019c00f1f2600cc099900680673cb48008025200600cc7758dc9006a00ec01c803f10f500e60198eeb00723cb40798025200640041c9847707da3f740219009063a3c2c3984043801e449c7c9403b8086372401c8f2d2002003c7c984e12012401c01d83ed224e3f7201dc0331dd600d4012900320020e4c23b803b200a036c02a8064807740040078f93004a400c899803b09ea115c8228e8713fe1f1a021c0331dd6372479680f3004a400c8008477001e3e4c7ff946f037240240e490070ade010c80293072016102c18b4043804a400cb27835f0e0d00ee0078f930ade01f40fe403980663bac79680f3004a400c8008477001e3e4c03e84330072401401d8fff28de06e48048487025500fe3dd87bf229a1c3c04f95f080773cb401c90050866003c7c99007080a4c1201cc433004a400c0078f9300fa10dc21a8e871ffe0124a6694070a7605d47af803901b6372201cc1b500663bac0799001001e3e4c012900300721cc4399873d1f2e054c15984f7201207245078495201a0aec1608ff5051e3fc201cc49700663bac07980252006400423b8059001e3e4c037831d201207246e48fdd006a01942298706801f01f401f81b3001e401401c80df0ab23a1c01d8fff008a10cc995817503c61d5c067800f200a00ec7ff804500860094801839b02710116441803f001e40142ac80df004a400c23c81b300de00cc77580452516090c8e6871f25461d4c39991d102ea05dc0f38f5f1fba003c01c8e8700763ffc03e845d009202548028025007e1494676839b01423cb40459007201a4cb431480c71fea444c9858631053e0e62050c07d001e00e4743803b1ffe012404a827700e204047a7931500622a1c194834503f209847f8404580763ffc02180451e5a02fc0678c29201a0aec0508ff4819f003c7ee870b001e401406f80331dd641446e440bf801e00e4743803b1ffe0124038803f200a156406f81b30a4a00940198eeb00fa) (ReplayFast.packedGroup 6 0x41e0838d33068e0cec7048430868f021c04983472e12057421691152231041e0c38195011a0d5c330826d051e17e401890f9020e197c344867b0d1a093ca394399832a198413f428582fe1b0a0c7cd83031d06767468edf0b5a3b120c7c17f07320a14aca84eb0a421bb4ae683d9083a16140ce818f039e4dd40a0419d8a421bb4275858506aa5654211819d2742005c418814088471e44035806900da399c5a38d910bee399473d85ad1cde100473c441d895e019c29095cd0dda1984035806900da15cc0cc818911fa437473b8e67168e0b4c16485f71cda39a473d841b8d8e231c177895487b357341aa87910a421bb4330806b00d201b46b785812e3207cc0cc81891cce2d1c0058d911cf639942d689c31cdd0e6614284b112d90a161cc88d1050a22b4ae6835512b6232a1ccc3d900d201b41aa88a70a4a106c1cc892112360edc144441b80d601bc03688b5117222ec45888af199619dc3cc95e70ffa231c99a80331179101645786712bcd0ffe48c88fb2a7624ba1fdcccb07c71e5c1efc77926c10f6e9b0958924050f660bf95cc87af4ddc47943d5a66a26321e8cccb11e50f26265899e878b1bdc21f43bda712332a0bdc791075e01a40368e9f0bee05ea1d7c06f00d23b3a1cccccb060a1e521c9c17f29950e46137860700b6008c69685fe83ff07fc1d78b3b077e0e44a80884f077a0e4c535839914d90e4e3fb83bf05e60f145e88b37098e1fbc1c98b83248a16746aa8ad0872701141c98bd4878b1fdc179839928422e14022839317bd0ef61d781ff077e2f5c1cc804887274cf41c990e2875f07fc1df8bd30f7a2f721d5c67f00710e6633493730ebd07fe179839103fe18dc4b587a7077208740248e010d5218d43408857101e0e541d58f0d02160e6454994cf03ae5a1a1ccc635008a0e6462943ab9482011457f43958c6e0ee4b19951726922b0a0ffc3bf0d0e213c0ff932303fe03041df8687109e508479041ff872a0efc34388590f5a213c3c0839103fe294ca648a3e83ff0efc179867f008a25040ff939505e649241ccc26f0c0e0d544ab8e1913d63bec16f80e5011a0c3c37f816f06b656d21cac3bf0d0e21643d6884d21e2213c1798391072a0e640228e8928b631121ccc60705e60d5c3c98781077e4e645ae8afb174a3bbc992439595222a3c529949715150e4e0a5841900450e46ac28e010d5218d41c88393077e2bca1c9ce4b15fd0e4670086350c6e0eb4343884f28420bcc42a870107260e445688e4b15a50e461c8868710aa1c04179884f284218dc1d68e01072618d442c87ad2a52439c901835b0942075c56088db299e0d5487981170df10e4e102916308362af21c8d58501bd0e3e03a8077017602f4b3d438d81da12e43048a9886db4854158436b86ce57da1b2c02f068f181c2cd826d068d0d8e0188a692c710d7e03b86d0868f17f4b6e860080a30144045433f84a63f7a190d5991b8631a218ecf9526190bee104971085d313847a242e79c52408c12a906285a30b4496342e5849a032443e42e39ac2362415442e18cc219e41d342d189224b3c2ee8866859b44fc95e8462858f02d490b42c3849e36aca00972885830db405842bb8b2616ec88b85fa85731a9ca4742b78bb2469471742b5844e436a152ca1b169d0a8e2dd92c726990a861678d3a853f46f48df8624853726146fb4055843a01520fcc30322ee0d9ca6b82511075035629586a728ba3d1c14d852b03f20a7c49480d50d8a1a9c2ab84ab075a548c5f1429f92520a6c353829f2de6182c382938a853f0a7c0fc85dd0cf6164c150814f28d24f443fc860b0fe217441e78db685434bcc59e41f9853e0a6c30283290a5619bc15081f90b26002433d90eb0c1632049df85fb003a4544a598fb3174107e67a3852b01ab4e6443895fd0f2207e406a8c4e85430a7c330829b0c0a05d419486c50aae146c21582a109c6196432d865326ce30b48928c22854310ac28d86610c0a164c004867b1472197461184c1141a448a14fc29b1e8e2ea4020852b0cde1a9c14f81f9249a2c5a14fd6f30c1643aa14dc3290a5619bc14d8b2922f10a6e3538704852b19ecac9428d894a520ca40427f86ae0f3213dc2ed0c65099e17896e684c7444c6aa86ad05be08743cd93dd05510976294953684871ac446782b6847f00245e242358c9e2e4a050c357014108be02b847c8443361c6f3420781fa35ca102c5410a9107fe5b68b6e83fb073475b40098c3600220fdc6ab236d07e63548d3083cf16641ef41e58b2617aa0f1c3611449055e178815683b356fc5bb40df95b2076458d80df0c0e078c0cd86ab03ca591412f86ad0f36439455a41e583c6327c0cd86ab23022b620f1c1d91636037c56c8941163e1a9c55a8705275a3f1a0f0c6192c8a2504134863e83b7076c56c81d91636037c17886092c8a250412f819b231a2ad20edcad9163e2ad41b386710d4e076458d80df03b627a40f0819b0a62182c8d041e183b22c6c2c986a715b2301c2668b1283b7076458d8593156a2c7c56c80df03b6097c137819b066213343cd8879161657f20edd64928ee182c16f94c283b3076458f8ad9247e2ad20ecc0df03c2076458e948b26e2213c10e881703b507860ec8b1d0cce4d240cd41d995b22ad417881d901be0bc4ac089a7043a076e024926d084e2bd20ecc1d915b1)))) (q (q (ReplayFast.packedGroup 6 0x58400080a3039e16ac034806f01922d1c0b98e5d1d9a415c75e81070926070c761410780de01a476681d31da1028e0e78161001600043308069014603240639519091e122c1be8159020e05cc9dd8d150bf2197c33d826d0f22093c149819c8147073c0b0800b000219840518df302b2060c33c89b920f607f46c0418386ae37cc0c1806900da3264749824328ee47f40d3424380da01a46f981731caa3a7488b8e95038713840d541a7a1ea00b407d911f138210c20c1c2cf247505660e78161269a0de4034800100da3a840e7934d1d3a058400581d31d25028e0e781610016000403485f7269a028c33d83790f22270c1278107033a05cc0c140a3839e058400585f7269a19840519353020e4eec68a9650820f073c9a681610016000403580691cee39ec0e98e6c8147073c0b085f7269a00041ab806b00d2041c291960702b239dc73d81a71cda1b1c08580a282b30d5c64097090002019c0e18159072e00c4025846a83070a4c1364107839e4d340b0800b000201a488b8431005a090c0b995f504da06ac1498e5f1d8a137c0c18107128d060e037818311d226ba149c1ab00d2074c76484e11cc509b60348ec11d7639642708999134614a44ca4243839e4d340b0800b000201ac0348e771cf6074c1bc8e6c83a71b1c0d589bb0a4e26ba0e7c00b000201ac034806d03a6073c0ea8b471cce17dc6c9854a83a7002c0b080012ac644f43308b4721ea4eec284802b0cbe1534034806f01921254248859303a61e420b0c00102c201ac034806d02b626220b0c00100d601a4036898902c208e412183452b4651da121c9f302c2090c1389477059e306a121c15f000205841ab866111c218141368da71ca61364026824284db019c0af83c104da148c222838d2e0d09b6302806711ae51620b0c00b0002198413681610cf254646c0826f05260d0c6f9416182c2000414b82992b465c1a14bc001001609b4149ce19183617cc7de426d800201a4037806d04de3a5a0e9d31904923a2a0b0c00b000238641b293268017011400540a3925e0ef447c400b801600040e9815d02c218241ab806700de01a4036842b1b9e028ca2c8e9705aa2a0c093826d07820ac444784da83a710ac5a3400b86ae198400581178dd20e4a005c51d00020d5c035806900da0e6408b800b034a399cb038e6d07b22d1c0358069094210b47a98e72822f01ac036839c820f3bc44dd400b820e30b405b80b502c2000403381d32b8e10bc303851d06ae1984662811706760db413697092232002c15741d386ae000428e806700de01a4036850d1d2e09b45c58117198906ae49f89a306c22492083c0010cc2147413f81070a1a01a403781d3075d041e03380010a3a041c00d860702ba0d5c08b81ab052601742fd8269085a3312149c60706ae01a403685930f220a4c15782ad243a3a5475094090b5a3a12149c6610a3a09fc03780690bf23b3c0e9c6971d6506ae303806f00d201b488a81ab1d2e17d47fd41ab8c0e10b42fb91190559041e303816102ba0d5c0f2810700620db413697092a1a44547ea41078c0e05840f2815d005e303c5b8400b8cf62d4a000c3570cc200043748393001601ac03681070286249c70288e4828701ac03786a91f0d041e035806d1242381446f400b8002002c043808d06ae019c054d38704de0c3c1a6837502dd029e3e88336814b332c47c409d9232332c4684001812609dc04e80a5014e02a40358107028600040c181d3128d060e035806f00d201b421187cb268e10dc49b41439376050c4be400186ae002c0838daf010e02340c1809312ee021c046835702ea0274000806700d601b49c3860700460d94137865b061e06ac7df834d1ed25c4c4868a0701be0ee416d92811eaa54c48d78f1a8307019c035806d270e181c011826f0cb60c3c4878fbf1ede0d3450387c11eaa15647b941078016024c28e81070746024c035806d008a0e6414b84391ede3dfc149828f05a658240c1443980d601b4250897d123e4e3c3cd8879238625ca14bc093052e12841ecc97d06c2247a14bc3570cc201ac0368f6f052e532c7be86971f190e8e4878e472bf10e66035806d123238144684107808a26ec353894700d601b44bc819a80170e6435886e9020e0e8c0ae8161010e02340f285fb0c0209b4005833a87470e64374809304ee01ac037806900da0e8c1ec84230f964d1c49b897d086f247c4ba916f271d108e035806d23b210744a189af271e249a20ed1d90fea01ac037806d26fe13fc9ab892e87b3027405280a7015201ac4a389bb03a726940e9819a8747041c1cc86e90d6202340af818d83ca1c920a1c06b00de01a44d789a3268e4d649024107820e0e643748c91030e063404686610746143419d820f0d1a1a2c9c8814287470e643748107043a061c0c683a302e6050434c813e8747021c033815b01ae1e446d790da820f0e6437486b100ce01ac03681e7020e251c1cec9bb03360d1e353897883cf021c0468093008a056c0af826f12ae035c1b281e516e9041e03383990dd232443588187031a02340498347020e1ba448786b103ce10bc1ce8173083a3c221a3c3990dd2324448786b1030e06341ab8347005e00b42cc842f074643d40b983d90bee108c65d85e31b71108e78e841d8d2a05021ecd1fd1a650d1e03383990dd23244358808d0126) (ReplayFast.packedGroup 6 0x19d41e49462814700044a7806b0d560d74955400b8002253c034806d26520f7c3c2400180de063c000800b014e028c374823901f2269445e890911ca25d44c1843d12c213c414a8fc30f2103e6035806f0d52042407c8f8712050426354806b00de3e1c46f40f980021aa40a1948f1171028e07c80010212000407c80a7022e36bc0514117917a242447281172205028e034806d014605649da88c6814701ac03780a3122905661b3806b00de4dfc8f49614822f24241b389ae814f002c1aa8661022e002c000820501f2029c084c9bb117e2434083c2ef2275029e08388c7014e22da083c06f00d201b43e793610ef61f4c9a3833712f903e60058661128e041c4a18205126e05fc07c86e912aa029e0539350820f23fc00088b500d601bc468893b266a556c3fc40a390c21ff49bf400b8146002c000806f00d201b41bc8107021222c449788fb06ce40bc75e82ef209a0b2490541098002002c083806b00d201b408488c7122a0d741f18ed882130004005810700d601b49c7879b10f2042448691c3120d0426035806d271e1e6c43c87970ef24e3445f94971175041e035891912aa251c47f88490f3621e4366893e814701ac0518525020e042448c88ff109247fcafe41098002028c29281070212002c0ae83fe821301ac03684051161041e000800b0211028e0058001021201b408380a30016056448c837911f60d9c81841598002002c051806d02b201ac0b9866f2bce05820b9c93f00160004051815902bb0d840b9415980d601b445a88b1080a231a051c00b000205740ac80a3117e14ac45d40a38002002c0ae81590146066c29589248147002c00080a30002002c0ae81590a5201ac03683350f2e1f440b9894308564d4449b417380d601b419a87970ef201a49b0415980d601a40368955118e0564497415d801600040d581090a56028a0acc3e306690426034806d12aa231c49783fb11f1041e08380010bee36442fc810902b205740b9817b0f22270c8654173a86a1e449b190ca82bb064c2f88661032a1b0c34a86972bd9056600085f7021205640348edf1daa18a417b8eaa82b304242fc85f7020e120c48780691dbe00046c881591dba057425c818309810576034817b080206743c841098bf217c400085f71b22041c0058109030e06240ac912102e50566000800b014605745068daf02f61e443068159135d05ee33d8eec82e7120c2fc85f71b22198468a81730cf6174c2ee91b5204d05ce2fc90770bee05ec719817303a6270c136417b8f2234542fc90771b2219840348caf04ea26b40158129138618340bd8955118e24548ce869105de395c8274189830e04242f88001020e0bdc000800b014641dc33080690332069c2ac86291cfa3ab40c5818924e1069e03481990c523aa20ccc0691d4e106c75f4187821217e42f880010bee041c00586610326065448786c30146129c0cc8187034e1a5460b41a79f5a18a47cd41998be217e42fb84a71b2215640cc86950d321a2c27896e9227e23c43c841999f6a1a5c84841098212041a0c1c0b51c664062084c0690002002c05185f10bee042465a8183092e066429588bb284624fa0ccc9552846231a0c1c5f70cc201a476b85591db63a040c581890d861a5477041098002002c05185f90be217dc3308193032a061c48786c3094e04242ac90d30d2a435a084cc170d2a3ec2083c1070bee041c000806b00d217c42fc81091cee3e3c4878f8b094e18a47bc41098212060c487806b00d239e20c1c06b00d2243c73a806b00d21a6c735410980d604247c6806b1f121a6c7be4109820e17e4000800b0146156425081830212255449b85291c66250a0c1c8b7118e38cc29488bc821301a403683da820f01ac0368df31ee6243c7b78109020e3dc2084c00b000219840518df300d601b42ac8f5502fe0662083c06b00da1a647b240a380d601a403689471376066c45f83e3271d002e000806700d601b400595190146041c83d934d0be617dc7b992c105f23d546f9806b00da17b448784a71ede3d8c2ac894705de22fa083c0a3001600043748661020e04246c9806d00d63d9c6f985ed0be606642538f551ec60e0c45a891902c33bfc46841098016000405181070dba01b40358f75021205fc2fe410980d601b42c9859b0f22270c7b585ad2bde3d72083d5190cf219842fb8d9303aa141c7f240a38016357483d8e1f039a0dda005c6e90002198400580a3020e0004035806f00da3db4169810902fe1582084c06f00d601b47b68001020e45941058f5b043236447b0800b0bde129c08441078002002c035806f00da364c0838f6d1b223f3c2f785f51ec2082c2538f5b021309447bb41078002002c37486610147064c0ca8284801719e4330806f00d201b474b8b47001641ec6c985090bde17d4b9b400b8dd219e4034806f00da3a5c5a3866122ca3f9410b8e1d1d9a55b41d38cc11d860bdc72e84e114de3a92000c66100de01a40368001001605840e780a31d2e2d1c083907b269a57d40fe810929c5041e083800101462d1c034806f00da3a5c0b081831d7a578c5a4418380de028c034800103063b440058161039e074c7664183800201a403780a302c22d1c64c8ebd020e002c0b98e5d039e3b340d584e11d86060c034806f00da4b4474b418380d201bc2dd8ece82b3107442f41078016)) (q (ReplayFast.packedGroup 6 0x416a051c00f0d36407a04ec0a3013a05cc02c811682e702741788117013a027c14680df02e60fb42778d9b0476178a0b9c11702e6057404f83b7022e560454f85a482e72bfc0b98a9282f70f0c83f409d95ae027c04e8227076e169440f878929922cf20b9c2ef246e1b543d2954c82b319e4ae4409f822e027cb1980c2813f045c04f81590186010c9268041128242f20acc1170186027c0ac809f184e00f4a2b8b4c82b3045c0ac8a9d05da0a0c12f92370eca096411b8f050c3235fc4594159953e54b2061c09f15ce056457980c3162d056658b815913ce05cc0bd90ef161105ee57f8039109e205c304809306ae3b2c321822a82e7076c3758b1702b2279c258866482b32b5c178815903b62dac375868510b21eb41c581d71abd05660ee87a729e9030e3de8afe813f0c5c0b98ad715fe1ba433c82f12b922acc2ee8b1502b2163c04f80df2c7e2b140618af324da51b413340c3884e0874061409f8c0e0bc457f81fb2b022b146eb8353013e2bca0b9c059062e1ba4278829502c32fbc113858f09862cf20aec2ed05e229c20accdd92b022b5a0a3c1b71bd1050e1aa95cc822f2c64084c949249903e60ee936481ab031409440bf85a601d45118146814b29947e18b3081472bfc04ecb61299249343c2863d298101ee243925e80df5a0c3238c3480db042c05f406b85da2e9a034c83504cd002e57c89ed00f6292a000c00b109e0002033c42713ad002e00580018d0e0002005c00b00ce01b44b8400b80ce002c00083bf00de01ac3fb93350f261d1c034897511b2332c9bb891f008a226a036c3bf0001002e3ba800b00d201b4a3a88b880db1dd4005806928ea22dc456806f00d61fdc99a88bd0f261d1c0348ccb26ee22c4102888a80cf10cc42690f110a21f343c9877500160004034806d013a0bcc0ff8903014643947e386c51242182c033934b1171019e303826f1836011403340a3932200ccb188982813b01bc034936e8017234447f80a3000223fc335806b00de0bcc340884f0f261fdc04e8045128613fc265893e8003000446888ff0016028e45a806922b9000600580a5115a000400580a5014622fc9a1874d0f5626d2051c0a50002002c4578241118e00cc05188b8814f1d343d59202814b0894052800105d601a403682810ef61d349a187790f521dcc3fa806b00de037c464885d11f200cc472933511bd0296177806900da029a000c00b000201a4036888b112a22340528223014f237432093b6814b000444a800b05d6222a051c06b00d24ddc8a78749121245a4a23400b80d601bc05287490e8a45a43fa80a30016000445188e513060434a248908814b002c000806b00d2029445188e526ee260a052c06b00de4df4051d33509fe132c4c040679772462a005c0a300ce23e4033800b000200cc44688d101be4d0c0ee874d0f564d0406a406780d601a4053810900ce24ec9bb810d1d31019e05380f902fe002c03386e902120294330806b00de4d0c0ee87490e9a45a43d59325288e0e2c1c3821d05be0d6c83d892106a64dec15885030a0215a47ab40f980ce00cc08480a700d601a408b87870e9a03e208bc033288e0122033c109014e028c4aa811700ce26ea08bd3430e9245a4a2389908213028c0848955014e019c4dd93430e9226443f2810d232a268a033c0a5014624bc1a9806700150426019890d014e23fc4819343021a1d243f29195120d029e00088910002028c4558033114a002c37480a5112619840378069113a05fc9bd851b1136228405384f1112e54d41d9849d0789029e00581e100da1e44161823d04de3fca052c0010d56029444692a919950296053806b00d2029401980df022e0122052c0a300d601a44c880a50f321d349bb88f8814b028c05240a78146029c005806b00da4d0c3a291d919960cd41ad88f901ab4d0c3a7881320f61494b0b40a7800201ac03481091129028e00080a7014622540a183391232035449f41438146029c353935d126d045e6638cca8147029c05193430e9e1a9c35640a3814e1a9c000806f00d2028c19c93ab1135028e00080a71126028c450879b1405029e303800b0cc200040358069014e22544a386ed0a324dec48c810991a2332c3cc874d26ee24ea053c6070d4e002c0538353067204244bb806f00d2211c3e8844307720122084c5191fc5029e00080a71126232c353806b00d2380c49040f9a6ee0122053c06b00da0d1a051c00100d601b4449938f1129019e28c817f1fc5002e033894f000222a4034806d001623149b0877b0ef21d349a180a3136d002e033806f00d2002c3a587450e9e1f448ec86ad07a21a9c49589c5067200cc4bd9347136d002e00088a900d601a400540679352263400088a900d601a41eb806b00de1d143fa83d480170f5c4c64001800201bc03580670ee61fd400583d51351002e03387790002002c051c033066e2712033c00100ce23149c6894e80cf029c022800100ce25ec03780691352028c3fd87d108860ee44c64067814e00040ba96fb0016253c04980671352028c3fc87fb10321c0470c821d134e55c49d6879080cf024c033816322ce30345a38df303d610949d940a7800224ac00083d123b21aac42f40a3800201ac03783d480170004488800111e600044db800b118a0004051892b0606253c02289a90d5205644e289410f22) (q (ReplayFast.packedGroup 6 0x4117418f80060004330818f045a082c90982770462013c0d08d07190e32ac681930d07ea343c7ca803d1a0a08be2018d0a8343063c1058231009e08b413b92130156061400186610342095467a8ca719de33e498685e91f2a33c431485bb0806354a0d0c003031e484c1058231009e08b413b80ab0cc2324c63c81a1191508ae64686290b7632720d0c629261a326c64e8f950b7632320c7c185019902ae0c280010cc217840558c9a830b000433081a10bc2093c64d8d0f031e000435d86b7041206120d0c1a10006099c136822f0342000c116822b0b7a063a115c22d045509b60d080030b8617346a386291ab108be0d08003045e099e64d8c930b7a18a464e422f8342000c1178d391a7a16f43148d40845f0684001822f0b7a59ac01e841124aa063a117c2770342169c001822f04ce09b469b87370f6e1c4c986825719660bec674426d8c520682133c0012cc6352c697847f29d908be92a822b8456095c671422b8c52095c67441a18002000c2d38c871a1e170c68285bd1a0e0684655905d0c9a1adcb338d032ca617ea0d0c0011a1e341c0d086bb0cc21adc03c82b1007106ce2048d0a83430004330925505f608b46818cab04ee0c720c7c25719cd0616612822c8157343c12a8cf88007000c33083268007198469385e90816347a000c00319360614000818f01da121425e8185000244fc35c86b70b4602ac0d0418f8002061489f86b90d6e06cc0c785a28367000c0008185227e00f433083c31c5e13cc2ab8d431a8e1bf469a4185800219840c285e91a7906160c28001007a19841f985e91a8d0616000803d0d721aec35786610d6e59640c283c308ae10cc6588d271a9e13cc2b5857b0aae04ec6ab8cdb2cae12ca0c7d6a308c1000eb2c800180020b2c33086bb0d6e00e492e886a80030004b528003019b198419396a7001e094c66f40038cc21944b6b818f0bc10006b52828125f608ac1f682f704ee0bf492e80cd2a1630b413396d72d4e1c74330800300020c9c69140038cc20c9c68d40018cc2000466c8559249e328c7dc8cd6800311cc06f8049000209d4651400180a606cc001800110d2329c15e8ca8800705d40868d73196e32e4001822f0e0d099e14082f705fa542c616925d04ee4bec11583ed04ce334463f8ce519c632942ac920710d2037c136804885030b3c325864d23fa08acb5286610bc2176c1938d7a845708ac88f427590d2481c136c43b0239099e330832704ce1adc35d864d2a1a4974b53886b04a6003a133d1fd0cc20c9c1168cdf1fb239448ea80212b46427c1b38d1284c303a40fb422b8c9a1adca8641f984d2543491d403d8c063ca45728aab0ce21b1401e81f90a322b9c2998f19230d07e656786c51e322aac33886db007a1bb42778c12807b07e401e831717922f3c572852b166a19c436d867b045643ac305855d2c8d00f6130831715de2d54181803d28d60c5c130822715dd09861308367105d098601e924d155507e618b8261186630ac572852b16a22f2c0fc8aea84cb087486d4261862e09840218aee84c3169c301933884b352d4889422b8c062b3c01e8607147a0c5c78c93d68433474413041e184e60d220e4c10d0391062699491692c6105be30381e080ef28ec4da89c880eb01d403b92ee82ab0c34b3f40a986aa01c4043808d0152057c0ad816e804300840ff40c381be4b140cd402180220bcc010835728321bac290827f047619fc06185df2d49030e30385210dd600cc0f88bcd1abe032431082692315008601986c501862dac04f8681109e520c01980c316d61a04375802081871aa434186690cd6545cac28a56804300440e78d3f1525004601081550066086400886630d061a04354863d109e2bcc06188172751008610c867902aa00cc58b86a900222be433e80410f060622008c219031205540198679077e312c33c867d0082163c0198b170d522c3c55c88ef0c0a198c0108aed09622b744088847220e3cec41a877906160c1c18483ad07760ec4a588011159644ac3b8822b00f209949b08a4a843309641df821884b308640aa86eb0c96096412182f284b308640c481550066198ca9682291c963c1c5458a8d14a6167426386a92771062633c867d03120104582955d16cd090e290827e8313198c342884f077e0554375867d0c960bcc121852104fe0c5c12c9237031218da12cca891529090e0aa80330cc61b141f68f2b013d05560ff86790cfa010410c8b05161e037c329815514960bb4a488af904861fe441b862d0c16181471985fb2d222c5a121c0411032362a0aac679043219f40208b05161e2ae4331822b15960c1c35581548457194c32b89b10db2265a10cc6790cfa010c02042178786060e0c188c2840b122493341bd87ee25ba0d5c1bd0355076e06f91e30335076602081d9047a2d0c0ee89fc80b32fac58681db18ce08140ff8059008108160ed8c670066317c354924d161907f643a87012ae1076e03e8b0c83a70d5437c41598dd205620e7c10915a5070e7488aa88003000488e41b7800213f20d5c0010e41069e00086f0815b0004056419d80021f0a008c0010021066617682f114f105462a18150832b361c1714193ac8e01020c7d6450d6e0f920c5cf9103130ed453141878d8a02720c1c69b0d1d05fe33c81c70a8a160c34d8d76824f049c542417389a2) (ReplayFast.packedGroup 6 0x5fc07183a30a864d345da839281c7060c89489d30592366c1ce817f0d7a147c36082a90a420aec33c80e3010603f41368d9305c204a408181050bea0572170c9d305921af428f852103060aec8948d9b073a038c04180fd000909b66cd912905c2001207ec583225205fc6cd86792d5e44bc07e92cf04d90b86894817f1b3619e4376962b05c209b61bd803d04da0cda1d1c0cb143e55a21cec5210a3e19e42bb80e71c76159c6ba934d24f2001215dd59520520f0c3698217ab2a00f46cd803305762df20c1c2c90a3e15d40c184eb007a19e437686df042d060e164857509d6148428f80330dda40a40c142c989de0e720c1c3c3007a19e40c182c9074e0c72164c03d03063e1433c829907460b2434d85c31b790e8e33c83a30b7636946e243a3807a178c36f88c2873b1bb400089d3006619e45cc85450a860e8c6cd86ed073a0e9e1a984b48747283c06580e71add0e766fa8dc087331af493a4393a2164d321c6c6ed18220f0a1becf85225e0a8a1bdc40f24b604a41b2d6ab00090d263148f1e868f2b544a4924d15a901b68f191e5043a01b2121c033003d000600082428687000497a433b80024ac213fc00104fd009600080248227000408943378002353219ac0011d1d0c760008b9481df0004077431780020f3218ac0011aa10c2e0009626861300048a542db80024a22169c00120f10b260008d2a8563000447042ad80024f9a14cc0011fdd0a5e0008f2e852700042e5400d80020032146c00108410a260009354850b0004845428380023752140c0012c6909ee000910e84eb000444f426d80024c02133c0012b9508be000910c841f00049bd420b8002467a0fec001294907960009404835300049574187800248c20b8c001041d058600086c282bb000432f41178b461214a7d40cd804247ac9988680813f146c00f409d949a00f200fc001013e00f4066801f039e045c04e849f094a2f545f68c410dda23845c3827f14e208bc56b4117819a2fa400f8187022e027c01e809d039e0edc8078bed114e25b43918487097a2b5c066809d044e5bdca5f8b8705be30bc0ae41558d1e00f204fc01f013e033456b959502c1027e0668be907da027c5f6852b0d8a152c00f84f1019a0fb404f8dad17de177486c40cd819a2acc00f8187022e03340aa81071489055600f8187022e0d9c06689a102d605c430581550a622b120b8c1fd1f8d05560668b1481bb06841789480819b007c0c3807d022d023e1b08262803f000404e80dd02ba0d5c4988607003e0efc0ff8b6b24f61a0408b8855104e0bc459e896302aa023c2c9860b06f651141ad8b871f7a033206ec001003e07fc5b5809d27aa182c01c83570c0e49ec08b8171011e000400f8607013a07fc1ab927b022e05c45b593d50c1658cc06e85311629037600f8b6b0d0221643d69201077e2262047c0010c0e027400f81ff06ae49ec08b8bef0a622e1ca1f8ad680f347ac4278793288a0374198401f962e089c00f8c4300f20ed4a958b1680f32c5c00f8c43013e1a9c35687890626191494283b918a1007e136883504ce1a9c04e801f00f218245ce8da7043a125c315819304d2285c085896f162d01e613386a7153a253458b401f875a007c5d996f7162d007e41a82670d8a26ac04e835504161ac40d4801f04ea01e40478093089a2a7413d90b325de29a429e81e484f70eb412f8289162d09d600f827504161ac404e835504ce1b1429189ab28b209eca3d828104e2032c0ad91388503099c10586b11c320a0454e427b9c322a74214820b0d62099c36289ab013a09ec13981932a9509ee1aa86ef21f634948b34275875a099c24b854f0c56244c30580070081007e04e8b9d153a0a0c13982750c16320400f849704f5007e105809d1ba2007c1ad8b7317e2440c58b428384161ac41338281832609d6a9f8bf08327182c30681928353082c358809d06aa20d4133852304ea006400b84d90352023c721804f092e173c0ad84690c562b8c305860d04e2064a13ac20b0d6202741aa8835135609d454e920f216629a41a7815f1f7e182caa5427584161ac44d5809d012609bcb8390b305be29a431693870c1627e2136c1a1162d099e628809f07da299a117c3b71735082e00088e10139063e24f803c813b0bcc0c7809d00fa082c17882f3162e2acc89d809c8457135401e420b85e62fc404e8b3d15ae0c0c50886a72d06073a0d9c3b7007906ae01e82f12cb504e61a99729069a0c040a581390625054e00081528343089c90d418f962e28c40c78b7318a24d6c630418f821a31420c2cf830629037630580dc82cb3d0c01e4155967a258c5f74135882a105c94d83dd079503ce32291ce81c3166c0158273061a055437d9198819b09bc3038353069a275c70c81e702c902ae07981aa8007124c95b4001831e02ac2d381850006198406681a10002324c6418c89190a015c64d85e9036608ac1d68c9301c20f3c2388737081e472c09a813d2e0631ec0d78c7c8367326c64584091929000635b80010d7608b46128019055a223c38e86612cc6095467a8cf90bd20fb467c85a7036633bcb2787070f6a1cdc67885bb0c5233f20d9d28d2ca637946788cf3012648a408c87bf041632da0d0c0010156000c3308d07190e598c68785e9034206cc681420b8e1e41420d0c5a7000206842738d048343))))) (q (q (q (ReplayFast.packedGroup 6 0x8c443691f706e64c3c065423186ea08c2022c1f51c320d4c022895704de01e41df82df04de181c32d8593136201041ad8abf085a17fc305862d106a20cc9d290f11dc60d120fac289008a07d2144c21d128201044d3881b1282211c19385e11a5107d60fa8607071e087413783bf06a6265c392860b085e3c046f2803d05fe31dc91d80832176039c53482890b72172420842ff85fe0f120fac21d0cb6164c4d8804106b6248c0fa43c58c0e09bc1a9872503f21bbc1078505069a56a417e43bf87920efc1e683d1021a4d6c1e2408f811e0b42206c40d218e00f2210c0df0336597c6aa42b7856e00f220ec15907850c1618283030649106e94980cc881f131c1ec440ba8d60bca204c30f0a7904d65a0813483eb0bcc1648407263a0d12010c02103e9064e010819283b300840ec40a580420292005c02100150c86010832082db00840b6404180420102203c021149d1016010966888070084b8543ff80425bea1fdc021298d0fde0108be487cb0084a3f43e3804223d21efc021138d0f760108bae87b7008463143d980422c3a1ebc02117190f560108bf487a3008461c43cd80422d6a1e4c02115f10f160108c3e878300845ec43bf8042289a1dec02113a90ede0108adc876b008456543b380422ae21d7c02116090eae0108b42874f00845b343a380422a5a1d0c02115410e7e0108a76873b0084552439980422dda1cac02117f90e4e0108c4886fb00845df437b804231a21b5c02118e10d960108b7e868b008462e433780422e8a19ac02114c90c960108b30864700845d542f380422c92170c02114b50b760108a1285a3008450542c9804228d215dc02115350abe0108a4a855300844f642a7804227f2152c02114590a46317918485030d1483b426da382007a090d32523c60482134c2ed05e229d211dc2f114a108de2c98075016a03141388a088463059c1a641ff8c0e164c134950d0c3a0b72095c59300ea02d40628269141103366e9803c80f3181c154812b055d008611880cd05e60eac0ff800100420efc11b8bdb23d6213c3fb8079008a0e4400f841925fa14cc5e94079819a0efc11b8b37004201e211bc0cd05e60eac01083bf1d122d74335868110b21eb411b8a29174908de5ae866b008a3cac00f4231819a0eac01083bf039e2d5c61d91eb2b66183442c860b186e1eb42988a29173d033617983ab072a011400f86a90f7a47c406642178c12119c9fe846083c718241a9826f01c23092078c15b02be024c1ab860928ee0db407841138a1e007a060d0f103c501e6179867f022619ac33f80390d02181c4278859102e1eb410b80c1046208744d38a2915b601e456f42318cfe0304183866b0d0221643d6884d0f16213c3c98607064e0de4b208adf2b760c8c11b88d4842f19ac340884f042e068455e4217a1d2214417983bf0cfe00e41188357042d08c633f832706f219ac3408d45109e05e456642178cfe0c9c41b86070bc2085c118822704763584402423b864e0de4566836711a908c61bc8fd31b2a0daa10bc66b0d02213c40b867f064e0de44398837043a36545668ac1220216841b382f10c6610ec8ed92131d5d07d611389ec83530ecc01e418da99e007a0bfc7a50f461fdc87890a309f5054635385291816217c31c95468287057c137818d0e4a17fc05085931339044e1ab803881df02a470c40af8b6e17040ae4029a10641f427b8f7a800713bc33c86ed2252366c0778003005a0e7c1d080af0052050c29085672d56044c00241438052366c07780af000619e4141802d17fe04a40a084072d56333c0a14029815e000c01485730aee2e62057c0af042e00f2057c0ef000600a489481a903ea05fc33c8283015e366c37683ed0726150c15280cb06e605446c941a9800600b489480ef02fe04a44b683651b35000e1188d9b000644240d442318462085e001821683530bdc0d442319b36178c0778da125964d342a281290a86364c019814103ea287c9b640ef800603bc10bc2f70dda0a5468c81a9815e370207ec2f101f903be0578d9b000603bc0d48d9325d205420d4c0ef260602bc0198679035237048de84d3050106a60779303015e0b5c6e04151a2123702077cd9b225219e40bf839312da038c2a18151063a3b9c014802d1b260df40948373197d02be11680038dda02bc27791291b36000c0778071073a06a2077c003015e13bc6cd80330dda03bc6c9934d2352159c44781511166181c18b85e3052239342ff40fdaade4612077c0af0e3a223c019867901fa44dc07740fd815e13bc8948d9b042e151438e812901fa001210bc0fd09de366c0018489015e44a433c86ed1aea387c2c293030d7a1b041b6942b264e085c25b92810009085e27783251b3503f62778003015e15cc2bb94251731000e07e84ef015e366c447815100064d320a8c6ed05a103f627780e3015e013c11880330cf20cd2071cb7d081e00f2057c4ef01c603f407680e9016e02cc05782a10cf21bb48948d9b0ec630440a88295042e33241bd42179b3644a4016912f030704a4002415198421bb460881511f0a4a9c10b4151807a1bb46088b7d22b25b1c094814081fb038c15082fc81c7274c07183990cf20a9c07e815109de2e020a8c0330a8a054207ec23b01fa12dc41540fdae1a038e0c18d9b22520b2435e86c10552148428f89d3073a) (ReplayFast.packedGroup 6 0xc9c00781d91f4a21945e3406984860cdc0cd83b5044e0f5ca068068805300a41fa8d96801b50ac0068211048a2e5a041cc25041234ca02ed13f0046118202dc865027d008e08b84b88037029c6fe40138642006c00995a9004609bc303838f06a6016c4ab8c77043a011c07090b314d200c49c3823102d2021c020405b8036004c5dc835b004609bc55f91d30066196c033805d0c1607ac60e834506ca33541c9401b802656a496f97068027008c137835300b6306cb94834d0be6004c70c9707040e006c074819680375c1c1a981f905f9004e1379729061a0c3c60d805b091e0d4c1a68607071e020c06b8167002602441af4013812e006c00940d784de5ca41878c1b00b6123c1a9834d0c0e035c7f5911906e631da041c26f2e520c3c1a9834d00b602cc0418feb067229a20f9c163003d07c604f837308c107ae16482a704820b720edc6a701f1064e83783f120e106167c690d509ee43320afc22305c1056e83f8df707e2421a061d3ed075d026e168810d064500ee0ad852105121aa404d815f030a00ec27c83d480770a2429086a90136056c0af81850b8a0234061803b09f2066a01dc6a906c20cac01d840a81871aa435687ad0d821af4061838506fa0bcc17582630739061604d808d05120c8c0e7834506c2030a0afc52105121aa435687ad108e1c04359801102be06140e782910091061629082890d52056c0af809b030a39841ea41858d5213e20afc52105121aa442f87f50136056c0af92fd086a52e20afc4a10091056e14486a90d5a1e2404685230792340419b40c3a30e35c4354885f21e2461c31c815a8137026c359852500221b8c1ad852105121aa435e808d0d82030c0af852707aa066c13180de82bf0a2435486bd011a1b041ec83dd04c60d1a061c6a90d5a1e2442f91d902be149c1ea80c303b60e8413c911282bf0d1c9eb82ba8137148404d828882b71af447486cf0c1658ba0a8c4051079050e0c7863281530ee4b8a40a18c1a0102046c0230071021e35490da80e301c46e34023804609dc1aa81750c0e250413780a9032a1784193800f205a3ae415e82010e3237f2011c0870046056c0af808d0502000430380152b464894050408d9362008c0b1814b011a1fe443986070286306c20c860b266a0d140e78fc7074d02368b480330602008c9328607002a079c70c402386aa3054043802303e23032011c087011a07cc011801506aa23b45dc865b06820be402e408d810e14846e5810b06aa3914011835b11da0c3c0a8402386b60234043852106aa031c0f58b91181a06140098022830b00b40858355010e14847228c0d02a30c8400a938712960c04019860b030a0d142039730811b021c2908355282e021c2908015011a0544136801f05460d8a0a8c0870a420a1a043c36b010e054435383550c0e09bc1a6819306b600cc12e837a82a3021c0a5815101360f6c6d693d1275a01020a8c08702961a9c0a88c1b0c160e220a8c08702960d6c0a84389a81e217a043c08706d70a24377827e810f1aa404383550c0e09bc9c3834d06020d6c2058395043a4b0c889408787320dac0ad816304de164c30380d72e2618040438013111e38621b5c399072601042c7836b07be0e241f18835102e101c2cf43e384de0984303862b2dce182c16f80a18142252a1ccc6ef05610e26250836a86f70dac1ea8241073102f606380b7017a261a1a4c403072a0fec9eb42d5875e088c1d142739c6238946cf403b844e032c01d414fab522ee426040a787e6425204dc3e506d6149c1bd400b81ca0abc005808527ae002c1ad809b05e60d9c1d9409b802235d2042c6a70d52090c179406b8f4a480c157400b81be0aa400580e503ba01ac1da809b010a03e41574085855e0f8c35386a905e6027c19683730c0a05a40b3811305de196415192ef0bf60b5413991f70ac600c4042846681370aa406f81dd01ca0abc1e480a72895002e06f80e5055e052c0a786a905de0cb41e4800b0942026c6848d7919590cb604f83730789053e07282af055203e406f406b8552039415786ab28421ab43d2874f0d560ca406f81dd00d60f241c482ef228e0cb4a2540e5855200cc06583b5076e50843d283490d56217c8ec8243029e03921a4c9b501bd0bfe30f834905fe5be2032c3ed00c900f61f7803c87e30fc401e43f387e600f21fac3f500790186030803c80c7018c01e4405894a00f21e9c3d300790f4627a8550879b13d487a401f8a22007a1e2c513003d0efe28a801e86eb145c00f43738856007a1a4c42d003d059e0b3801e867310bc00f42ff8a8e007a0b4c169003d058e0b1801e8547133c00f42898a3a007a078c519003d01ce03980f084cb177415140818d7e0202118c941046107e630381f881af5a0406b407b80e601ea130c3550811020635e808084630d4c92c40458d564aaa019c0cb046200cc00f8941008a0102118c0cb0066007c35481f5928201041328426808b1014b8a403380660ce402240cb84620bcc06581f5076908c617986a7102220d441180410cda163c3068a5d21b60d2431640cba75a0bcc353881110e2032c1db41f582d60eda072d66d076501ae0358041076a1aac3ae406b84ee0ed43558593007601aa065cfc70765026e3b082a900160edc0ee809b04c248cc73f404586a6181c13781f512ae386477d80e5008a)) (q (ReplayFast.packedGroup 6 0x4512031c00102ce0d6c4b6815b0d4e0d9c0b48063036605dc728914482ef00044b684ef0a6205b6a6a910a80c700040b484ef0d8a2b6c031834682d3000427786ed052a070c8108adb0586359c51d4167ad8656ea0afc1cf06ce2aba0adc04313c5018e03183d3218104e60d98b3881b318140f840ad81e21602031d3e5259a0fa486990cf17725cb2030c5dd0495002e000800b09e2424202bc01f077e123439a400b8002002c00780570272036406480b71bee056c843913f0922124c8479097269a0b145dc9073015a51f4031806120824ccc84a91f905ea1c449468eb517822b820adc139079e4afc0ad40d982724afc447915102a902b684881bb03623cf40998fa08017000409c90911bee47b482080d900a6082427791bd1ac246fc06280c905660b648398d930aa6425c84995d7090206fc0cc800b015a0bc4a3b879f06de2b7c5f3943882733f5c09c904104ae37da09cc29b212a003c2f185c3059601fc0ad400b897203bc09c81cf068e2b7c4a88bdb0352456c08e87e70fc6002a09cc001080a04e434d8d49249a011457d4139880a34749268afb160e06a40bd411f805e29a41359728821f08b484f819905ee337207cc22d213e066417b8fcc81df012406f80d783665972034c347285e2ac2021c06901c2010c0e780490dea035a021c0f9021e03bc0008aaf02b217740218b6481df000407c80ef01c2043c0e7804903ba05642ee8d19160616bc11e84f119ed045e00083530dd219e4137860712a62e5a087c0e1009206ac0e740f9960e2da4077c1cf01c201240ee81cf02f253e2070c00100060384072cb070002000c5b48001039e0bc418180032992089c0d081df035a1e1441a8c5b103618ccaca83f50b49038603e8aaf039e03461b386a7230101a600080690092000c0688c4c80d3038403481cf238e000420281590bba2bf4021805880d3073c0ee85af29ea471c354863d0f4a125c25088171876167c302806881c31a9c0e781dd0b5d035e35381cf03ba2abc42086ad02fa45a43d6874f1e4e48d452a838b16560d6c16f826f027103460e78b5f04822bf2067c3d320d9032e0d9973081870bfc04d40c183663cfa054c5250a520a240f940a78cda19bc02c40a5836629640b240a183664e5a04dd4fd09710246000824d03fa196478e403d807a026c85b403d8122385c01e8e208137430c1f88e2a812f09cc2c383f5030902461fa83f32161023e10594d88037006c846408d86aa543c30380ef04de38640f3834c810b093412580c5249501feb4591bc80df428485383f11c0d01b6506911b21ed01ae84695df2e02006a022c18f1cc1010692680de8077000434e867b056d00e625c80e280671e6c06040219bf242041f89088802703148bd400b8e02202c0db400180260004005803b07ee073c1cf834704520712000c00b0076004c1fb83ab2a62181c35386a90d560e541eb800106e6027c1c8820e802700e4010800b0076004c303840300660b241ff808e8067002c0108013080601bc03540218002181401d800b00da0084354864106e65b7c02091df00021aac168821d084e088c1de4021807601b4005800108661b1403586ad0f5a00841de82ef27ae480c11186ad0f12478c9848044804300040fa806d0076002c3568789004200ca036c00b039201ae035806d043a01fc000842705a901fe036806b00260b52036c2f100d6002c01d82a500da0d1400986a707461ab488980f921fa1eb43be8369037a0e2a036c3a726124c94354878104861e949b4804880d70c8c178963f074d002e1d7803b05520edc01d80e500160abc29282ef00fe02341ec84c700da01ac4088085019e037a035c03b01ca01aa046c00b0a4a0bcc353881110e2368c1d9407f8076002c29283d900fe047c06f407f810a4e6a036c1dd01be05dc9bc8242808b06c4423877912de43fc145810f057e034403f83710f3a1c4201dc08d008a01b401d8345039e09041d3408786e6181419683bf0cb227ea01dc045060a024403683fb0076021c04b8bbd05c1025e1fd808704820d241ce408787560e541cf8097078219c404380a11839025e35583b9294d00ee03683fb01221aac022803b07560e5433886ad183a1e6c305860d258a5b34020403b80da0fec048804506ae00ec3d0406d808a000404886ab10be1ab48ec8789012e026c036839e813702447798044812f024402286ab0d5a1e244238779000200ec0fd809704be38140a5809b02da1aac356878910be4764036800081374a54870810b19860b8204bc0011aaa0874197815e812301141eb8091064a025c19a8001064a181404d96df03120dca04dc0a50081025e00083230c1225fc354837307ba5b7c9898041075a4cea048c3d7064a09041be4045808a02341da40878ce21aac42f8c1d23b2182c0438330800f18141b98593000e1804305825f0d95021e12f8c04808b0edc1d9835d0d56217c02291d90296439412f808701960004606947703ae0aaa043c3b707661aac1ae93d7055d01a61d681f080bf07541e84033a3c6026c18c40018066000435583c9075e103c061403380be000601c80690d5200040198941056a0102000c337076a01a4b1887e506461324043819b0dd6000404d9432810f0c8c03483370c0e1aa41dc80a928f25b8c02040698486181c034808d06a6250413781950bc2) (q (ReplayFast.packedGroup 6 0x23c3058053000a042c6e082df25f60bdc92e80e303b2003403c8d65075a154c0f38887003e03bc71a82271ad101c605b80b3016a01c497f408f8d6a04b45cb82f71b790226013802b00321654079802f011e02cc044802b0032077ca4982028113197407981350d6a1ac40bd8027005600642ca81df016e02cc05a802f01124544a6c85d11ac24b6c8a18d148113197409a86b50d6602dc0d181a501ce0224185915101c5079e71683f3218903be29380ee83bf03ac0ea968b01c5075605b96ca83231014a7940a9808628aa04ed2c701c500ee17b8dc0801b003400580a90276079c01d8e2703e6038c0c8809d03d6170ca798e3703bd064671381f301c60644a7985c301ed064671381f301c606d417b81d5284e16ec2e181bd0322077a0f9d2bf1fce095c129906120425a2c8f941eb801a1ac42f1803a813b07ac006809d216a0de485481f183662eb20efd03b03bd0276054800b001a079c01d80fb03d6038c2f185b504ce170c2dd81f1225e5abc6b981f3059a018c04e41f58366073a0f9ce11067e40520f8c1e7045e0d540b0828923ba17ea0f5c00b001a02a40f3803b01f64b2c1e1968b1b420a5c188822f225d079e0058037025a43420c8c3530096223c38e829d1ae60d8c0c88160801b00340b18e2683bf002c7f480951fcd000620e80008007000c00041d9871a00020eac2a10001055e0ab800083a355ac00041cd84b200020acc1590001049e0938000828f051c00040a3814600020b9c173000107261328000838f0a5400041c59aee00020b7c16f000106fe11c8000837b18fc00041bb937200020dcc1c7000106de7078000836b3e1400041b192da00020d7d733000106b6ae080008353360c0004197a25200020cad56500010626ac08000830b4d34000401d803a00020bfd105000105f64b3800082f7366c00041799b2600020bbc6a5000105d6351800082c713c4000414b89de000209ac69d000104b634b800082471ba4000411f8dda000207dc691000103ce33d8000817b177400040958d360002030c69f0001014e3508000809b1a5400040378d320002006c0a9006e00340298061012a277c005813b009902566f08fe8809b002c0008415082e0e6c0268d9b23fa509c09a857f026e0454ad18c0d0062047c1e6837280c30bdc029c03700c24192006c03700c241940008d8923e619ec01582132b9213c435886b505ee003420b403780c202a404a800100161a6c0968137204200042ee800b0d22014c6c4960d049e442413a9401049a3f2c7998f9920ce0acc01b8fa700ca1c1c0ce93330902417c1d49062812b018400082530bba002c34d8095297e18cc1d6883501c6205c2d0858d0c0e539c05e888f07d5025617b822d1f95018612a80a9012a03cc0268061005e095c7f48fbb042a084488493bf07950186000809504ae3fa40308fba81e7000404a84f1082e038c2ee825705ca3eea04ac0a90002002c04a960d204a1a4434b9327050a0834079971a812b000400580fb012a105a07dc00100161a6cb06902081ef346400040a9800206e478a40958d261a64ae4406380fa015a02fc04313e9015e000806300ae057c353877f00be2aa41a3852b10ee131c2ad860b101620343f187f109ae41b427483cf063620b42c685a915b63c742ee81b280bf1dfc031805702be0d9c558852b098e156c405880d0fc61fc426b906d079e06cc02b815f00c600041d6800b09e2103434b816706ce471c1dc89d905622ab202bc0570002002c854869b2155015e07d806306b6015c02f8f2527221b14ad483791772074450f800b0262074409489e52c56005c60191550129017e00580570d8a56a4098895905ae2ee40e88a1f2b460de407d80630aae0d5402f834f0346197414480a90245017e2ab86c502ed015e03180fb00ae03dc02f814b06b61b141bc81632afe2bf202fc1cd0d8a0a040a5835b0aae3c941bc8bb906fe0ca40b182b305ae14a402f941b02fe3c4c7a6902320722aa409295250402086439840f786b6018c79289e5068e01a46b58db480af0d6c03180571e4a155c36295a92e3e0de4194835b068e27940ee83871eb23c8c3d580f7101e44b202bc17506b603ec03185570d8a0de45dc832900ae14a402f8f4d1f163c946df40578d8a0de41aa855705122e44476865d00ad03de0da80f682ef058c294812387a20b9a07dc1770d8a002c1bc8329026e04ec096835b0216018c79281791e96389c7d681af01ee3e2407d81cd02c635ccad1818481ef048c07b876682f32ec4557815f0ce2500a0bbc10b00c6002c09d812d026e05dc0bc815f1c4e3d2c5d8817b15520c7c8108d61206e05f40c483512e5203ec4228a3b2d5e3f9c13e8ed28313197432b820705a606167f3825720c105f61aa8163069905ee7d683670706077483089d906aa058c144834d034a09c4147920a82f3002c09d90a882ef002c09d8167215103ce18a91110459018e06f80630d4e03cc8c08aa881e700040bb959500c625b40ad86a70ce220440d993a30f1a4514079942882ef018c353817723022b6a0bbc063016204420b6c0010dda147c60896db0b01044655489a1156d018e000896d02b613bc376835b02ce018c0b68295156e359c51b8353062e53541379699022105b6000896d09de1a9c0bb8ab71ace28dc0b68c1a82ef05dc8ea81698366) (ReplayFast.packedGroup 6 0x20c409480c7141a002c016801b227e45441d2802906e900b60078163004200ac09491fd00264afc6de402b801e004c0b1814b0042040c0828da10e3a0c2400d97011b79006e007816302a9004e01080132c565b8416b802b020a256412480af02f9004e007814b02c6008402880f3002616dc2e1801b29260314506807f02a9006e0fe815d018a08ca009c05101e6003c0108133025e052c0b1939100c21acc35a81a3002620c4094806d018e006c00bd13f265a025c1e240138042003c02880f300c21ad40be81630056005c0168103020a24141498da1210a07c40094051810a0082026d13f005a040c0828da1258e0dd4184809680930084007812f257a00b4036403b87ce0fa401680c7025100e60868042805f12e404f81230c0a0dcc061402588c20a0c10b4021801e058c01040238d6a1ac46b08083059647b45cb4021805e008c010804901be00e401284b90016063c61e807b16b10096291800f06ae182404981610b4601340358d61004900e617b822d2cbe54f47e2402f804200ec011805100d201bcb8082c7237a01fc01792bd05e200e46ef406980d201ba03dc1b329d2532203ccc19045901a600784b92e0236f411695df009a09ea02dc5d50c364a92029c2ed047501460e7803b068e131c09c403f89422ab201cd03f07e240f2011c021007200ec011803f00a601440ad80432aba28aa028c0cb01be014405381b309ba1f843f590f10fda1eb402d806913c9016ea4b852b019e2b6a029c5e302f901465918b11047a19d41e991951f02367201fc05f0196030455b4023804600ee0b1800e8073003c0b1800f004200e4026803b02b606cc8428dfd1b424afcb558fdb00b6095c823403b804200fa01cc0f30042018405e8039007600fe06b8049039e101406e403b817a056c0d984dd0fce1f9440d80bd0366390201cc0f300c202f4011c023014a056a011c10b0042089c011800b223604fa011c40504560122010c14b001d004e0c98dee801f004c24b80210d4e50b401c8013092e003c01086a70c1a09a49d1401380720084009803b004e008a01dc00f045a0bdc01f8a6f1f89009e08f85250a6602b2011c00f045a003c17b80211b5a09a47e28225164d003e01d8027001e031c70481290e3a36f2007c053004e00ec01c819700f2008c8fe899d025200b41f5807b001e23540288b2e80f7009c01191fd0e3a04a2011c07900a6009c01d8039032e36f403d83eb00461c7406a86268047003c0808023165d01e60298027272200ec1a9834b0cba195c0818129029247f41428dbc80a7009c9c88197177256a4b158379017e4552013c03b032e009c7d18c96804f004c0138197007226740a281a90076277c6de402780f200e4013805307d6004c0bb8401028a06c4897407b911e36f2029c02700421244ae84027804e00ec64b4027807600e403c805306a6543c8fe8e0900f61ee4b948657004d01ee70491fd032e02d407480ed0026047c6fd844080a7065c83a8649165d00ee01d8d6100f60204079805305f634ca040c24b13165c2203dd1fd1c1248e201dcd61044203cc02986b10d6a00964358082804301e40cb80250042267417b91fd2b4641d401d8c1b165d00ee01280790042065c6c4899d1c1200ec32440798026047c0bb805301e6178a037c40500150096012803981e6009e029811f0025009664b9043004a092c16c81972e120662012c24d192d008e0078099011616b4a5e4021817a05d2009c01301e605d402980bd0d621acc01c80252e46002c0118021192e49549694025802605d405e8e092e02002c0128cd3004d00e60098175017a16ec8448039070200940054039802605d42de8c968027065c0379099185a004c01c82fd2b5a065c61680132036376c03d809f010d01be037807900b2065c2928d210102037c5f98c6f03424fbcb1240818a5649345914079832e26744c58c9680df426c0379109032e267464b407194de14aca9e406fa13a01bc324860d032e03e43038197049e01c402986530bf901c635a824f01f20b8ca04808280df0b9401d8e09090a56b201dc3eb111e57a201cc013275d009e84083f51bf100961f98df8803b0074854401f82ce57dc56f401d9c0e0fcc853400da0a600340a34005803a00142f1401d800a00bcb4580cc801b0fc40b94005801a181400e800d0d7e00bc0138019000a29a40f04005811200bc00c83c701e6003435880530d7a077c05b81d501c612e4959801f0a12020401580191e2e001200fc02f00320f1c0ea80e301da03cc10581711b81007600e95a9005e00641e3800303aa00e200ed2c12b5206fc006808901e61ac402981df0166007a006c0b7005e4544b45800d011203cc0ef80b30056006407180ed01ce00741b686b506ae014ca4980058232001200ec0e301ce03b40068089016a0074ad4806f004a57ac01d822d1b8100ee6b091a71d050096ad4865d004e00ac00c8595016e02cc05a802f045a00940bf8d6122863e74b1486b50d82034c6cc92b3013500962de821a803b038c04481df016602d40918003032e12e400e82b1003f00ac00c81190305007630c81bc801b003405a802501e605c401d800d032e077c044802b016604a400280f3003205c40f28071023100360448027005600642ca80f303be02dc05980b5005e082c0ae81e502e229a48a88129003a)))) (q (q (ReplayFast.packedGroup 6 0x40cc8010802f057c5834013ab8a2bea008d09f030100060ac80010022000c06f840500260d1c0e7852703661122009c00301be0bc420281510c66149c41a80a115f90046354924c800305ec0008017002208fc02f8043036a03dc0548a19047a028a008c1b3002e004401680110002027c001860900ba00bc009402d845a05ec00580031f5603fc7f040118246000404f8011055a0bdc95f802d01ee3712016d2bf2d16048c000809f00220ab417b8dc502460a7a008c011024600e418e8283002e000404f80032c6e0dcc16d80f706b24afc10b97011b89005e01d801102f6002c00b818d024600e418e800104f60bdcb45802c807700440bd800b002e06340918039063a000404f8003002628342608e4f01ce00ec1cb8d5d0d7e11a2016c02d2aaa3712016c0f7036e175c199828c8003000c25c802d0002004a016c17b0016005c00881b5227e00b418e8299031a010450a891c808306d40169151074a44fc1df86bd0c2d00e606480c706ee065201bc03700fa2aa40b58aa6806f182c01b860d0d4e493455b40378d4e01f45548aaf0a620bc48ea8181017a05a2011d7090c0e0d4c1378023183500968ea8fec80473e8c612402192ae306c4cb826f2b46196cb4d401d809e3852005c13d0015006e096800a803303ec00540178276002a006c0950015002601b800a800b002c0068019012a02f400480050786038c2e18e13202e005c12a9052802f002c00c80bd000a0f0c04a800901c6170c00b400d8016006404a80bd001200141e180e30b86003400d83f5002e37a200dc00b003202f4002800d012a00241e180e30b86418400bc2f7223e509c7048a1b03fd00160058049000a002400c80bd025a025407980210006147c2c0801706f2007c00e833b258d005e0058019009200140108023012a147c004812d0b02149400180bd01e6075c1bc801b0c1200942468343063a005c00e83ad023a280200dc00b0046000c05e809501f2006c0d9951d0241008e0ad8227004500860248005001200644328bc3001602f404a80210072038c2e1819080735a2c8de81908043066c3558040800b01344328c75178600141a98038800b002c00c8bc310ca02f404a802101f206e40fb8005237a002c11680951b8100863538021017a0592026c00b00320024096809503ae000c28f858102a603e4292801b009a0146176822d05ee06ba026c00b0d4e0254028804d01c101464e5816d1399013628f800b012a055cb498a3a8093002c00c812d0562002c0248019025a09ec00481b1017a101421040498016012400c812d04f601441cd8009012a072402640518016006409681e903de0ac40798605222a257a024c00b0032025405e800901c6170c096827b05ee01e46e0400d85e207d2004c00b0032025405e80eb0012107c1e184b90aee0814893812d01e65b247d9800c8013002c0758019017a04b40798009090a091c02482ad06390126005801905ee125c04a81d7009208b47e6883f1ca1012600480610016006405e80950366449c2dd8185033203ac24282470b8601441fc804914dd014689f8235022500360058019017a449c04a82f7001a018453781b3215e0ba485c40498a6642e2004c0eb003202f40048f4903da18142c9807501e612b4600812b046e257a009c411002500d6144827e8033002c09e80188047000c072804302b6073c60f8a04803303cc09a86b5023e006401a886518ea2f0c0118039ae0e09bc8d88a0e804700e401a817b06f203cc09a811f10ca00640118e0a8073002c0798135023e00d44328137003205ec500801f004600e46c2403581e604d400c8023001604dc00c80f3026a1ad4358942b026207a4a8180f30b26287200cc0f3026a047c0bd81d70032037ca9e803507161e943c0804906261904a5b4049823e597a01acb3f14e60ae45fb4019801603cc09a81370092006401a80508093047c35a86b32a0a02e201ac17b01e604d408f8049003210541e78417075a018c1f0926b03ae00d4021805b068e0e2c3d287810fc6383458881db148500d6005817b01e604d408f8049003210541e78417075a018c1f0926b026e04c40eb8035056629f402d834713ee28bc30a94c280b70bdc834852b00b5018e0cc8a6f0cde14ac8b5806185e2073a01ac2f7006a016e0bd80f8806b00d42959068806b0d1c01a84731bd23cd477a80db015500d66f58f371dee036c01a80650e0e1cbc95a812480a305ec026c06305ee0664830401985ee03cc09a811f02f6075c24b80eb003202ec0628caf045a245c210804d0332427c7e8404d8d4e01442af4019809203cc09a811f00320f847a9804d1ac2171c6d293be80a301c429594b7068d013611682f71b8900660bd80f30826016c07981350bae061c3588d61237a00642cb83cb088a1802024c0f3026a047c0248f49058e122424280910ba901260798135023e0bdc83590d1080a54f201ec4a115a100ee07580e7033d00b63118491030900ae0a5841a80531aa40b24021a49a056a00dd1d5256a394200bc14b023e02742c040138016038c04a803c801f002c07180950821002e00781630016178c010800f02c6002c01d8013029601aa005c01301e6002c9648021001e04bc079800b00c21acc9c881330d6a068c0b1814b009201344188129018e005a005c00f0042052c0b193910056) (q (ReplayFast.packedGroup 5 0x178c00280170c164eb4b238abd04be006441a81430c662b4424b8405003b304406f40198f260cc45544017802a18b441a88170fc6167c32184d7039d0056005801515b5002e2d3800b0b4e001c00682df000603dc06f8aa9002e269c10e8dc0802f205440e8821101e4f8c30586292a660612005c00b05e22aa400982f115b60bb416f823d14763be4440401580260bc4554867105da28ec0e782df000e006400280bd0366005c00f8abd060e00543058fb2802b0bc40e781b30ce2005443182510b49005e05e8005275a005477c85a4802b003440a881721e220d4364862b0a4a125c202858301bd002e009801f05e2002a009c2f115bd00463548034801300340e882ef1a19001e008807d000e000400480df00260d6c00f81c50cae03cc116888f2e52007401540138012008406f400b80162b6a004c5570012004400980570972058c003822d0d4e0004a1680150c16008a009c0110d4e155c00488110f4a00f4604803e801300440048007045a182410e801302c60056000803880271a9c0b286ad10be45c40e7803315850026003888f045a155c008800106a600242028057029e5c0460a833d13610026003822d06a6223ca128001002600b40048073000a0052009c013000e08b40f18015800e08b4000899d0045004e003871d1ae6058c1168353000a05049c896e11829002e4d080b1155100268ab80090096011c027819f000a002c20d4009802a00c453f811510de0984ad48bb91445001e00886a70002001c08f81c501e600240138017003e00bc3c1801315a2359c0a98a3a80270044000801f0296047c1b3801302a60092017cab706ce2b6a013c009000e00860a581c501e6004408880b115b60164ae180fd092e009a004c0070296089c7f640078076012406f804300220104338800700023074605860b051209fc0108009005d0126021800700020d6c046801e8087004402082f7008603447288a3b05da3f42021c04100224e1412091691ca24c92020c04105ee47540298fd08083004401b80070d4e11aca16807d007f00fc06f4007800e037c01dc07d0021001e008807d000e0bb416f815b00020044353881102ca1e940b1807712ae00e600f802f86f242b2003c0110d4e49440178007030203fca5b8e50805f000400886a715a2004c8894007802200043538067003e444c554867100ce2af400f830722c20b040038ada802300040848adf05e22aec008963f159900460008109002200bc56f80230c1656da017c00102122b7c17886ab159a043c011835304de181c3058d110c5a0b3c41a8993172d00b644780010c12270404989d1264e074c7d1836c8023) (ReplayFast.packedGroup 4 0x46141ad8c1b125a2b32001c0070036000c58383b915f6003c00280bd1646163c009800b22e227bc10e846a801f1aa4355809f055a2b32005c0070036003400093a30b5e125c0eb81dd0039000e1d68007000a02f4007815b0772002c000800301be001c00d82f1039a1aa4355809f01b20ab424b91c713b5002e00180df000227845568af72d7a0bc456081890015003e0038005017a00040dd800f07722ab457b82f112162b0402a8116801f06ec00180df000e006c0008af105e20044928400b92ca045a002c0050366062c0ad81bb160d001600385e302de001c00d800100262c1c55d800513de58fc0d58acd01be0d4c01480f1062d0016003801b04f6001c00683c3252e06b40e590528003001c0008a3b1ca20142000c8cd039e0014001800101be2aa400a80bd15b6070c2c7800b0cea003c1e783fd080216c44118829104a205c3b488370b3e269c936825b0c6618b41d883bb043e2b44b2780db0936182c30881bb0e0e05e40c289dd033a069c1ad852501b203d40a6811b0381003e0028001039e005405e8adb0016070c07b800d11a633dc7fc91fd024e003c1d68b32802b00040b785e2800b005456f86a7039e001c00281b3017a2b6ca0989b2800b001c00a8adf000a02f456d950928da26ca002c00700360034303801515be))) (q (ReplayFast.packedGroup 2 0x2aba001c00105e2000c353883900060004305860d000a05ac00082f100061a9c003801b001a444c1ad8c1b15822b240e38044800b000c305800105e21a9c003801b04f605ac889800b06b6306c4ed4003800a000c00082f1031238fc0e640058006001c00280bd00022c8ca84881f102e1eb441a95710c16) (q (ReplayFast.packedGroup 1 0x8b400082f1001a03e40d780f7044a47547fc823d1491001605280048013000417880010d4e20e489d8036800b000c17b8001000e29040048b07020e) (ReplayFast.packedGroup 0 0x848007000a02f4004800305ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35081 : (runProg 6 (evenMask 217) (s35081,get4 s35081 0) p35081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h50 h56 h64 h68 h76 h84 h90 h91 h96 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u52 := (R u56 (R u50 (R u20 Z2679 20) 50) 56)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u54 := (R u62 (R u56 (R u50 Z2783 50) 56) 62)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35081 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3753,(R Z7590 u28 28),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z4966 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1850,(R Z5654 u107 107),Z1850,Z1850⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6848 u68 68),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z270,Z3931,(R (R Z7744 u28 28) u44 44),Z270⟩,⟨(R Z1097 u30 30),Z5251,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1997 7),(R Z5975 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6945,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4322 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,(R (R Z5375 u90 90) u106 106),Z1235,Z1235⟩,⟨Z2323,(R Z6495 u28 28),Z2323,Z2323⟩,⟨Z3335,Z7147,Z3335,Z3335⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4555 u106 106) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1605 u91 91),(R Z5509 u96 96),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2501,(R (R Z6744 u44 44) u68 68),Z2501,Z2501⟩,⟨Z3564,(R Z7375 u52 52),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3784,(R Z7623 u44 44),(R u65 Z26 65)⟩,⟨(R u50 Z873 50),Z4997,(R u50 Z873 50),(R u50 Z873 50)⟩,⟨(R Z1895 u53 53),(R Z5679 u107 107),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2866 117),(R (R Z6867 u52 52) u68 68),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4087 u107 107),(R Z7772 u44 44),(R u7 Z305 7)⟩,⟨Z1118,Z5296,Z1118,Z1118⟩,⟨(R u56 Z2044 56),Z6038,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3120,Z6981,Z3120,Z3120⟩⟩,⟨⟨(R Z514 u12 12),(R Z4383 u106 106),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1361,(R Z5410 u90 90),Z1361,Z1361⟩,⟨(R u126 Z2390 126),(R (R Z6555 u28 28) u44 44),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3385,Z7194,Z3385,Z3385⟩⟩,⟨⟨Z700,(R Z4618 u107 107),Z700,Z700⟩,⟨(R u65 Z1695 65),Z5534,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R Z6779 u68 68),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58)⟩,⟨Z3613,(R Z7448 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R Z7692 u28 28),(R u1 Z43 1)⟩,⟨Z932,(R (R Z5198 u90 90) u106 106),Z932,Z932⟩,⟨(R (R Z1948 u46 46) u54 54),Z5725,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2944 57),(R Z6891 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4235,(R Z7823 u44 44),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R Z5329 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u120 120),Z6202,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3209 126),Z7006,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4438 u96 96),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1484,(R (R Z5438 u91 91) u96 96),Z1484,Z1484⟩,⟨Z2431,Z6650,Z2431,Z2431⟩,⟨Z3446,Z7262,Z3446,Z3446⟩⟩,⟨⟨Z728,Z4707,Z728,Z728⟩,⟨Z1751,(R Z5587 u96 96),Z1751,Z1751⟩,⟨Z2648,(R (R Z6802 u44 44) u68 68),Z2648,Z2648⟩,⟨Z3656,(R Z7499 u52 52),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3874,(R Z7723 u44 44),(R u20 Z157 20)⟩,⟨Z1044,Z5223,Z1044,Z1044⟩,⟨Z1971,(R Z5794 u107 107),Z1971,Z1971⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6915 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4278 u90 90) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u20 Z1183 20),(R Z5352 u90 90),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2207,Z6371,Z2207,Z2207⟩,⟨(R Z3259 u125 125),(R Z7036 u52 52),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z632,Z4483,Z632,Z632⟩,⟨Z1557,(R (R Z5465 u91 91) u106 106),Z1557,Z1557⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6716 u68 68),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3503,Z7326,Z3503,Z3503⟩⟩,⟨⟨(R Z779 u12 12),(R Z4941 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1797,(R (R Z5610 u96 96) u106 106),Z1797,Z1797⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6830 u68 68),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3707,(R Z7544 u52 52),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3758,(R Z7594 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z4972,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1858,Z5661,Z1858,Z1858⟩,⟨(R u126 Z2818 126),(R Z6853 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z288,Z3967,(R (R Z7750 u28 28) u44 44),Z288⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5258 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),(R (R Z5990 u28 28) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3102,Z6963,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z431 65),(R Z4339 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1250 57),(R (R Z5382 u90 90) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2334,Z6515,Z2334,Z2334⟩,⟨Z3352,Z7153,Z3352,Z3352⟩⟩,⟨⟨Z681,(R Z4571 u106 106),Z681,Z681⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5514 u96 96),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2505,(R Z6756 u68 68),Z2505,Z2505⟩,⟨Z3570,(R Z7388 u44 44),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3792,(R Z7630 u52 52),(R u65 Z30 65)⟩,⟨(R u50 Z882 50),(R (R Z5012 u106 106) u107 107),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R u117 Z1903 117),Z5686,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 Z2888 56),(R Z6875 u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z309 7),Z4115,(R Z7787 u44 44),(R u7 Z309 7)⟩,⟨Z1124,(R (R (R Z5314 u90 90) u91 91) u96 96),Z1124,Z1124⟩,⟨Z2052,Z6054,Z2052,Z2052⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6988 u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4403,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1447,(R Z5420 u91 91),Z1447,Z1447⟩,⟨Z2404,(R (R Z6563 u28 28) u52 52),Z2404,Z2404⟩,⟨Z3412,Z7204,Z3412,Z3412⟩⟩,⟨⟨Z704,Z4643,Z704,Z704⟩,⟨(R u65 Z1703 65),(R Z5544 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2625,(R (R Z6783 u28 28) u68 68),Z2625,Z2625⟩,⟨Z3617,(R Z7457 u44 44),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,(R Z7696 u28 28),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R Z5203 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1953,Z5752,Z1953,Z1953⟩,⟨(R (R u57 Z2948 57) u58 58),Z6895,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4255 u90 90) u91 91),(R Z7829 u44 44),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R Z5335 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R Z6255 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3232 u64 64),Z7021,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4450 u96 96),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R Z1495 u125 125),(R (R Z5444 u91 91) u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2443,(R Z6683 u52 52),Z2443,Z2443⟩,⟨Z3454,(R Z7270 u52 52),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z740 71),(R Z4921 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5591 u96 96),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2656,(R (R Z6808 u28 28) u68 68),Z2656,Z2656⟩,⟨Z3670,Z7515,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3878,(R Z7727 u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1053 117),(R Z5235 u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1975,(R Z5816 u107 107),Z1975,Z1975⟩,⟨(R u57 Z3021 57),Z6921,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4286 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1191 56),(R Z5356 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2212 u44 44),Z6398,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3291 126),Z7090,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z644,Z4508,Z644,Z644⟩,⟨Z1563,(R (R Z5472 u91 91) u106 106),Z1563,Z1563⟩,⟨Z2484,(R (R Z6721 u28 28) u68 68),Z2484,Z2484⟩,⟨Z3515,Z7335,Z3515,Z3515⟩⟩,⟨⟨(R u76 Z785 76),(R Z4945 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1816 u107 107),(R (R Z5617 u96 96) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R Z6835 u44 44) u68 68),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3713,(R Z7559 u52 52),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z7602,(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z4983 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1867 u68 68),(R Z5665 u106 106),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u56 Z2832 56),(R Z6858 u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z292,(R Z4063 u91 91),(R (R Z7759 u28 28) u44 44),Z292⟩,⟨Z1107,Z5267,Z1107,Z1107⟩,⟨(R u71 Z2021 71),(R Z6006 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3106,Z6971,Z3106,Z3106⟩⟩,⟨⟨(R Z461 u12 12),(R Z4363 u91 91),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5389 u90 90) u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2344 u125 125),(R Z6527 u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3372,(R Z7163 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z685,(R Z4587 u106 106),Z685,Z685⟩,⟨(R u1 Z1666 1),(R Z5522 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2522 57),(R Z6761 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3589,(R Z7409 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,Z7657,(R u65 Z34 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5034,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1919,Z5700,Z1919,Z1919⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R Z6881 u52 52) u68 68),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4199,(R Z7801 u52 52),(R u71 Z319 71)⟩,⟨Z1128,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1128,Z1128⟩,⟨Z2067,(R Z6094 u52 52),Z2067,Z2067⟩,⟨(R u126 Z3201 126),(R Z6993 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4422 u96 96),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1469 u30 30),(R Z5429 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2411,Z6611,Z2411,Z2411⟩,⟨Z3424,Z7239,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z713 7),Z4654,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u50 Z1720 50),Z5559,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨(R Z2637 u52 52),(R Z6787 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3633,(R Z7485 u44 44),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3860,(R Z7703 u52 52),Z88⟩,⟨(R u20 Z971 20),(R (R Z5209 u91 91) u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1960,(R Z5766 u106 106),Z1960,Z1960⟩,⟨(R u121 Z2953 121),(R Z6899 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4263 u90 90) u96 96),(R (R Z7844 u44 44) u52 52),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R (R Z5341 u90 90) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z6294,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3245,Z7026,Z3245,Z3245⟩⟩,⟨⟨Z620,(R Z4465 u96 96),Z620,Z620⟩,⟨(R Z1499 u125 125),(R Z5449 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2451,(R (R Z6695 u44 44) u52 52),Z2451,Z2451⟩,⟨Z3467,(R Z7287 u44 44),Z3467,Z3467⟩⟩,⟨⟨(R u71 Z748 71),Z4929,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1770,(R (R Z5598 u96 96) u106 106),Z1770,Z1770⟩,⟨Z2660,(R Z6812 u68 68),Z2660,Z2660⟩,⟨Z3675,(R Z7520 u52 52),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3882,(R Z7734 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1064 117),(R Z5239 u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1984 7),Z5852,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3031 57),Z6926,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,(R Z4306 u90 90),Z387,Z387⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5363 u90 90) u106 106),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u76 Z2288 76),Z6422,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3317,(R Z7105 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z650,(R Z4515 u106 106),Z650,Z650⟩,⟨Z1579,(R (R Z5480 u91 91) u107 107),Z1579,Z1579⟩,⟨Z2488,(R Z6728 u68 68),Z2488,Z2488⟩,⟨Z3524,(R Z7339 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z797 76),(R Z4952 u91 91),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1822,(R Z5630 u96 96),Z1822,Z1822⟩,⟨(R u117 Z2755 117),(R (R Z6840 u28 28) u68 68),(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3719,(R Z7568 u28 28),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,Z7609,(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z4992 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z5672 u107 107),Z1871,Z1871⟩,⟨(R u117 Z2862 117),(R Z6863 u68 68),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z296,Z4076,(R (R Z7763 u28 28) u44 44),Z296⟩,⟨Z1113,(R Z5276 u106 106),Z1113,Z1113⟩,⟨(R u56 Z2033 56),(R Z6018 u68 68),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3116,Z6977,Z3116,Z3116⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4371 u96 96),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5396 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2377 126),(R Z6543 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3378,Z7173,Z3378,Z3378⟩⟩,⟨⟨Z692,(R Z4595 u107 107),Z692,Z692⟩,⟨(R u1 Z1678 1),Z5527,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6772 u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3595,Z7439,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,Z7679,(R u1 Z39 1)⟩,⟨(R u20 Z919 20),(R Z5194 u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1931,(R Z5715 u106 106),Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z6887,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4215 u106 106),(R Z7812 u44 44),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),(R (R Z5325 u90 90) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2077 u120 120),Z6122,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3205 126),(R (R Z6999 u28 28) u52 52),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4430 u96 96) u106 106),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1475,(R (R (R Z5433 u91 91) u96 96) u106 106),Z1475,Z1475⟩,⟨Z2425,Z6634,Z2425,Z2425⟩,⟨Z3430,Z7247,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),Z4670,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u50 Z1729 50),Z5571,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2644,(R (R Z6791 u52 52) u68 68),Z2644,Z2644⟩,⟨Z3645,Z7494,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R Z7714 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5214 u91 91),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1965,(R Z5781 u106 106),Z1965,Z1965⟩,⟨(R u121 Z2961 121),Z6908,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4271 u90 90),(R (R Z7849 u44 44) u52 52),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R (R Z5345 u90 90) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6334 u44 44),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3255,(R Z7031 u44 44),Z3255,Z3255⟩⟩,⟨⟨Z626,(R Z4474 u106 106),Z626,Z626⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5457 u91 91),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2463,(R Z6710 u52 52),Z2463,Z2463⟩,⟨Z3472,Z7302,Z3472,Z3472⟩⟩,⟨⟨Z761,(R (R Z4937 u90 90) u91 91),Z761,Z761⟩,⟨Z1790,(R Z5606 u96 96),Z1790,Z1790⟩,⟨Z2664,(R Z6818 u68 68),Z2664,Z2664⟩,⟨Z3690,(R (R Z7527 u28 28) u44 44),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z247,Z3886,(R (R Z7739 u28 28) u52 52),Z247⟩,⟨Z1077,(R Z5246 u96 96),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z5954 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3045 121),(R Z6930 u52 52),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4311 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5371 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2316 u46 46),(R Z6442 u52 52),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3325,(R Z7126 u52 52),Z3325,Z3325⟩⟩,⟨⟨Z654,Z4535,Z654,Z654⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5493 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2497,(R (R Z6738 u28 28) u68 68),Z2497,Z2497⟩,⟨Z3531,Z7350,Z3531,Z3531⟩⟩,⟨⟨Z811,(R Z4958 u91 91),Z811,Z811⟩,⟨Z1845,(R Z5645 u96 96),Z1845,Z1845⟩,⟨(R u117 Z2764 117),(R (R (R Z6844 u28 28) u44 44) u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3737,(R Z7584 u44 44),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R Z7591 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z825 1),Z4967,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1852,Z5655,Z1852,Z1852⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6849 u68 68),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z285,(R Z3935 u106 106),(R Z7745 u28 28),Z285⟩,⟨(R (R Z1098 u30 30) u54 54),Z5253,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z5978 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6955 u44 44),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4331 u91 91) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R (R Z5377 u90 90) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2325,Z6502,Z2325,Z2325⟩,⟨Z3337,(R Z7148 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4559 u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1614,(R Z5510 u96 96),Z1614,Z1614⟩,⟨Z2502,(R Z6745 u68 68),Z2502,Z2502⟩,⟨Z3566,Z7377,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3786,Z7624,(R u65 Z27 65)⟩,⟨(R u20 Z875 20),Z5000,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1897 u53 53),Z5680,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2868,(R (R Z6870 u44 44) u68 68),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z306 7),Z4091,Z7773,(R u7 Z306 7)⟩,⟨Z1119,Z5305,Z1119,Z1119⟩,⟨(R u56 Z2046 56),Z6042,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3121,Z6984,Z3121,Z3121⟩⟩,⟨⟨(R Z515 u12 12),(R Z4386 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1363 u28 28),(R Z5411 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2394 126),(R Z6558 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3386,Z7197,Z3386,Z3386⟩⟩,⟨⟨Z701,(R Z4619 u107 107),Z701,Z701⟩,⟨(R u65 Z1698 65),Z5540,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),(R Z6780 u68 68),(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,⟨Z3614,(R (R Z7449 u28 28) u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R (R Z7693 u28 28) u44 44),(R u1 Z44 1)⟩,⟨Z943,(R (R Z5199 u90 90) u107 107),Z943,Z943⟩,⟨(R (R Z1949 u46 46) u54 54),Z5730,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z6892,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4246,(R Z7825 u52 52),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R (R Z5330 u90 90) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2082 u120 120),Z6246,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7016,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4439 u96 96),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1485,(R (R Z5441 u91 91) u96 96),Z1485,Z1485⟩,⟨Z2435,(R Z6666 u52 52),Z2435,Z2435⟩,⟨Z3449,Z7267,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z733 71),Z4730,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1759 u106 106) u114 114),(R (R Z5588 u96 96) u106 106),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2649,(R Z6803 u68 68),Z2649,Z2649⟩,⟨Z3661,(R Z7508 u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3875,Z7724,(R u20 Z160 20)⟩,⟨(R Z1046 u53 53),Z5227,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1972,(R Z5800 u107 107),Z1972,Z1972⟩,⟨Z3018,Z6916,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z362 71),(R Z4281 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1184,(R (R Z5353 u90 90) u106 106),Z1184,Z1184⟩,⟨Z2208,Z6382,Z2208,Z2208⟩,⟨(R Z3260 u125 125),Z7045,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z635,Z4484,Z635,Z635⟩,⟨Z1558,(R (R Z5466 u91 91) u106 106),Z1558,Z1558⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6718 u68 68),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3505,Z7332,Z3505,Z3505⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4942 u90 90) u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1813 u107 107),(R (R Z5612 u96 96) u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6831 u68 68),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3708,(R Z7548 u44 44),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,(R (R Z7595 u28 28) u52 52),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z4977,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1861,Z5662,Z1861,Z1861⟩,⟨Z2825,(R (R Z6854 u52 52) u68 68),Z2825,Z2825⟩⟩,⟨⟨Z289,Z4055,(R Z7751 u28 28),Z289⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5259 u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R Z5998 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3103,Z6965,Z3103,Z3103⟩⟩,⟨⟨Z440,(R Z4342 u91 91),Z440,Z440⟩,⟨(R u57 Z1251 57),(R (R Z5383 u90 90) u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2336,(R Z6518 u44 44),Z2336,Z2336⟩,⟨Z3353,(R Z7154 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z682,(R Z4582 u106 106),Z682,Z682⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5516 u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2506,(R Z6757 u68 68),Z2506,Z2506⟩,⟨Z3572,Z7389,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,(R Z7639 u44 44),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5016 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1905 117),Z5688,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z6876 u52 52) u68 68),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4119,(R Z7789 u52 52),(R u7 Z316 7)⟩,⟨Z1125,(R (R Z5315 u90 90) u91 91),Z1125,Z1125⟩,⟨Z2057,Z6058,Z2057,Z2057⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6989,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z573 76),Z4415,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1459,(R (R Z5421 u91 91) u106 106),Z1459,Z1459⟩,⟨Z2407,(R Z6567 u28 28),Z2407,Z2407⟩,⟨Z3413,(R Z7213 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z705,Z4644,Z705,Z705⟩,⟨(R u65 Z1704 65),(R Z5549 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2630,(R Z6784 u68 68),Z2630,Z2630⟩,⟨Z3618,(R Z7466 u52 52),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,Z7698,(R u65 Z69 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5206 u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1954,(R (R Z5759 u106 106) u107 107),Z1954,Z1954⟩,⟨(R u121 Z2949 121),Z6896,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4259 u90 90),(R Z7830 u52 52),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),(R Z5338 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z6271,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3233 u64 64),(R Z7023 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z599,(R Z4451 u96 96),Z599,Z599⟩,⟨(R Z1496 u125 125),(R (R Z5445 u91 91) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2448 u107 107),Z6686,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3455,(R Z7283 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z742 71),(R Z4922 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5593 u96 96),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2657,(R Z6809 u68 68),Z2657,Z2657⟩,⟨Z3671,Z7517,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3879,(R (R Z7728 u44 44) u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,(R Z5236 u96 96),Z1054,Z1054⟩,⟨Z1976,Z5830,Z1976,Z1976⟩,⟨(R u57 Z3022 57),(R Z6922 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4287 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u20 Z1193 20),(R Z5358 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2285,(R Z6410 u28 28),Z2285,Z2285⟩,⟨(R u126 Z3293 126),(R Z7097 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z646,Z4510,Z646,Z646⟩,⟨Z1564,(R (R Z5473 u91 91) u107 107),Z1564,Z1564⟩,⟨Z2485,(R Z6724 u68 68),Z2485,Z2485⟩,⟨Z3517,Z7336,Z3517,Z3517⟩⟩,⟨⟨Z788,(R Z4947 u90 90),Z788,Z788⟩,⟨(R Z1817 u107 107),(R (R Z5620 u96 96) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2746 117),(R Z6836 u68 68),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3715,(R Z7561 u44 44),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R Z7603 u52 52),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z4989 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1868 u68 68),(R Z5667 u106 106),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u56 Z2833 56),(R (R Z6859 u44 44) u68 68),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z293,Z4067,(R Z7760 u28 28),Z293⟩,⟨Z1108,(R Z5269 u106 106),Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R Z6010 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3107,Z6973,Z3107,Z3107⟩⟩,⟨⟨(R Z462 u12 12),(R Z4366 u91 91),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5390 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u125 125),(R Z6534 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3373,Z7164,Z3373,Z3373⟩⟩,⟨⟨Z686,(R Z4590 u107 107),Z686,Z686⟩,⟨(R u1 Z1672 1),(R Z5523 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6762 u52 52) u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3591,(R Z7413 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R Z7665 u52 52),(R u1 Z36 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z5049,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1924,Z5701,Z1924,Z1924⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6884,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4202 u96 96),(R Z7806 u52 52),(R u71 Z320 71)⟩,⟨Z1129,(R (R Z5319 u90 90) u91 91),Z1129,Z1129⟩,⟨Z2069,Z6098,Z2069,Z2069⟩,⟨(R u126 Z3202 126),(R Z6995 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4423 u96 96),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1470 u30 30),(R Z5430 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2413,(R Z6615 u44 44),Z2413,Z2413⟩,⟨Z3425,Z7243,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),Z4655,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,Z5564,Z1723,Z1723⟩,⟨Z2640,(R Z6788 u68 68),Z2640,Z2640⟩,⟨Z3635,(R Z7488 u52 52),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R Z7708 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z973 20),(R Z5211 u91 91),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1961,(R Z5767 u106 106),Z1961,Z1961⟩,⟨(R u121 Z2955 121),Z6900,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4264 u90 90) u96 96),(R Z7845 u44 44),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5342 u90 90) u96 96) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6307,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3246,(R Z7027 u44 44),Z3246,Z3246⟩⟩,⟨⟨Z621,(R Z4466 u96 96),Z621,Z621⟩,⟨(R u126 Z1535 126),(R Z5452 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2452 u107 107),(R Z6698 u44 44),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3469,(R Z7289 u44 44),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z749 71),Z4932,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,(R (R Z5599 u96 96) u107 107),Z1773,Z1773⟩,⟨Z2661,(R (R Z6814 u44 44) u68 68),Z2661,Z2661⟩,⟨Z3677,(R Z7522 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3883,(R Z7736 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1067 117),(R Z5240 u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1986 7),Z5868,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),Z6927,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4307 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 Z1202 56),(R Z5365 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6426,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3319,Z7121,Z3319,Z3319⟩⟩,⟨⟨Z651,(R Z4519 u107 107),Z651,Z651⟩,⟨Z1594,(R Z5486 u91 91),Z1594,Z1594⟩,⟨Z2489,(R Z6731 u68 68),Z2489,Z2489⟩,⟨Z3527,Z7340,Z3527,Z3527⟩⟩,⟨⟨Z799,(R (R Z4953 u91 91) u96 96),Z799,Z799⟩,⟨Z1825,(R Z5633 u96 96),Z1825,Z1825⟩,⟨(R u117 Z2757 117),(R (R Z6841 u28 28) u68 68),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3722,(R Z7574 u44 44),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R Z7610 u52 52),(R u65 Z23 65)⟩,⟨Z859,(R Z4993 u107 107),Z859,Z859⟩,⟨Z1873,(R Z5673 u107 107),Z1873,Z1873⟩,⟨(R u117 Z2863 117),(R Z6864 u68 68),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z297,Z4079,(R (R (R Z7764 u28 28) u44 44) u52 52),Z297⟩,⟨Z1114,(R Z5283 u107 107),Z1114,Z1114⟩,⟨(R u56 Z2038 56),(R (R Z6022 u52 52) u68 68),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3117,(R Z6978 u44 44),Z3117,Z3117⟩⟩,⟨⟨Z505,Z4375,Z505,Z505⟩,⟨Z1353,(R Z5398 u90 90),Z1353,Z1353⟩,⟨(R u126 Z2382 126),(R Z6550 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3380,Z7176,Z3380,Z3380⟩⟩,⟨⟨Z693,(R Z4603 u107 107),Z693,Z693⟩,⟨(R u65 Z1689 65),Z5530,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6773 u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3596,(R Z7440 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R Z7688 u28 28),(R u1 Z40 1)⟩,⟨(R u20 Z922 20),(R (R Z5195 u90 90) u96 96),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1937,(R Z5716 u106 106),Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z6888,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4219 u107 107),(R (R Z7813 u44 44) u52 52),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R (R Z5326 u90 90) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2078,(R Z6131 u28 28),Z2078,Z2078⟩,⟨(R u126 Z3206 126),Z7002,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4431 u96 96) u106 106),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1476,(R (R (R Z5434 u91 91) u96 96) u107 107),Z1476,Z1476⟩,⟨Z2426,(R Z6639 u44 44),Z2426,Z2426⟩,⟨Z3441,(R Z7249 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),Z4671,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u50 Z1732 50),Z5579,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2645,(R Z6795 u68 68),Z2645,Z2645⟩,⟨Z3647,Z7496,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R Z7716 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z5220 u91 91),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1966,(R Z5782 u106 106),Z1966,Z1966⟩,⟨(R u121 Z2962 121),Z6909,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4272 u90 90),(R (R Z7851 u44 44) u52 52),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R (R Z5347 u90 90) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6342 u52 52),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3256,(R Z7033 u44 44),Z3256,Z3256⟩⟩,⟨⟨Z628,(R Z4475 u106 106),Z628,Z628⟩,⟨Z1553,(R Z5462 u91 91),Z1553,Z1553⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6711 u52 52),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3475,Z7314,Z3475,Z3475⟩⟩,⟨⟨Z762,(R Z4938 u90 90),Z762,Z762⟩,⟨Z1791,(R Z5607 u96 96),Z1791,Z1791⟩,⟨Z2665,(R (R Z6819 u28 28) u68 68),Z2665,Z2665⟩,⟨Z3691,(R (R Z7529 u28 28) u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z267,(R Z3911 u90 90),(R Z7741 u28 28),Z267⟩,⟨Z1079,Z5247,Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z5962 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),Z6931,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4315 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5372 u90 90),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2318 u46 46),(R Z6443 u52 52),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3326,(R Z7130 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z657,Z4547,Z657,Z657⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5501 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2498,(R Z6740 u68 68),Z2498,Z2498⟩,⟨Z3533,(R Z7354 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u1 Z814 1),(R Z4961 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1846,(R Z5646 u96 96),Z1846,Z1846⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z6845 u28 28) u68 68),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3738,(R Z7586 u52 52),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R Z7592 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R Z4969 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1855,Z5656,Z1855,Z1855⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6850 u68 68),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z286,(R Z3939 u107 107),(R (R Z7746 u28 28) u52 52),Z286⟩,⟨(R Z1099 u54 54),Z5256,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2010 71),(R Z5982 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6959,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4334 u91 91) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R (R Z5380 u90 90) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2330,Z6506,Z2330,Z2330⟩,⟨Z3341,Z7149,Z3341,Z3341⟩⟩,⟨⟨Z679,(R Z4562 u106 106),Z679,Z679⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5511 u96 96) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2503,(R (R Z6746 u52 52) u68 68),Z2503,Z2503⟩,⟨Z3568,Z7383,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,(R Z7625 u52 52),(R u65 Z28 65)⟩,⟨(R u50 (R u20 Z877 20) 50),Z5001,(R u50 (R u20 Z877 20) 50),(R u50 (R u20 Z877 20) 50)⟩,⟨Z1899,Z5682,Z1899,Z1899⟩,⟨Z2869,(R (R Z6872 u52 52) u68 68),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z307 7),Z4095,(R Z7774 u52 52),(R u7 Z307 7)⟩,⟨Z1121,Z5312,Z1121,Z1121⟩,⟨(R u56 Z2047 56),Z6046,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3123,Z6986,Z3123,Z3123⟩⟩,⟨⟨(R Z517 u12 12),(R Z4387 u107 107),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5417 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,(R Z6559 u28 28),Z2401,Z2401⟩,⟨Z3388,Z7199,Z3388,Z3388⟩⟩,⟨⟨Z702,Z4623,Z702,Z702⟩,⟨(R u65 Z1700 65),Z5541,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R Z6781 u68 68),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58)⟩,⟨Z3615,(R (R Z7451 u28 28) u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,(R Z7694 u28 28),(R u65 Z66 65)⟩,⟨Z956,(R Z5200 u90 90),Z956,Z956⟩,⟨Z1951,Z5731,Z1951,Z1951⟩,⟨(R u57 Z2946 57),Z6893,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4247,(R Z7827 u44 44),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R Z5332 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z6247,Z2083,Z2083⟩,⟨Z3211,Z7019,Z3211,Z3211⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4442 u96 96),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1487,(R (R Z5442 u91 91) u96 96),Z1487,Z1487⟩,⟨Z2437,(R Z6675 u44 44),Z2437,Z2437⟩,⟨Z3451,(R Z7268 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z736 71),Z4731,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1760 u106 106),(R (R Z5589 u96 96) u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2652,(R (R Z6804 u52 52) u68 68),Z2652,Z2652⟩,⟨Z3663,(R Z7512 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3876,(R Z7725 u52 52),(R Z163 u12 12)⟩,⟨(R Z1049 u53 53),Z5233,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1973,(R Z5809 u107 107),Z1973,Z1973⟩,⟨(R u57 Z3019 57),Z6919,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4283 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u20 Z1187 20),(R (R Z5354 u90 90) u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2209,Z6390,Z2209,Z2209⟩,⟨(R Z3261 u125 125),Z7063,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z637,Z4486,Z637,Z637⟩,⟨Z1559,(R (R Z5468 u91 91) u106 106),Z1559,Z1559⟩,⟨Z2481,(R Z6719 u68 68),Z2481,Z2481⟩,⟨Z3509,(R Z7333 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z782,(R (R Z4943 u90 90) u107 107),Z782,Z782⟩,⟨Z1814,(R (R Z5615 u96 96) u106 106),Z1814,Z1814⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6832 u68 68),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3710,(R Z7550 u52 52),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,(R Z7596 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z4978,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1865,(R (R Z5663 u106 106) u107 107),Z1865,Z1865⟩,⟨(R u56 Z2830 56),(R Z6856 u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z290,(R Z4059 u90 90),(R (R Z7752 u28 28) u52 52),Z290⟩,⟨Z1103,Z5260,Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R Z6002 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3104,Z6968,Z3104,Z3104⟩⟩,⟨⟨Z459,(R Z4343 u91 91),Z459,Z459⟩,⟨(R u121 Z1279 121),(R (R Z5385 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2339,(R Z6519 u44 44),Z2339,Z2339⟩,⟨Z3355,Z7155,Z3355,Z3355⟩⟩,⟨⟨Z683,(R Z4583 u106 106),Z683,Z683⟩,⟨Z1659,(R Z5519 u96 96),Z1659,Z1659⟩,⟨Z2507,(R Z6759 u68 68),Z2507,Z2507⟩,⟨Z3574,(R Z7390 u52 52),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R (R Z7650 u28 28) u52 52),(R u65 Z32 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5019 u106 106),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1911 117),Z5691,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R Z6878 u44 44) u68 68),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4191 u90 90),(R (R Z7792 u44 44) u52 52),(R u7 Z317 7)⟩,⟨Z1126,(R (R Z5316 u90 90) u91 91),Z1126,Z1126⟩,⟨Z2058,Z6059,Z2058,Z2058⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R Z6990 u52 52),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),Z4418,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1461,(R Z5424 u91 91),Z1461,Z1461⟩,⟨Z2408,(R Z6587 u44 44),Z2408,Z2408⟩,⟨Z3415,(R Z7217 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z707 7),Z4646,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z5550 u106 106),Z1712,Z1712⟩,⟨Z2632,(R Z6785 u68 68),Z2632,Z2632⟩,⟨Z3619,(R Z7479 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,Z7699,(R u65 Z70 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5207 u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1957,(R (R Z5760 u106 106) u107 107),Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R Z6897 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,(R (R Z4261 u90 90) u96 96),(R Z7835 u52 52),Z334⟩,⟨(R u71 Z1163 71),(R Z5339 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),(R Z6278 u44 44),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3234 u64 64),Z7024,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z603,(R Z4462 u96 96),Z603,Z603⟩,⟨(R Z1497 u125 125),(R Z5446 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2449 u107 107),(R Z6690 u44 44),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3456,Z7284,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),(R Z4924 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5596 u96 96),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2658,(R Z6810 u68 68),Z2658,Z2658⟩,⟨Z3672,(R Z7518 u44 44),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3880,(R Z7732 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z5237 u96 96) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,Z5845,Z1977,Z1977⟩,⟨(R u57 Z3029 57),Z6923,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4295 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5361 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u76 Z2286 76),(R Z6411 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3302 126),Z7100,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z647,Z4512,Z647,Z647⟩,⟨Z1566,(R (R Z5476 u91 91) u107 107),Z1566,Z1566⟩,⟨Z2486,(R Z6725 u68 68),Z2486,Z2486⟩,⟨Z3519,Z7337,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z791 76),(R Z4950 u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1818,(R Z5625 u96 96),Z1818,Z1818⟩,⟨(R u117 Z2748 117),(R (R Z6837 u52 52) u68 68),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3716,(R (R Z7562 u44 44) u52 52),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,Z7607,(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z4990 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1869 u68 68),(R Z5670 u106 106),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u56 Z2834 56),(R Z6860 u68 68),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z294,(R Z4071 u96 96),(R (R Z7761 u28 28) u52 52),Z294⟩,⟨Z1109,(R Z5272 u106 106),Z1109,Z1109⟩,⟨(R u71 Z2023 71),(R (R Z6014 u44 44) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3114,Z6975,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z467 76),(R Z4367 u91 91),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5392 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2346 u125 125),(R Z6539 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3375,(R Z7165 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z687,(R Z4591 u107 107),Z687,Z687⟩,⟨(R u1 Z1674 1),Z5524,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2547 121),(R Z6764 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,Z7418,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,Z7673,(R u1 Z37 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z5056,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1925,Z5707,Z1925,Z1925⟩,⟨(R u57 Z2938 57),Z6885,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4203 u96 96),(R Z7808 u44 44),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R (R Z5320 u90 90) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,Z6099,Z2071,Z2071⟩,⟨(R u126 Z3203 126),(R Z6996 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4426 u96 96),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1471 u30 30),(R (R Z5431 u91 91) u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2415,(R Z6622 u52 52),Z2415,Z2415⟩,⟨Z3427,(R Z7244 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),Z4666,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u50 Z1724 50),Z5565,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z2642,(R (R Z6789 u44 44) u68 68),Z2642,Z2642⟩,⟨Z3642,Z7490,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,Z7709,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z976 20),(R (R Z5212 u91 91) u106 106),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1962,(R Z5772 u106 106),Z1962,Z1962⟩,⟨(R u121 Z2956 121),Z6905,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4265 u90 90),(R Z7846 u52 52),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5343 u90 90) u96 96) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2145,(R Z6311 u28 28),Z2145,Z2145⟩,⟨Z3247,Z7028,Z3247,Z3247⟩⟩,⟨⟨Z623,(R Z4467 u96 96),Z623,Z623⟩,⟨(R u126 Z1536 126),(R Z5453 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2453 u107 107),(R Z6699 u44 44),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3470,Z7295,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z751 71),Z4935,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1787,(R Z5600 u96 96),Z1787,Z1787⟩,⟨Z2662,(R Z6815 u68 68),Z2662,Z2662⟩,⟨Z3679,(R Z7524 u28 28),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3884,(R (R Z7737 u28 28) u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R Z5242 u96 96),Z1070,Z1070⟩,⟨(R u7 Z1987 7),Z5907,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),(R Z6928 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4308 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5366 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2295,Z6430,Z2295,Z2295⟩,⟨Z3321,(R Z7124 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z652,Z4523,Z652,Z652⟩,⟨Z1595,(R Z5487 u91 91),Z1595,Z1595⟩,⟨Z2491,(R Z6733 u68 68),Z2491,Z2491⟩,⟨Z3528,Z7342,Z3528,Z3528⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z4956 u91 91) u106 106),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1831,(R Z5636 u96 96),Z1831,Z1831⟩,⟨(R u117 Z2758 117),(R (R Z6842 u28 28) u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3733,(R Z7578 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3782,(R Z7614 u44 44),(R u65 Z24 65)⟩,⟨Z864,Z4994,Z864,Z864⟩,⟨Z1893,(R Z5675 u107 107),Z1893,Z1893⟩,⟨(R u117 Z2864 117),(R (R Z6865 u44 44) u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4083 u106 106),(R (R Z7765 u28 28) u44 44),(R u7 Z302 7)⟩,⟨Z1115,Z5290,Z1115,Z1115⟩,⟨Z2041,(R Z6026 u68 68),Z2041,Z2041⟩,⟨Z3118,Z6979,Z3118,Z3118⟩⟩,⟨⟨Z506,Z4376,Z506,Z506⟩,⟨Z1355,(R Z5401 u90 90),Z1355,Z1355⟩,⟨(R u126 Z2384 126),(R Z6551 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3382,Z7185,Z3382,Z3382⟩⟩,⟨⟨Z695,(R Z4614 u107 107),Z695,Z695⟩,⟨(R u65 Z1692 65),Z5531,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u50 Z2570 50),(R (R Z6775 u44 44) u68 68),(R u50 Z2570 50),(R u50 Z2570 50)⟩,⟨Z3606,(R Z7442 u52 52),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3831,(R Z7689 u28 28),(R u1 Z41 1)⟩,⟨(R u20 Z926 20),(R Z5196 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5718 u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2942 57),Z6889,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4223,(R Z7815 u52 52),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R (R Z5327 u90 90) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u120 120),(R Z6162 u52 52),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3207 126),Z7003,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4434 u96 96) u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1479,(R (R Z5435 u91 91) u96 96),Z1479,Z1479⟩,⟨Z2429,(R Z6646 u52 52),Z2429,Z2429⟩,⟨Z3443,(R Z7252 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),Z4701,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1734,Z5580,Z1734,Z1734⟩,⟨Z2646,(R (R Z6796 u28 28) u68 68),Z2646,Z2646⟩,⟨Z3649,(R Z7497 u44 44),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,Z7717,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5221 u91 91),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1968,(R Z5788 u106 106),Z1968,Z1968⟩,⟨(R u121 Z2963 121),Z6911,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4274 u90 90) u106 106),(R Z7852 u52 52),(R u7 Z342 7)⟩,⟨Z1177,(R (R Z5350 u90 90) u96 96),Z1177,Z1177⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6359,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3257,(R Z7034 u52 52),Z3257,Z3257⟩⟩,⟨⟨Z629,(R Z4478 u107 107),Z629,Z629⟩,⟨Z1554,(R Z5463 u91 91),Z1554,Z1554⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6713 u68 68),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3500,Z7320,Z3500,Z3500⟩⟩,⟨⟨Z774,(R (R Z4939 u90 90) u96 96),Z774,Z774⟩,⟨Z1792,(R (R (R Z5608 u96 96) u106 106) u107 107),Z1792,Z1792⟩,⟨Z2700,(R Z6823 u68 68),Z2700,Z2700⟩,⟨Z3692,(R Z7530 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z268,(R Z3915 u91 91),(R Z7742 u28 28),Z268⟩,⟨Z1082,(R Z5248 u106 106),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z5970 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3055 121),Z6935,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4318 u91 91) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R Z2319 u46 46),Z6446,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3328,(R Z7132 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z663,Z4551,Z663,Z663⟩,⟨(R Z1603 u96 96),(R Z5502 u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2499,(R Z6741 u68 68),Z2499,Z2499⟩,⟨Z3534,(R Z7357 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z817 1),(R Z4964 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1847,(R Z5652 u96 96),Z1847,Z1847⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R (R Z6846 u28 28) u52 52) u68 68),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3739,(R Z7588 u28 28),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3757,(R (R Z7593 u28 28) u44 44),(R u1 Z12 1)⟩,⟨(R u1 Z828 1),Z4971,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1856,Z5658,Z1856,Z1856⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z6852 u44 44) u68 68),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z287,Z3955,(R Z7749 u28 28),Z287⟩,⟨(R (R Z1100 u30 30) u54 54),Z5257,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R Z5986 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6961 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4335 u91 91) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R (R Z5381 u90 90) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2332,Z6514,Z2332,Z2332⟩,⟨Z3351,(R Z7150 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z680,(R Z4563 u106 106),Z680,Z680⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5513 u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2504,(R (R Z6754 u28 28) u68 68),Z2504,Z2504⟩,⟨Z3569,Z7387,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,(R Z7627 u44 44),(R u65 Z29 65)⟩,⟨(R u50 (R u20 Z879 20) 50),Z5010,(R u50 (R u20 Z879 20) 50),(R u50 (R u20 Z879 20) 50)⟩,⟨(R u117 Z1900 117),Z5685,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2876 u120 120),(R (R Z6874 u44 44) u68 68),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z308 7),Z4103,(R Z7778 u44 44),(R u7 Z308 7)⟩,⟨Z1123,(R (R Z5313 u90 90) u91 91),Z1123,Z1123⟩,⟨(R u56 Z2050 56),Z6050,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6987,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z519,Z4391,Z519,Z519⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R Z5418 u91 91) u96 96),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96)⟩,⟨Z2402,(R (R Z6562 u28 28) u52 52),Z2402,Z2402⟩,⟨Z3390,(R Z7200 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z703,Z4631,Z703,Z703⟩,⟨(R u65 Z1701 65),(R Z5543 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z6782 u68 68),Z2613,Z2613⟩,⟨Z3616,Z7456,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3839,(R (R Z7695 u28 28) u52 52),(R u65 Z67 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5201 u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1952,Z5745,Z1952,Z1952⟩,⟨(R u57 Z2947 57),Z6894,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4251,(R (R Z7828 u44 44) u52 52),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R Z5333 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R Z6254 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3231,(R Z7020 u52 52),Z3231,Z3231⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4443 u96 96),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1490,(R Z5443 u91 91),Z1490,Z1490⟩,⟨Z2441,(R Z6682 u52 52),Z2441,Z2441⟩,⟨Z3452,Z7269,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z739 71),Z4732,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1761 u114 114),(R Z5590 u96 96),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2655,(R Z6807 u68 68),Z2655,Z2655⟩,⟨Z3665,Z7514,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z194,Z3877,Z7726,Z194⟩,⟨Z1051,Z5234,Z1051,Z1051⟩,⟨Z1974,(R Z5810 u107 107),Z1974,Z1974⟩,⟨(R u57 Z3020 57),Z6920,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4285 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5355 u90 90),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R Z2210 u44 44),(R Z6394 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3263 u125 125),Z7077,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z641,Z4494,Z641,Z641⟩,⟨Z1560,(R (R Z5471 u91 91) u106 106),Z1560,Z1560⟩,⟨Z2482,(R Z6720 u68 68),Z2482,Z2482⟩,⟨Z3512,Z7334,Z3512,Z3512⟩⟩,⟨⟨(R Z783 u12 12),(R Z4944 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1815 u107 107),(R (R Z5616 u96 96) u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6833 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3712,(R Z7557 u44 44),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R Z7601 u44 44),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z4979 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1866 u68 68),(R Z5664 u106 106),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u56 Z2831 56),(R Z6857 u68 68),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z291,(R Z4061 u91 91),(R Z7754 u28 28),Z291⟩,⟨Z1105,Z5261,Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z6003 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3105,(R Z6969 u52 52),Z3105,Z3105⟩⟩,⟨⟨Z460,(R Z4362 u91 91),Z460,Z460⟩,⟨(R u121 Z1280 121),(R (R Z5388 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2342 u125 125),(R Z6526 u52 52),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3359,Z7158,Z3359,Z3359⟩⟩,⟨⟨Z684,(R Z4586 u106 106),Z684,Z684⟩,⟨(R u1 Z1663 1),Z5521,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u50 Z2509 50) 57),(R (R Z6760 u44 44) u68 68),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z3575,Z7396,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,Z7654,(R u65 Z33 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5028 u107 107),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u117 Z1914 117),Z5692,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R (R Z6879 u44 44) u52 52) u68 68),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4195 u91 91),(R Z7799 u44 44),(R u71 Z318 71)⟩,⟨Z1127,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1127,Z1127⟩,⟨Z2061,Z6071,Z2061,Z2061⟩,⟨(R u126 Z3200 126),(R Z6992 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4419,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1464,(R Z5426 u91 91),Z1464,Z1464⟩,⟨Z2409,Z6610,Z2409,Z2409⟩,⟨Z3422,(R Z7238 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),Z4647,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1714,(R Z5557 u107 107),Z1714,Z1714⟩,⟨(R Z2635 u52 52),(R Z6786 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3620,(R Z7481 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R Z7701 u44 44),(R u65 Z71 65)⟩,⟨(R Z969 u91 91),(R Z5208 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1959,(R Z5763 u106 106),Z1959,Z1959⟩,⟨(R u121 Z2952 121),Z6898,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4262 u90 90) u96 96),(R Z7843 u44 44),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R (R Z5340 u90 90) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),(R Z6286 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3235 u64 64),(R Z7025 u52 52),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z609,(R Z4463 u96 96),Z609,Z609⟩,⟨(R Z1498 u125 125),(R Z5447 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2450 u107 107),(R (R Z6694 u44 44) u52 52),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3458,(R Z7285 u52 52),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z746 71),Z4925,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R Z5597 u96 96),Z1765,Z1765⟩,⟨Z2659,(R Z6811 u68 68),Z2659,Z2659⟩,⟨Z3674,Z7519,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,(R Z7733 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1058 117),(R (R Z5238 u96 96) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1981 7),Z5846,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3030 57),Z6925,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4305 u90 90),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u56 Z1197 56),(R Z5362 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u76 Z2287 76),Z6418,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3315 u96 96) u120 120),Z7102,(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨Z649,(R Z4514 u106 106),Z649,Z649⟩,⟨Z1577,(R (R Z5479 u91 91) u107 107),Z1577,Z1577⟩,⟨Z2487,(R (R Z6727 u44 44) u68 68),Z2487,Z2487⟩,⟨Z3521,Z7338,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z795 76),(R Z4951 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1819,(R Z5627 u96 96),Z1819,Z1819⟩,⟨(R u117 Z2749 117),(R (R Z6839 u28 28) u68 68),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3718,(R Z7564 u52 52),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R Z7608 u44 44),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z4991,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1870 u68 68),(R Z5671 u106 106),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R Z2851 u53 53),(R (R Z6861 u52 52) u68 68),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z295,Z4075,(R Z7762 u28 28),Z295⟩,⟨Z1112,(R Z5275 u106 106),Z1112,Z1112⟩,⟨Z2030,(R (R Z6015 u44 44) u68 68),Z2030,Z2030⟩,⟨Z3115,Z6976,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z477 76),(R Z4370 u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5395 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2347 u125 125),(R Z6542 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3376,(R Z7167 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z689,(R Z4594 u107 107),Z689,Z689⟩,⟨(R u1 Z1675 1),Z5525,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2548 121),(R (R Z6769 u28 28) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,(R Z7421 u52 52),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,(R Z7678 u44 44),(R u1 Z38 1)⟩,⟨Z917,(R (R Z5193 u90 90) u91 91),Z917,Z917⟩,⟨Z1928,(R Z5712 u106 106),Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z6886,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4211,(R Z7810 u52 52),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R (R Z5322 u90 90) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2074,Z6118,Z2074,Z2074⟩,⟨(R u126 Z3204 126),(R (R Z6997 u28 28) u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4427 u96 96),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1472 u30 30),(R (R Z5432 u91 91) u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2423,Z6626,Z2423,Z2423⟩,⟨Z3428,Z7245,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),Z4667,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u50 Z1726 50),Z5570,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z2643,(R Z6790 u68 68),Z2643,Z2643⟩,⟨Z3644,(R Z7491 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,(R Z7710 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z982 20),(R (R Z5213 u91 91) u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1963,(R Z5773 u106 106),Z1963,Z1963⟩,⟨(R u121 Z2957 121),(R Z6907 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4266 u90 90),(R Z7848 u52 52),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),(R (R Z5344 u90 90) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6318,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3254,Z7030,Z3254,Z3254⟩⟩,⟨⟨Z625,Z4470,Z625,Z625⟩,⟨(R u126 Z1546 126),(R (R Z5454 u91 91) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2454,(R Z6702 u52 52),Z2454,Z2454⟩,⟨Z3471,Z7301,Z3471,Z3471⟩⟩,⟨⟨Z758,Z4936,Z758,Z758⟩,⟨Z1788,(R Z5601 u96 96),Z1788,Z1788⟩,⟨Z2663,(R (R Z6816 u52 52) u68 68),Z2663,Z2663⟩,⟨Z3689,(R Z7526 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3885,(R Z7738 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R Z5245 u96 96),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z5915 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),Z6929,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4310 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5368 u90 90),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2310,(R Z6435 u44 44),Z2310,Z2310⟩,⟨Z3323,Z7125,Z3323,Z3323⟩⟩,⟨⟨Z653,Z4527,Z653,Z653⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5492 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2495,(R Z6735 u68 68),Z2495,Z2495⟩,⟨Z3530,Z7347,Z3530,Z3530⟩⟩,⟨⟨(R Z808 u96 96),(R (R Z4957 u91 91) u107 107),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5637 u96 96),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u117 Z2761 117),(R (R Z6843 u28 28) u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3735,Z7581,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3783,(R Z7616 u52 52),(R u65 Z25 65)⟩,⟨(R u50 (R u20 Z868 20) 50),Z4995,(R u50 (R u20 Z868 20) 50),(R u50 (R u20 Z868 20) 50)⟩,⟨(R Z1894 u53 53),(R Z5678 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2865 117),(R Z6866 u68 68),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4086 u107 107),(R (R Z7768 u28 28) u52 52),(R u7 Z304 7)⟩,⟨Z1116,Z5291,Z1116,Z1116⟩,⟨(R u56 Z2042 56),Z6030,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3119,(R Z6980 u52 52),Z3119,Z3119⟩⟩,⟨⟨Z512,Z4379,Z512,Z512⟩,⟨Z1358,(R Z5402 u90 90),Z1358,Z1358⟩,⟨(R u126 Z2388 126),(R (R Z6554 u28 28) u44 44),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3384,Z7193,Z3384,Z3384⟩⟩,⟨⟨Z699,(R Z4615 u107 107),Z699,Z699⟩,⟨(R u65 Z1694 65),(R Z5532 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R Z6777 u52 52) u68 68),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩,⟨Z3610,(R Z7445 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3832,(R Z7690 u28 28),(R u1 Z42 1)⟩,⟨Z928,(R Z5197 u90 90),Z928,Z928⟩,⟨(R Z1946 u46 46),(R Z5723 u107 107),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2943 57),Z6890,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4227,(R Z7817 u52 52),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R Z5328 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2080 u120 120),(R Z6195 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3208 126),Z7004,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z4435 u96 96) u107 107),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1481,(R (R Z5436 u91 91) u96 96),Z1481,Z1481⟩,⟨Z2430,(R Z6647 u52 52),Z2430,Z2430⟩,⟨Z3445,(R Z7254 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z725 7),Z4703,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1739,Z5586,Z1739,Z1739⟩,⟨Z2647,(R Z6800 u68 68),Z2647,Z2647⟩,⟨Z3651,Z7498,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,Z7718,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z5222 u96 96),Z1023,Z1023⟩,⟨Z1969,(R Z5791 u107 107),Z1969,Z1969⟩,⟨(R (R u121 Z2964 121) u125 125),Z6914,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4275 u90 90) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,(R (R Z5351 u90 90) u96 96),Z1182,Z1182⟩,⟨Z2204,(R Z6362 u28 28),Z2204,Z2204⟩,⟨(R Z3258 u125 125),Z7035,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z631,Z4481,Z631,Z631⟩,⟨Z1555,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1555,Z1555⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6715 u68 68),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3501,(R Z7322 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z778,(R Z4940 u90 90),Z778,Z778⟩,⟨Z1794,(R (R Z5609 u96 96) u106 106),Z1794,Z1794⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z6829 u28 28) u68 68),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3696,Z7541,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z269,(R Z3923 u96 96),(R Z7743 u28 28),Z269⟩,⟨Z1088,Z5250,Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z5974 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z6941,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4319 u91 91) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5374 u90 90) u106 106),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R Z2320 u46 46),Z6471,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3333,Z7145,Z3333,Z3333⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4554 u106 106) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5508 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2500,(R Z6743 u68 68),Z2500,Z2500⟩,⟨Z3563,Z7365,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z821 1),(R Z4965 u91 91),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1849,(R Z5653 u106 106),Z1849,Z1849⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z6847 u28 28) u68 68),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3750,(R Z7589 u28 28),Z3750,Z3750⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35081 ok35081)
