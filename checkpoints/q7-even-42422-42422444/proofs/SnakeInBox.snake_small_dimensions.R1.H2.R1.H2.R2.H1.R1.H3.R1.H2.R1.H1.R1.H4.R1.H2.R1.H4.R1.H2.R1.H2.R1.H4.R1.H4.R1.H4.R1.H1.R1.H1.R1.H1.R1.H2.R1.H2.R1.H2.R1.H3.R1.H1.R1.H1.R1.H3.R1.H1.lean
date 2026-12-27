import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s35284 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 2617548835) (lf 8264916049926136627228) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 1026940568519524416) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726117) (lf 101166211039270) (lf 15906726117) (lf 15906726117))) (node (node (lf 109960357789828) (lf 918828887084204043) (lf 109960357789828) (lf 109960357789828)) (node (lf 129204227498147) (lf 1116994970222805032) (lf 129204227498147) (lf 129204227498147)) (node (lf 5167996997) (lf 1103472077786349576) (lf 5167996997) (lf 5167996997)) (node (lf 2105565) (lf 1044946174559731738) (lf 2105565) (lf 2105565))) (node (node (lf 11879456909) (lf 1035937872303685643) (lf 11879456909) (lf 11879456909)) (node (lf 3288719401) (lf 9150539918246993887276) (lf 3288719401) (lf 3288719401)) (node (lf 14295802005) (lf 134703731900490) (lf 14295802005) (lf 14295802005)) (node (lf 3391773) (lf 909818390502785062) (lf 3391773) (lf 3391773))) (node (node (lf 1279039888305635340) (lf 1008900880973791256) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911276715) (lf 7527172402059630149686) (lf 105015911276715) (lf 105015911276715)) (node (lf 8634112179769926238370) (lf 765693309909024780) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227973))) (node (node (node (lf 1597573) (lf 9060024331) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 1008892084880932892) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630151028807) (lf 8043735289215570313288) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040943823) (lf 108861584031814) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017453136398098442) (lf 123154362794036) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11068262641749675245580) (lf 1117004865827602472) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695823) (lf 1103492968776024076) (lf 1695823) (lf 1695823)) (node (lf 17249018081) (lf 1071957877122252832) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161240211) (lf 1035947767908483083) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 900822184887795764) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 675621317093015560) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 891813893100847152) (lf 3309863) (lf 3309863))) (node (node (lf 121506840682637) (lf 1116992771199516696) (lf 121506840682637) (lf 121506840682637)) (node (lf 34638576148511) (lf 9150593966940080570422) (lf 34638576148511) (lf 34638576148511)) (node (lf 9003074085041038983332) (lf 7453205258689818394636) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211601))) (node (node (node (lf 4630618117) (lf 136348502523928) (lf 4630618117) (lf 4630618117)) (node (lf 56628003282983) (lf 8634058096983858167836) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512069) (lf 8634103157169387765832) (lf 13490512069) (lf 13490512069)) (node (lf 13651122103079349665842) (lf 127555698081814) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 385031) (lf 1116992771199516683) (lf 385031) (lf 385031)) (node (lf 103915460010125) (lf 981879282806980652) (lf 103915460010125) (lf 103915460010125)) (node (lf 647245) (lf 909815093511405600) (lf 647245) (lf 647245)) (node (lf 3227913) (lf 828759099465662500) (lf 3227913) (lf 3227913))) (node (node (lf 100615985488019) (lf 1117019159478976523) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512784544503578662) (lf 1026930672914726964) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853149) (lf 1044919785072312328) (lf 14832853149) (lf 14832853149)) (node (lf 3522861) (lf 909834889216999492) (lf 3522861) (lf 3522861))) (node (node (lf 6375596059) (lf 981894675969933336) (lf 6375596059) (lf 6375596059)) (node (lf 1441187619047604256) (lf 8633977048683239768122) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1071984270166999206) (lf 1071957875780075532) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3211615))) (node (node (node (lf 319495) (lf 100059182333963) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 102258474123304) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 8412724220483030745172) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147495) (lf 6494019610548032061466) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695903) (lf 123151745286155) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 1026915279751872556) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 1103478677137915946) (lf 14295916739) (lf 14295916739)) (node (lf 3162391) (lf 7453250308979743342630) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897410068490) (lf 3489988632) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855784546461073558) (lf 1026943867054456884) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17248821409) (lf 891813890416492552) (lf 17248821409) (lf 17248821409)) (node (lf 3473723) (lf 127556502929476) (lf 3473723) (lf 3473723))) (node (node (lf 53330676293661) (lf 1117012562409111576) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 954873077803057216) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098570) (lf 101165405732890) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391851)))) (node (node (node (node (lf 548869) (lf 3473785) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 981870486713958428) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 1053965465221333056) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676909) (lf 909820593149919274) (lf 15906676909) (lf 15906676909))) (node (node (lf 221195) (lf 1035922479140667403) (lf 221195) (lf 221195)) (node (lf 129205167022243) (lf 119852807749672) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495237412451287052) (lf 134702523547656) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007229) (lf 7453232291282698944544) (lf 2007229) (lf 2007229))) (node (node (lf 792721505079361672) (lf 1026932871938015243) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4362477613) (lf 8412724198492798189612) (lf 4362477613) (lf 4362477613)) (node (lf 1630359) (lf 1103490773510832196) (lf 1630359) (lf 1630359)) (node (lf 3522845) (lf 828759099868315690) (lf 3522845) (lf 3522845))) (node (node (lf 156132798865420) (lf 102258474123288) (lf 156132798865420) (lf 156132798865420)) (node (lf 855787295844221098) (lf 8633977046484216512566) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 13134604253569890156580) (lf 882786900220870668) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3227975))) (node (node (node (lf 1204363) (lf 9060024344) (lf 1204363) (lf 1204363)) (node (lf 55528894275589) (lf 7527172387765978988572) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027736546106405347334) (lf 8634031099575349706824) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1076488969238724782) (lf 1071967771921596490) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 95118293049477) (lf 126450682724363) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 1117009263874179112) (lf 97318390292645) (lf 97318390292645)) (node (lf 909391) (lf 12349243509) (lf 909391) (lf 909391)) (node (lf 3227907) (lf 7453376406470775062560) (lf 3227907) (lf 3227907))) (node (node (lf 85771907383428) (lf 1026943867054456843) (lf 85771907383428) (lf 85771907383428)) (node (lf 3691405331) (lf 109955995140148) (lf 3691405331) (lf 3691405331)) (node (lf 1558297154224275482) (lf 101165002981384) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457321) (lf 1071957878195994672) (lf 3457321) (lf 3457321))) (node (node (lf 8117288054694580748428) (lf 1008908577555300376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11732412989545260630046) (lf 9150639002936354357302) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 13208400242012121219110) (lf 6272640659568023879692) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375445))) (node (node (node (lf 11074084997) (lf 85765396856843) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 9150593952646429409308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512009) (lf 9150639012831959007304) (lf 13490512009) (lf 13490512009)) (node (lf 1859795) (lf 7453367393773962166294) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 981886979388424203) (lf 1187979) (lf 1187979)) (node (lf 8707655931444491223180) (lf 1116987273641361452) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510190665) (lf 134702523777060) (lf 6510190665) (lf 6510190665)) (node (lf 3178765) (lf 127555698196516) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768329) (lf 774704900767711256) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957911) (lf 954875276826345524) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832804045) (lf 828752500516749320) (lf 14832804045) (lf 14832804045)) (node (lf 3309873) (lf 127556637884486) (lf 3309873) (lf 3309873))) (node (node (lf 10805829787) (lf 1053952271081603096) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 8265096210403906191418) (lf 4765294659) (lf 4765294659)) (node (lf 136904835916005) (lf 7453376395475658784780) (lf 136904835916005) (lf 136904835916005)) (lf 3342687))) (node (node (node (lf 1368199) (lf 109955994943499) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 116553870114856) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 8412724223781565628506) (lf 129206375243971) (lf 129206375243971)) (node (lf 206716307161204) (lf 1044928582373425178) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1140957193) (lf 128649974513675) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 7822320301741961707564) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 101166881873968) (lf 1728659) (lf 1728659)) (node (lf 3293463) (lf 8781442903887011250214) (lf 3293463) (lf 3293463))) (node (node (lf 120407060603027) (lf 112155286634520) (lf 120407060603027) (lf 120407060603027)) (node (lf 16644513974) (lf 1053967664244621364) (lf 16644513974) (lf 16644513974)) (node (lf 7181475939) (lf 7453340364479616499720) (lf 7181475939) (lf 7181475939)) (node (lf 3244351) (lf 127556637147206) (lf 3244351) (lf 3244351))) (node (node (lf 87046200935750735069642768) (lf 1117015860944044056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 46734412161093) (lf 1035937872303685696) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407546245323) (lf 765699907515662368) (lf 131407546245323) (lf 131407546245323)) (lf 3539307)))) (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 837755296893321244) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167502018) (lf 1117021358502264896) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449960551) (lf 107764488765508) (lf 7449960551) (lf 7449960551))) (node (node (lf 1269899) (lf 9060220980) (lf 1269899) (lf 1269899)) (node (lf 8633913991695749628042) (lf 954873077803057192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886871693) (lf 134705744773128) (lf 130305886871693) (lf 130305886871693)) (node (lf 1153055660864929980) (lf 7305703374689027883040) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 10134659219) (lf 981901273039798283) (lf 10134659219) (lf 10134659219)) (node (lf 97318457409680) (lf 9150620983040286703660) (lf 97318457409680) (lf 97318457409680)) (node (lf 1745097) (lf 1103512763877933126) (lf 1745097) (lf 1745097)) (node (lf 3277089) (lf 127555698245674) (lf 3277089) (lf 3277089))) (node (node (lf 86322065875085) (lf 116553870114840) (lf 86322065875085) (lf 86322065875085)) (node (lf 855786745484361882) (lf 8412634131997808754742) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 125909316706469) (lf 127553282080780) (lf 125909316706469) (lf 125909316706469)) (lf 3162443))) (node (node (node (lf 1597587) (lf 102258473893899) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 8412616103305648078876) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777987) (lf 8486484168583169130568) (lf 15503777987) (lf 15503777987)) (node (lf 958547) (lf 7453223278585886048278) (lf 958547) (lf 958547))) (node (node (lf 6346382602072256233604) (lf 136348770959412) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 1026943867054456872) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 1103478675795738646) (lf 6375989319) (lf 6375989319)) (node (lf 3350935) (lf 1071984265401319456) (lf 3350935) (lf 3350935))) (node (node (lf 954848892909928580) (lf 1053965465221333003) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824099) (lf 123151745286196) (lf 12550824099) (lf 12550824099)) (node (lf 120960977617098) (lf 81372988030984) (lf 120960977617098) (lf 120960977617098)) (node (lf 3244331) (lf 1044943977012838448) (lf 3244331) (lf 3244331))) (node (node (lf 8117414157133615890572) (lf 116553870213144) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325103) (lf 1008908577555349562) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777095) (lf 7453250294686092181516) (lf 131407277777095) (lf 131407277777095)) (lf 3490133))) (node (node (node (lf 13221601413) (lf 981870486713761803) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 837764092583575592) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595131529) (lf 9150566957436944203852) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007157) (lf 8781559988681230073878) (lf 2007157) (lf 2007157))) (node (node (lf 1695889) (lf 1116994970222805003) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 9150404810258172526636) (lf 1433647) (lf 1433647)) (node (lf 794697) (lf 1103478676869480486) (lf 794697) (lf 794697)) (node (lf 3293453) (lf 7453367401470543560740) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 900805692213133336) (lf 1269787) (lf 1269787)) (node (lf 105015642841255) (lf 1117004865827602484) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690034767) (lf 7453232278088559411208) (lf 53332690034767) (lf 53332690034767)) (node (lf 3473717) (lf 130857454469230) (lf 3473717) (lf 3473717))) (node (node (lf 12819095707) (lf 1026932871938015256) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 9150566947541339553850) (lf 13356277955) (lf 13356277955)) (node (lf 1117020816129425608) (lf 8781559983183671934988) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424613))) (node (node (node (lf 40134926082057) (lf 125351036780555) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831861283) (lf 136347495333928) (lf 58827831861283) (lf 58827831861283)) (node (lf 129207314800843) (lf 9150612001129799385178) (lf 129207314800843) (lf 129207314800843)) (node (lf 17249018089) (lf 909828290133966874) (lf 17249018089) (lf 17249018089))) (node (node (lf 2214731785) (lf 136348770959424) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 8486403088396713525292) (lf 12819226795) (lf 12819226795)) (node (lf 1531287650685304900) (lf 1103490772168654896) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3522841) (lf 909828290939273254) (lf 3522841) (lf 3522841))) (node (node (lf 120409073868947) (lf 125351036780568) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576050203) (lf 9150422830154240180278) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772459235) (lf 1044946173351772168) (lf 15772459235) (lf 15772459235)) (lf 3375425)) (node (node (lf 123705863938193) (lf 85766202261532) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505150469) (lf 1035940071326974016) (lf 55530505150469) (lf 55530505150469)) (node (lf 131407411962027) (lf 909815095591780384) (lf 131407411962027) (lf 131407411962027)) (lf 3375473)))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 9150422815860589019164) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 8412634141893413404744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927727) (lf 909831588266197054) (lf 7449927727) (lf 7449927727))) (node (node (lf 42334217805837) (lf 109955995041803) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 1117002666804314152) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 765688910319009804) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2097342) (lf 891813892027105312) (lf 2097342) (lf 2097342))) (node (node (lf 10403111059) (lf 1117009263874179079) (lf 10403111059) (lf 10403111059)) (node (lf 11879694480) (lf 1008906378532012084) (lf 11879694480) (lf 11879694480)) (node (lf 2040009) (lf 134706148212846) (lf 2040009) (lf 2040009)) (node (lf 3162407) (lf 7453376411968333201450) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 900819985864507416) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916332482716) (lf 8265123229802647207990) (lf 103916332482716) (lf 103916332482716)) (node (lf 9003074085041039229124) (lf 828747003226963980) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375437))) (node (node (node (lf 872488965) (lf 116553869885451) (lf 872488965) (lf 872488965)) (node (lf 125355399856260) (lf 8265096193911231774748) (lf 125355399856260) (lf 125355399856260)) (node (lf 4899528773) (lf 8486511190180933402696) (lf 4899528773) (lf 4899528773)) (node (lf 974899) (lf 7305703369191469744150) (lf 974899) (lf 974899))) (node (node (lf 253969) (lf 954863182198259723) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 1117019159478976552) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 1103492969715548186) (lf 16040714443) (lf 16040714443)) (node (lf 3514795) (lf 6494019616045590200356) (lf 3514795) (lf 3514795))) (node (node (lf 84022336846697872777953286) (lf 1035953265466703883) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169332575739954) (lf 918844280247222324) (lf 169332575739954) (lf 169332575739954)) (node (lf 120410617757850) (lf 1044917586049024008) (lf 120410617757850) (lf 120410617757850)) (node (lf 3375405) (lf 1071984266475061296) (lf 3375405) (lf 3375405))) (node (node (lf 4228128799) (lf 126450682822680) (lf 4228128799) (lf 4228128799)) (node (lf 860289795624386718) (lf 8043681238323460374586) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131407143526567) (lf 1044931879968833548) (lf 131407143526567) (lf 131407143526567)) (lf 3473755))) (node (node (node (lf 7231862348606289805445) (lf 1116978477548142603) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981531652230) (lf 1008900880973791272) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979623499) (lf 9150621000632472748108) (lf 58829979623499) (lf 58829979623499)) (node (lf 958517) (lf 7453223280784909303834) (lf 958517) (lf 958517))) (node (node (lf 1302663) (lf 112155286831115) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 918828887084367916) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 909818392046288934) (lf 6107603027) (lf 6107603027)) (node (lf 3244303) (lf 909817290991157284) (lf 3244303) (lf 3244303))) (node (node (lf 50031738707987) (lf 1026906483658555416) (lf 50031738707987) (lf 50031738707987)) (node (lf 855785096552530086) (lf 1117009263874179124) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1576312102422429726) (lf 7305703361494888349704) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3424567) (lf 1044946176975650878) (lf 3424567) (lf 3424567))) (node (node (lf 35736342749213) (lf 1117009263874179096) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624729795) (lf 9150611983537613340730) (lf 13624729795) (lf 13624729795)) (node (lf 136355080093896) (lf 891795199524126742) (lf 136355080093896) (lf 136355080093896)) (lf 3359079))) (node (node (node (lf 79791760605869320014209030) (lf 136348502523944) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90068884532267569981440010) (lf 900822184887795752) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478226456714) (lf 9150639026026098540640) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1153058410180968632) (lf 1044942876024799258) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 270353) (lf 954873077803057163) (lf 270353) (lf 270353)) (node (lf 16040583343) (lf 8412634126500250615852) (lf 16040583343) (lf 16040583343)) (node (lf 14295916693) (lf 1103512762401538096) (lf 14295916693) (lf 14295916693)) (node (lf 3277083) (lf 7453340380972290916390) (lf 3277083) (lf 3277083))) (node (node (lf 8043618171440365453450) (lf 94561490010136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1414164371814563866) (lf 981884780365217846) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504007363) (lf 693635715870965772) (lf 15504007363) (lf 15504007363)) (lf 3506497)) (node (node (lf 1008894837821505680) (lf 1026906483658653724) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907571876035) (lf 1026937269984591936) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071986469458690218) (lf 101166076821540) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3482023))))) (node (node (node (node (node (lf 90117) (lf 3408249) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 9150359765465805717532) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 1117012562409111616) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726093) (lf 891803995617148966) (lf 15906726093) (lf 15906726093))) (node (node (lf 109960827576454) (lf 954857684640038923) (lf 109960827576454) (lf 109960827576454)) (node (lf 129205167038635) (lf 109955995140136) (lf 129205167038635) (lf 129205167038635)) (node (lf 5167996941) (lf 1103473177297993736) (lf 5167996941) (lf 5167996941)) (node (lf 2105533) (lf 7453223284083444187168) (lf 2105533) (lf 2105533))) (node (node (lf 10805715081) (lf 1053952271081603083) (lf 10805715081) (lf 10805715081)) (node (lf 4362477615) (lf 8265123224305089069100) (lf 4362477615) (lf 4362477615)) (node (lf 9003002017000365523092) (lf 16443572408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3440925) (lf 1044946175365038118) (lf 3440925) (lf 3440925))) (node (node (lf 156132798865434) (lf 1026915279751708696) (lf 156132798865434) (lf 156132798865434)) (node (lf 105015911276699) (lf 8043681236124437119030) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 792714907673296908) (lf 1876069) (lf 1876069)) (lf 3342661))) (node (node (node (lf 1204359) (lf 123154362793995) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 1026906483658850332) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630151012419) (lf 8265096218100487585864) (lf 56630151012419) (lf 56630151012419)) (node (lf 16040943791) (lf 127556637589574) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293082253) (lf 123151745187851) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510458380) (lf 981901273039798312) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 647243) (lf 134705744805900) (lf 647243) (lf 647243)) (node (lf 3162371) (lf 7453340377673756033056) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 1053962166686400523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 981886979388424244) (lf 3557187603) (lf 3557187603)) (node (lf 52232909905947) (lf 720657313366802440) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326247) (lf 909828291610361904) (lf 3326247) (lf 3326247))) (node (node (lf 103914386137229) (lf 900822184887795736) (lf 103914386137229) (lf 103914386137229)) (node (lf 96111964126363120197550110) (lf 8634103147273783115830) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892455) (lf 828752500785184780) (lf 1892455) (lf 1892455)) (lf 3244369))) (node (node (node (lf 4630814725) (lf 136348770959384) (lf 4630814725) (lf 4630814725)) (node (lf 56628540153895) (lf 9150566931048665137180) (lf 56628540153895) (lf 56628540153895)) (node (lf 128106595147973) (lf 9150611991234194735176) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007267) (lf 1071957876451164182) (lf 2007267) (lf 2007267))) (node (node (lf 385055) (lf 102263641604154) (lf 385055) (lf 385055)) (node (lf 130303739076749) (lf 1008900880973856812) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510207049) (lf 1103492970118201376) (lf 6510207049) (lf 6510207049)) (node (lf 3260681) (lf 7453277329477995986980) (lf 3260681) (lf 3260681))) (node (node (lf 12282159251) (lf 1117019160754192486) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578646) (lf 1035937872303685684) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305045) (lf 828750301493461000) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 127556503666756) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 1008916274136809496) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 9150485882748046737466) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1044962122311188646) (lf 7453340366678639755276) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3244383))) (node (node (node (lf 581639) (lf 9060220968) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 4295393320) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 9150593983432754987092) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147447) (lf 828755800259641370) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695919) (lf 125351036977163) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 1053936877918748716) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 909820591069544490) (lf 14295916691) (lf 14295916691)) (node (lf 3211543) (lf 828759099599880230) (lf 3211543) (lf 3211543))) (node (node (lf 102815008792731) (lf 102258474024984) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515702) (lf 1035951066443415604) (lf 1515702) (lf 1515702)) (node (lf 140752589652128) (lf 909828288926007304) (lf 140752589652128) (lf 140752589652128)) (node (lf 3506491) (lf 909835982688829510) (lf 3506491) (lf 3506491))) (node (node (lf 53330676293657) (lf 1026943867054456856) (lf 53330676293657) (lf 53330676293657)) (node (lf 8338874188302428700867) (lf 981894675969933376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098538) (lf 891797398547382298) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3441003)))) (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 1008892084880834588) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 1117015860944044096) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906480301) (lf 101166882127920) (lf 15906480301) (lf 15906480301))) (node (node (lf 352267) (lf 1053936877918584843) (lf 352267) (lf 352267)) (node (lf 6862972516324592599178) (lf 123151745286184) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849541) (lf 1103489669972656136) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941725) (lf 1044926383752790048) (lf 1941725) (lf 1941725))) (node (node (lf 1204243) (lf 1035940071326973963) (lf 1204243) (lf 1204243)) (node (lf 35737416572945) (lf 8634085127377715462188) (lf 35737416572945) (lf 35737416572945)) (node (lf 14161600663) (lf 134705745264708) (lf 14161600663) (lf 14161600663)) (node (lf 3178785) (lf 7453277332776530870314) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397525) (lf 4295393304) (lf 88521223397525) (lf 88521223397525)) (node (lf 855787295844221082) (lf 9150485880549023481910) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1603345245796859940) (lf 891794099475628044) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3260743))) (node (node (node (lf 1335435) (lf 2684551179) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 7822320292945868685340) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736546106338197510) (lf 9150539933640156676168) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 909361) (lf 6272586621870053474326) (lf 909361) (lf 909361))) (node (node (lf 112710479093893) (lf 128649974415371) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511147) (lf 1008926169741606952) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302214727) (lf 16443179156) (lf 5302214727) (lf 5302214727)) (node (lf 3252619) (lf 1044943975939096608) (lf 3252619) (lf 3252619))) (node (node (lf 954848892909928580) (lf 1035951068658057312) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550856883) (lf 112155286831156) (lf 12550856883) (lf 12550856883)) (node (lf 1558295504352788506) (lf 882786899952435208) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522857) (lf 7453340386469849055280) (lf 3522857) (lf 3522857))) (node (node (lf 8117414157133615939732) (lf 1053944574500093976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015911309487) (lf 900822184887844922) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407277777123) (lf 828753600296828940) (lf 131407277777123) (lf 131407277777123)) (lf 3391829))) (node (node (node (lf 13221568645) (lf 837755296490422283) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 9150611967044938924060) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147913) (lf 8043735291414593568844) (lf 128106595147913) (lf 128106595147913)) (node (lf 1859763) (lf 1044943975268007958) (lf 1859763) (lf 1859763))) (node (node (lf 1187975) (lf 1008908580172857402) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 7379517379178834346028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 630857) (lf 1103490771363348516) (lf 630857) (lf 630857)) (node (lf 3195149) (lf 1071957877390688292) (lf 3195149) (lf 3195149))) (node (node (lf 153933775577110) (lf 85765396856856) (lf 153933775577110) (lf 153933775577110)) (node (lf 105015777091751) (lf 981896874993221684) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803997) (lf 7453223270889304653832) (lf 14832803997) (lf 14832803997)) (node (lf 3375413) (lf 111063023206474) (lf 3375413) (lf 3375413))) (node (node (lf 10805829783) (lf 1117002666804314136) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 9150539925943575281722) (lf 5033730115) (lf 5033730115)) (node (lf 128108608659657) (lf 1044943974596919308) (lf 128108608659657) (lf 128108608659657)) (lf 3514795))) (node (node (node (lf 1630343) (lf 112155286634507) (lf 1630343) (lf 1630343)) (node (lf 32438747504683) (lf 119852807651368) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314784459) (lf 8486511200076538052698) (lf 129207314784459) (lf 129207314784459)) (node (lf 206716307161204) (lf 7453277323980437848090) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2214731789) (lf 128652189450304) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 8043681230626878980140) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 134702523875376) (lf 14698569923) (lf 14698569923)) (node (lf 3326231) (lf 855785095410728998) (lf 3326231) (lf 3326231))) (node (node (lf 120409073885339) (lf 116553870016536) (lf 120409073885339) (lf 120409073885339)) (node (lf 16644513974) (lf 1117018059967332404) (lf 16644513974) (lf 16644513974)) (node (lf 6778806339) (lf 1044942874816839688) (lf 6778806339) (lf 6778806339)) (lf 3277119)) (node (node (lf 87046201075363972919820304) (lf 1117018059967332376) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55530505183301) (lf 1053952271081603136) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407546245291) (lf 792721505279934496) (lf 131407546245291) (lf 131407546245291)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 7379535384781250838556) (lf 12013854883) (lf 12013854883)) (node (lf 7822338331541218279556) (lf 7822338331533634011208) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449960527) (lf 108864000393286) (lf 7449960527) (lf 7449960527))) (node (node (lf 1400971) (lf 4295393291) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 1008916274136809512) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1103512759717183496) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248936127) (lf 7453277327278972731424) (lf 17248936127) (lf 17248936127))) (node (node (lf 10403094675) (lf 1026937269984591883) (lf 10403094675) (lf 10403094675)) (node (lf 11879694508) (lf 9150638997438796218412) (lf 11879694508) (lf 11879694508)) (node (lf 2040021) (lf 134705745313866) (lf 2040021) (lf 2040021)) (node (lf 3326241) (lf 7453340383171314171946) (lf 3326241) (lf 3326241))) (node (node (lf 103914386186389) (lf 123151745187864) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107373) (lf 8633995060882726027318) (lf 12685107373) (lf 12685107373)) (node (lf 130307766132933) (lf 1071938084570775564) (lf 130307766132933) (lf 130307766132933)) (lf 3195211))) (node (node (node (lf 1597603) (lf 4295163915) (lf 1597603) (lf 1597603)) (node (lf 94569074278532) (lf 8486403079600620503068) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503843527) (lf 8634058121173113978952) (lf 15503843527) (lf 15503843527)) (node (lf 958515) (lf 828753600967917590) (lf 958515) (lf 958515))) (node (node (lf 7526974222789667537028) (lf 100064618348598) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739125925) (lf 1053965465221333032) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731143) (lf 134702523662358) (lf 7449731143) (lf 7449731143)) (node (lf 3416479) (lf 828753601907441700) (lf 3416479) (lf 3416479))) (node (node (lf 116558702747780) (lf 1117015861950873696) (lf 116558702747780) (lf 116558702747780)) (node (lf 12550824083) (lf 125351036977204) (lf 12550824083) (lf 12550824083)) (node (lf 120960977617050) (lf 127553282048008) (lf 120960977617050) (lf 120960977617050)) (node (lf 3260715) (lf 8781541988576371720240) (lf 3260715) (lf 3260715))) (node (node (lf 1302559) (lf 119852807749656) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 1116994970222854202) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777063) (lf 1044928581433901068) (lf 131407277777063) (lf 131407277777063)) (lf 3539285))) (node (node (node (lf 11074183301) (lf 1008892084880637963) (lf 11074183301) (lf 11074183301)) (node (lf 819750800901554310) (lf 900814488306286632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638012041) (lf 8486511192379956658252) (lf 15638012041) (lf 15638012041)) (node (lf 991349) (lf 6272613645666841002010) (lf 991349) (lf 991349))) (node (node (lf 1302667) (lf 1116994971498381370) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 8264979109117012951084) (lf 3288719403) (lf 3288719403)) (node (lf 598033) (lf 134702523793446) (lf 598033) (lf 598033)) (node (lf 3326221) (lf 1044942876695887908) (lf 3326221) (lf 3326221))) (node (node (lf 50029725442067) (lf 954848888546885656) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015642841239) (lf 981901273039798324) (lf 105015642841239) (lf 105015642841239)) (node (lf 12913153249393756454942) (lf 1044926382142177288) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3506485) (lf 7453367415764194721854) (lf 3506485) (lf 3506485))) (node (node (lf 12819095703) (lf 1117004865827602456) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 8412724206189379584058) (lf 13624713411) (lf 13624713411)) (node (lf 136355080093924) (lf 127552744833036) (lf 136355080093924) (lf 136355080093924)) (lf 3457381))) (node (node (node (lf 79790579942186610048679940) (lf 126450682626059) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90067113590792198824411146) (lf 981884780365135912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314768067) (lf 9150639022727563657306) (lf 129207314768067) (lf 129207314768067)) (node (lf 141303956185273) (lf 127555698114586) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288473609) (lf 918844284475113544) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 8633977040986658373676) (lf 16040452267) (lf 16040452267)) (node (lf 186924762046546) (lf 1103492971191943216) (lf 186924762046546) (lf 186924762046546)) (node (lf 3162395) (lf 101166210596902) (lf 3162395) (lf 3162395))) (node (node (lf 6862900449933387776138) (lf 126450682626072) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 32439015923739) (lf 900819985864589366) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789635) (lf 127552476397576) (lf 15369789635) (lf 15369789635)) (lf 3408193)) (node (node (lf 88521290514576) (lf 900805692213231644) (lf 88521290514576) (lf 88521290514576)) (node (lf 97926681079912863791333380) (lf 1117004865827602496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407411765419) (lf 127554087452704) (lf 131407411765419) (lf 131407411765419)) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 900805692213428252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167501956) (lf 8486421118188385828936) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030076833839) (lf 891820488291565636) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 80999653353768227677749252) (lf 112155286732811) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 954875276826345512) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097464460) (lf 1103478675124649996) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1949886) (lf 909828290536620064) (lf 1949886) (lf 1949886))) (node (node (lf 12013723795) (lf 1117009263874179083) (lf 12013723795) (lf 12013723795)) (node (lf 11879678096) (lf 1026920777309929524) (lf 11879678096) (lf 11879678096)) (node (lf 15101239497) (lf 666609719791681544) (lf 15101239497) (lf 15101239497)) (node (lf 3211559) (lf 909820589526040618) (lf 3211559) (lf 3211559))) (node (node (lf 103914654638229) (lf 918834384642424856) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564735) (lf 9150566945342316298294) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 7453178237092054122508) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457357))) (node (node (node (lf 2483101701) (lf 119852807421963) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284114751620) (lf 9150539909450900865052) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 8634085142770878251080) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 7453277321781414592534) (lf 811091) (lf 811091))) (node (node (lf 385041) (lf 1008906381149601846) (lf 385041) (lf 385041)) (node (lf 130304007577765) (lf 1117021358502264872) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 134705744920602) (lf 16040714439) (lf 16040714439)) (node (lf 3383707) (lf 828755800930730020) (lf 3383707) (lf 3383707))) (node (node (lf 10256524826167014998022) (lf 1053967664244621323) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 169332575739940) (lf 954873077803057204) (lf 169332575739940) (lf 169332575739940)) (node (lf 15101305051) (lf 6272586614173472079880) (lf 15101305051) (lf 15101305051)) (node (lf 3391789) (lf 909831590682116158) (lf 3391789) (lf 3391789))) (node (node (lf 6375612447) (lf 128649974513688) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 8265042167208377647162) (lf 35738356162593) (lf 35738356162593)) (node (lf 127008828350631) (lf 882806691430170636) (lf 127008828350631) (lf 127008828350631)) (lf 3490139))) (node (node (node (lf 1105927) (lf 1116978478823964700) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1026915279751708712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 9150639015030982262860) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040053) (lf 6272640667264605274138) (lf 2040053) (lf 2040053))) (node (node (lf 1433735) (lf 116553870213131) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 954857684640202796) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 1103492970520854566) (lf 5704933395) (lf 5704933395)) (node (lf 3260687) (lf 1044946175230820388) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 1035913683047514136) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855785096552530070) (lf 1008926169741606964) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1843297) (lf 7453277314084833198088) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 8781560010671462629438) (lf 3359035) (lf 3359035))) (node (node (lf 53330676293663) (lf 1008926169741606936) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161600707) (lf 9150620990736868098106) (lf 14161600707) (lf 14161600707)) (node (lf 136355080077512) (lf 909809598033641494) (lf 136355080077512) (lf 136355080077512)) (lf 3424615))) (node (node (node (lf 79174032212100) (lf 94561490010123) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816082665643) (lf 981886979388424232) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058123378647646346) (lf 9150621013826612281444) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3113076) (lf 7453376403172240179226) (lf 3113076) (lf 3113076))) (node (node (lf 401425) (lf 1008916276754251848) (lf 401425) (lf 401425)) (node (lf 1450033) (lf 8633995055385167888428) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 134703329247300) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293467) (lf 7305793449980110340134) (lf 3293467) (lf 3293467))) (node (node (lf 8043618172539877081226) (lf 94562295316504) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414162721943142426) (lf 1008906378532094006) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007331) (lf 720657313635237900) (lf 15504007331) (lf 15504007331)) (lf 3522881)) (node (node (lf 123156108132496) (lf 1035913683047612444) (lf 123156108132496) (lf 123156108132496)) (node (lf 117111747289283) (lf 1035944469373550656) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071986469458493610) (lf 891802896105521188) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3539313))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 85766202359836) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 1026943867054456896) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906726061) (lf 909818394126663718) (lf 15906726061) (lf 15906726061))) (node (node (lf 1138699) (lf 1008900880973791243) (lf 1138699) (lf 1138699)) (node (lf 102816082649251) (lf 112155286831144) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 1103475376321282056) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007277) (lf 1044925284241145888) (lf 2007277) (lf 2007277))) (node (node (lf 11879456905) (lf 1117002667811340360) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605737) (lf 8412697176895033917484) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728711) (lf 909831586185822270) (lf 1728711) (lf 1728711)) (node (lf 3473693) (lf 8781559997477323096102) (lf 3473693) (lf 3473693))) (node (node (lf 1279039888305635340) (lf 1053936877918584856) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911211163) (lf 8412616117599299239990) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603345245797105732) (lf 101165003014156) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3162439))) (node (node (node (lf 1335431) (lf 126452897726475) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 1035913683047809052) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027628456416746422278) (lf 8412670170690432434248) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040911055) (lf 111060607287370) (lf 16040911055) (lf 16040911055))) (node (node (lf 112710479126669) (lf 123154631229492) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351104630041640972) (lf 1008922871206674472) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 647239) (lf 1103512759985618956) (lf 647239) (lf 647239)) (node (lf 3187075) (lf 7305793446681575456800) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670547) (lf 1117012562409111563) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959873587) (lf 1008908577555300404) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 747678911131074568) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408169) (lf 101166881685552) (lf 3408169) (lf 3408169))) (node (node (lf 121506572181645) (lf 954865381221548056) (lf 121506572181645) (lf 121506572181645)) (node (lf 11732417495893935505438) (lf 9150611981338590085174) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 61029808136231) (lf 7453223273088327909388) (lf 61029808136231) (lf 61029808136231)) (lf 3260753))) (node (node (node (lf 9463472261) (lf 774704900767711243) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 8412724189696705167388) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 8634112164368642523208) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007251) (lf 7453340372176197894166) (lf 2007251) (lf 2007251))) (node (node (lf 647215) (lf 102258876825611) (lf 647215) (lf 647215)) (node (lf 6936768500368374268044) (lf 1026915279751774252) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 647241) (lf 1103473179177041956) (lf 647241) (lf 647241)) (node (lf 3293449) (lf 1044931881579446308) (lf 3293449) (lf 3293449))) (node (node (lf 12282224791) (lf 1117021359777448042) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091763) (lf 1053952271081603124) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101305037) (lf 7453205256490795139080) (lf 15101305037) (lf 15101305037)) (node (lf 3211569) (lf 1071964475802632260) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 1026930672914726936) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 8265060181606887161914) (lf 175926222913568) (lf 175926222913568)) (node (lf 1071984270166769830) (lf 7305793435686459179020) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3277151))) (node (node (node (lf 1122439) (lf 4295294987) (lf 1122439) (lf 1122439)) (node (lf 1333091880732508196) (lf 109955995041832) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 129206509478091) (lf 9150611997831264501844) (lf 129206509478091) (lf 129206509478091)) (node (lf 7986798647) (lf 7453250302382673575962) (lf 7986798647) (lf 7986798647))) (node (node (lf 7600842271574581133446) (lf 126452897726528) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 1116987273641459756) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 1103492970789290026) (lf 1794259) (lf 1794259)) (node (lf 3227927) (lf 7453277330577507614758) (lf 3227927) (lf 3227927))) (node (node (lf 120407194837147) (lf 4295295000) (lf 120407194837147) (lf 120407194837147)) (node (lf 16644513974) (lf 1053965465221333044) (lf 16644513974) (lf 16644513974)) (node (lf 1859683) (lf 127555697967112) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 1044946177512521798) (lf 3522875) (lf 3522875))) (node (node (lf 53330676293649) (lf 1035951066443415576) (lf 53330676293649) (lf 53330676293649)) (node (lf 1613893) (lf 1008916274136809536) (lf 1613893) (lf 1613893)) (node (lf 1630363545428901930) (lf 909811797056897050) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3457387)))) (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 1116978477548339228) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 1117018059967332416) (lf 125907840311429) (lf 125907840311429)) (node (lf 1067481769849749676) (lf 891809493175287856) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 614411) (lf 1116987273641295883) (lf 614411) (lf 614411)) (node (lf 8633859947400709554314) (lf 136347495432232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 1103490769484300296) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941693) (lf 7453250305681208459296) (lf 1941693) (lf 1941693))) (node (node (lf 1812127763) (lf 1053954470104891403) (lf 1812127763) (lf 1812127763)) (node (lf 4362477609) (lf 9150593961442522431532) (lf 4362477609) (lf 4362477609)) (node (lf 14094483606) (lf 1103512763743715396) (lf 14094483606) (lf 14094483606)) (node (lf 3211553) (lf 1044931881982099498) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397517) (lf 109955995041816) (lf 88521223397517) (lf 88521223397517)) (node (lf 855787295844155546) (lf 8043699250522946633782) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 128108474425541) (lf 909808497985142796) (lf 128108474425541) (lf 128108474425541)) (lf 3293511))) (node (node (node (lf 1597579) (lf 94560952975371) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 8043681221830785957916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512067) (lf 8265123239698251857992) (lf 13490512067) (lf 13490512067)) (node (lf 24696963120) (lf 7453178242589612261398) (lf 24696963120) (lf 24696963120))) (node (node (lf 112711552835717) (lf 136347495333895) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 1053962166686400552) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 134703731605578) (lf 6375989323) (lf 6375989323)) (node (lf 3293443) (lf 909815091967901728) (lf 3293443) (lf 3293443))) (node (node (lf 116558702747794) (lf 1035951066443415563) (lf 116558702747794) (lf 116558702747794)) (node (lf 12282388643) (lf 116553870213172) (lf 12282388643) (lf 12282388643)) (node (lf 121510733439131) (lf 891794099207192584) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162411) (lf 7305793455477668479024) (lf 3162411) (lf 3162411))) (node (node (lf 8117414157133615939724) (lf 1116994970222805016) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105015911309471) (lf 954865381221597242) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108608643271) (lf 7453232280287582666764) (lf 128108608643271) (lf 128108608643271)) (lf 3424597))) (node (node (node (lf 10000375941) (lf 85766202163211) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 9150620974244193681436) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638012101) (lf 9150539935839179931724) (lf 15638012101) (lf 15638012101)) (node (lf 1728691) (lf 909809594409762838) (lf 1728691) (lf 1728691))) (node (node (lf 1302673) (lf 1026922976333217803) (lf 1302673) (lf 1302673)) (node (lf 8707709974640019669132) (lf 8264961094718503436332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 794701) (lf 134705745002532) (lf 794701) (lf 794701)) (node (lf 3244301) (lf 7453340379872779288612) (lf 3244301) (lf 3244301))) (node (node (lf 1261025489527685128) (lf 819740897712504856) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105015777091735) (lf 1008918473160097844) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832738461) (lf 1044925282630533128) (lf 14832738461) (lf 14832738461)) (node (lf 3391797) (lf 127556906319946) (lf 3391797) (lf 3391797))) (node (node (lf 12819112095) (lf 981896874993221656) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 8265123232001670463546) (lf 5033746499) (lf 5033746499)) (node (lf 136904835915977) (lf 909804096851623948) (lf 136904835915977) (lf 136904835915977)) (lf 3375461))) (node (node (node (lf 1122313) (lf 116553870016523) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 123151745187880) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416439491) (lf 8634085152666482901082) (lf 120410416439491) (lf 120410416439491)) (node (lf 206716307161204) (lf 1044931880908357658) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3288473613) (lf 136348502523968) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 8265042159511796252716) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 1103486374122078256) (lf 14698569875) (lf 14698569875)) (node (lf 3408153) (lf 882806693175001126) (lf 3408153) (lf 3408153))) (node (node (lf 120407194820755) (lf 119852807553048) (lf 120407194820755) (lf 120407194820755)) (node (lf 2031801) (lf 1117019159478976564) (lf 2031801) (lf 2031801)) (node (lf 7181492323) (lf 1044943974328483848) (lf 7181492323) (lf 7181492323)) (lf 3309887)) (node (node (lf 87046201075363972919787536) (lf 1117019159478976536) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042054213) (lf 1117002666804314176) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307900137643) (lf 101165808386080) (lf 130307900137643) (lf 130307900137643)) (lf 3309935)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 8043618171436002656284) (lf 15235080355) (lf 15235080355)) (node (lf 8412634141899923931268) (lf 8043699260418551283784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960495) (lf 111063023648842) (lf 7449960495) (lf 7449960495))) (node (node (lf 1663115) (lf 109955995041799) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 1026930672914726952) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464516) (lf 134700107661324) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2097390) (lf 1044931881311010848) (lf 2097390) (lf 2097390))) (node (node (lf 12013707411) (lf 1035944469373550603) (lf 12013707411) (lf 12013707411)) (node (lf 97318457409680) (lf 918834384642424884) (lf 97318457409680) (lf 97318457409680)) (node (lf 1843401) (lf 1103512764146368586) (lf 1843401) (lf 1843401)) (node (lf 3195173) (lf 7305793452179133595690) (lf 3195173) (lf 3195173))) (node (node (lf 103914386186381) (lf 125351036878872) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107357) (lf 9150503894947532996662) (lf 12685107357) (lf 12685107357)) (node (lf 130307766132901) (lf 7453160222693544607756) (lf 130307766132901) (lf 130307766132901)) (lf 3244363))) (node (node (node (lf 7158066364012550996100) (lf 109960223064088) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 9150485866255372320796) (lf 125355869642914) (lf 125355869642914)) (node (lf 8486430125394151096454) (lf 9150566955237920948296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974947) (lf 7453232285785140805654) (lf 974947) (lf 974947))) (node (node (lf 7527046280383705464964) (lf 900819990092513334) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 1117015860944044072) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449862223) (lf 1103492969447112726) (lf 7449862223) (lf 7449862223)) (node (lf 3449251) (lf 7453232293481722200100) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 1117015860944044043) (lf 1237015) (lf 1237015)) (node (lf 837769598262853778) (lf 128649974513716) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120960977551514) (lf 828744803935240200) (lf 120960977551514) (lf 120960977551514)) (node (lf 3309867) (lf 909823888060923952) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 123151745286168) (lf 2214846491) (lf 2214846491)) (node (lf 12819292335) (lf 7527172404258653405242) (lf 12819292335) (lf 12819292335)) (node (lf 128108608413863) (lf 828759097855049740) (lf 128108608413863) (lf 128108608413863)) (lf 3359067))) (node (node (node (lf 13221666949) (lf 1035913683047514123) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583015338118) (lf 918828887084204072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044945627757707400) (lf 8634085144969901506636) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 958565) (lf 7453205266386399789082) (lf 958565) (lf 958565))) (node (node (lf 1433739) (lf 109960223064128) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 9150422824656682041388) (lf 3288719399) (lf 3288719399)) (node (lf 12396644405983100600336) (lf 1103489671985922086) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 3162383) (lf 7453376408669798318116) (lf 3162383) (lf 3162383))) (node (node (lf 50031738724379) (lf 981870486713761816) (lf 50031738724379) (lf 50031738724379)) (node (lf 100617327796375) (lf 1008922871206674484) (lf 100617327796375) (lf 100617327796375)) (node (lf 12913153249393756454942) (lf 7453250292487068925960) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522869) (lf 7453376422963449479230) (lf 3522869) (lf 3522869))) (node (node (lf 855771900802187414) (lf 981901273039798296) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14161584323) (lf 8634085135074296856634) (lf 14161584323) (lf 14161584323)) (node (lf 128108541542600) (lf 792716007721795606) (lf 128108541542600) (lf 128108541542600)) (lf 3506533))) (node (node (node (lf 79791760533807327459983364) (lf 126453166161960) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 1008906378532012072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 9150612004428334268512) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17249018041) (lf 7453340374375221149722) (lf 17249018041) (lf 17249018041))) (node (node (lf 139273) (lf 954873077803057159) (lf 139273) (lf 139273)) (node (lf 12819226791) (lf 9150485875051465343020) (lf 12819226791) (lf 12819226791)) (node (lf 186924762046532) (lf 127555160940592) (lf 186924762046532) (lf 186924762046532)) (node (lf 3195163) (lf 127555698212902) (lf 3195163) (lf 3195163))) (node (node (lf 8043492070650799079562) (lf 128649974317080) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414164371814629418) (lf 918834384642506806) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789603) (lf 1071984263790706696) (lf 15369789603) (lf 15369789603)) (lf 3440961)) (node (node (lf 1008894837821505680) (lf 981870486713860124) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926681115943860034904068) (lf 981901273039798336) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 129207851638955) (lf 765702106538917924) (lf 129207851638955) (lf 129207851638955)) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 954848888547180572) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 8633995070778330677320) (lf 1630279) (lf 1630279)) (node (lf 13503516619794991923246) (lf 909834886801080388) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81000833945388945089052676) (lf 116553870114827) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068262641749675245580) (lf 1008918473160097832) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854107422429315212) (lf 134702523580428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105593) (lf 101165807943712) (lf 2105593) (lf 2105593))) (node (node (lf 14161207443) (lf 1008926169741606923) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1116992771199516724) (lf 1466419) (lf 1466419)) (node (lf 16711852233) (lf 828739306377019400) (lf 16711852233) (lf 16711852233)) (node (lf 3227943) (lf 1044946175633473578) (lf 3227943) (lf 3227943))) (node (node (lf 121506840682645) (lf 1008906378532012056) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738356244535) (lf 8412724203990356328502) (lf 35738356244535) (lf 35738356244535)) (node (lf 9003056068993060733092) (lf 1044919785340747788) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490125))) (node (node (node (lf 4630585349) (lf 123154362794008) (lf 4630585349) (lf 4630585349)) (node (lf 125355869642884) (lf 8265123215508996046876) (lf 125355869642884) (lf 125355869642884)) (node (lf 4899528713) (lf 9150593976835685220424) (lf 4899528713) (lf 4899528713)) (node (lf 811059) (lf 891813891356016662) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 1008906378532012043) (lf 253963) (lf 253963)) (node (lf 103915728511117) (lf 900814488306352172) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302231113) (lf 101165808132128) (lf 5302231113) (lf 5302231113)) (node (lf 3178761) (lf 7453250307880231714852) (lf 3178761) (lf 3178761))) (node (node (lf 10256632915856673923078) (lf 1053968763756265483) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1499191) (lf 981894675969933364) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 828747002958528520) (lf 14832853205) (lf 14832853205)) (node (lf 3440941) (lf 127556101013566) (lf 3440941) (lf 3440941))) (node (node (lf 2080595991) (lf 136347495432216) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 8412616119798322495546) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143297191) (lf 909828289194442764) (lf 131407143297191) (lf 131407143297191)) (lf 3539291))) (node (node (node (lf 73735) (lf 94560953106443) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 1035922479140667432) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 8412697198885266473044) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007269) (lf 828753601236353050) (lf 2007269) (lf 2007269))) (node (node (lf 1695879) (lf 119852807749643) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 981879282807078956) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 134705745018918) (lf 1745107) (lf 1745107)) (node (lf 3293455) (lf 1071984265669754916) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 1116978477548142616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 828762948696850582) (lf 1035947767908483124) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510338081) (lf 1044931879700398088) (lf 6510338081) (lf 6510338081)) (node (lf 3391803) (lf 1044943978355015748) (lf 3391803) (lf 3391803))) (node (node (lf 35736342732825) (lf 1026940568519524376) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235342531) (lf 9150639005135377612858) (lf 15235342531) (lf 15235342531)) (node (lf 1925227) (lf 127553416364054) (lf 1925227) (lf 1925227)) (lf 3457383))) (node (node (node (lf 900799099506311300) (lf 94562295316491) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129204361732267) (lf 1008908577555300392) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478159274122) (lf 9150639028225121796196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105589) (lf 1044943975536443418) (lf 2105589) (lf 2105589))) (node (node (lf 9731940489) (lf 1026930672914726923) (lf 9731940489) (lf 9731940489)) (node (lf 26941189365801) (lf 9150503889449974857772) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832804037) (lf 134703463465030) (lf 14832804037) (lf 14832804037)) (node (lf 3326235) (lf 7453367402570055188518) (lf 3326235) (lf 3326235))) (node (node (lf 1286173) (lf 900814488306286616) (lf 1286173) (lf 1286173)) (node (lf 105016045559979) (lf 1026920777310011446) (lf 105016045559979) (lf 105016045559979)) (node (lf 15772442819) (lf 738671712144752652) (lf 15772442819) (lf 15772442819)) (lf 3547567)) (node (node (lf 123156108116112) (lf 1116978477548240924) (lf 123156108116112) (lf 123156108116112)) (node (lf 125907840311491) (lf 1117009263874179136) (lf 125907840311491) (lf 125907840311491)) (node (lf 1062978719843958954) (lf 909817294615035940) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3359091))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 900805692213329948) (lf 3422871587) (lf 3422871587)) (node (lf 125907571875973) (lf 1035951066443415616) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676941) (lf 792727002838073386) (lf 15906676941) (lf 15906676941))) (node (node (lf 106507) (lf 1026915279751708683) (lf 106507) (lf 106507)) (node (lf 129205167055019) (lf 116553870213160) (lf 129205167055019) (lf 129205167055019)) (node (lf 5167947789) (lf 1103478674856214536) (lf 5167947789) (lf 5167947789)) (node (lf 2007261) (lf 828753601639006240) (lf 2007261) (lf 2007261))) (node (node (lf 11879587985) (lf 1008918475777507404) (lf 11879587985) (lf 11879587985)) (node (lf 3288703017) (lf 9150566939844758159404) (lf 3288703017) (lf 3288703017)) (node (lf 1728663) (lf 1103492972131467326) (lf 1728663) (lf 1728663)) (node (lf 3490077) (lf 1071984265803972646) (lf 3490077) (lf 3490077))) (node (node (lf 156132597514252) (lf 1116987273641295896) (lf 156132597514252) (lf 156132597514252)) (node (lf 102816351084699) (lf 8486403093894271664182) (lf 102816351084699) (lf 102816351084699)) (node (lf 1603345245797105700) (lf 855765302456598540) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3211591))) (node (node (node (lf 1597575) (lf 85763786211339) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 1116978477548437532) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 8486457146985404858440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911023) (lf 127556906025034) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552868493) (lf 125351036878859) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351106279510409228) (lf 1026937269984591912) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 778319) (lf 134701986775088) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 7453367399271520305184) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670533) (lf 1026943869403299936) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691405347) (lf 1116994970222805044) (lf 3691405347) (lf 3691405347)) (node (lf 1558297154224275530) (lf 792714907404861448) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424553) (lf 127555698294832) (lf 3424553) (lf 3424553))) (node (node (lf 6936696433977169445004) (lf 981886979388424216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11732417495893667069982) (lf 9150620988537844842550) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 65427854647335) (lf 1044925282898968588) (lf 65427854647335) (lf 65427854647335)) (lf 3342673))) (node (node (node (lf 10000343173) (lf 774704907143184412) (lf 10000343173) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 8486511165991677591580) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 9150620998433449492552) (lf 15638012103) (lf 15638012103)) (node (lf 2007219) (lf 7305793441184017317910) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723245044590002182) (lf 954865381221548043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486564) (lf 1053936877918650412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 794703) (lf 1103478676735262756) (lf 794703) (lf 794703)) (node (lf 3326217) (lf 909828290805055524) (lf 3326217) (lf 3326217))) (node (node (lf 819742003734659206) (lf 85764591550488) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957927) (lf 1117002666804314164) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 1044923083607244808) (lf 15101304989) (lf 15101304989)) (node (lf 3260721) (lf 909835988728627270) (lf 3260721) (lf 3260721))) (node (node (lf 6375858207) (lf 1035937872303685656) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 9150503897146556252218) (lf 1597507) (lf 1597507)) (node (lf 1071983720075411622) (lf 7453367388276404027404) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3318163))) (node (node (node (lf 1237127) (lf 109960223064104) (lf 1237127) (lf 1237127)) (node (lf 1333091880732491784) (lf 112155286732840) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 120410282221763) (lf 9150639019429028773972) (lf 120410282221763) (lf 120410282221763)) (node (lf 2039929) (lf 765696605356900378) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 126450682822667) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 7527172396562072010796) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 134705745051690) (lf 1728707) (lf 1728707)) (node (lf 3277079) (lf 1044931881713664038) (lf 3277079) (lf 3277079))) (node (node (lf 102814874558611) (lf 109955994943512) (lf 102814874558611) (lf 102814874558611)) (node (lf 16644513974) (lf 1117015860944044084) (lf 16644513974) (lf 16644513974)) (node (lf 6913040483) (lf 1071957875511640072) (lf 6913040483) (lf 6913040483)) (node (lf 3211583) (lf 8781560015069509140550) (lf 3211583) (lf 3211583))) (node (node (lf 87045020344130017658339344) (lf 1053965465221333016) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55530505150531) (lf 1026930672914726976) (lf 55530505150531) (lf 55530505150531)) (node (lf 1630361895557480490) (lf 127553684799514) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506539)))) (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 9150404801462079504412) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 1117019159478976576) (lf 125908377182341) (lf 125908377182341)) (node (lf 1957999) (lf 909823891684802608) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 1116987274916986924) (lf 1155211) (lf 1155211)) (node (lf 8633913991695816810634) (lf 918844280247222312) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 112713566560397) (lf 1103492968507588616) (lf 112713566560397) (lf 112713566560397)) (node (lf 1810621) (lf 828759099197227040) (lf 1810621) (lf 1810621))) (node (node (lf 5570256915) (lf 1117004867103031372) (lf 5570256915) (lf 5570256915)) (node (lf 91880723694654925561987088) (lf 9150611975841031946284) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1843413) (lf 134705745281094) (lf 1843413) (lf 1843413)) (node (lf 3244321) (lf 909828291207708714) (lf 3244321) (lf 3244321))) (node (node (lf 121506840682651) (lf 112155286732824) (lf 121506840682651) (lf 121506840682651)) (node (lf 846779546229620890) (lf 8265060179407863906358) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 128108474425509) (lf 81373256466444) (lf 128108474425509) (lf 128108474425509)) (lf 3342663))) (node (node (node (lf 1335443) (lf 100064618266648) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 8265042150715703230492) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503794375) (lf 8412697192288196706376) (lf 15503794375) (lf 15503794375)) (node (lf 958563) (lf 7453205264187376533526) (lf 958563) (lf 958563))) (node (node (lf 112711552966797) (lf 136347495333899) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577771) (lf 1117012562409111592) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 16443572372) (lf 7449731147) (lf 7449731147)) (node (lf 3318163) (lf 1044946174962384928) (lf 3318163) (lf 3318163))) (node (node (lf 116558232961156) (lf 1053965467167572064) (lf 116558232961156) (lf 116558232961156)) (node (lf 12282388627) (lf 119852807749684) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 909808497716707336) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195179) (lf 7453376415266868084784) (lf 3195179) (lf 3195179))) (node (node (lf 8117414155484147122316) (lf 109955995140120) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819325111) (lf 981886979388473402) (lf 12819325111) (lf 12819325111)) (node (lf 128108608643239) (lf 828755799320117260) (lf 128108608643239) (lf 128108608643239)) (lf 3473749))) (node (node (node (lf 11074117765) (lf 954848888546885643) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 9150638988642703196188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 8265123241897275113548) (lf 13490495625) (lf 13490495625)) (node (lf 134155586912434) (lf 1044946174291296278) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1433745) (lf 1035930175722176523) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488437388) (lf 8412535047308448284716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 630801) (lf 1103512761596231716) (lf 630801) (lf 630801)) (node (lf 3260685) (lf 7305793448880598712356) (lf 3260685) (lf 3260685))) (node (node (lf 153933775577096) (lf 85766202163224) (lf 153933775577096) (lf 153933775577096)) (node (lf 101717107859607) (lf 1053954470104891444) (lf 101717107859607) (lf 101717107859607)) (node (lf 8265136760400524181660) (lf 828753600028393480) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3424565) (lf 15570763870) (lf 3424565) (lf 3424565))) (node (node (lf 10671579287) (lf 1008918473160097816) (lf 10671579287) (lf 10671579287)) (node (lf 5570617411) (lf 8412697184591615311930) (lf 5570617411) (lf 5570617411)) (node (lf 136904835899593) (lf 1044946173620207628) (lf 136904835899593) (lf 136904835899593)) (lf 3391845))) (node (node (node (lf 40134926016521) (lf 123154362794024) (lf 40134926016521) (lf 40134926016521)) (node (lf 58827831894059) (lf 128649974415400) (lf 58827831894059) (lf 58827831894059)) (node (lf 129206509461699) (lf 9150593986731289870426) (lf 129206509461699) (lf 129206509461699)) (node (lf 25233924212) (lf 891813891624452122) (lf 25233924212) (lf 25233924212))) (node (node (lf 139277) (lf 136347495432203) (lf 139277) (lf 139277)) (node (lf 11745452199) (lf 8412616112101741101100) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 1103489672657010736) (lf 1744981) (lf 1744981)) (node (lf 3490073) (lf 891813892429758502) (lf 3490073) (lf 3490073))) (node (node (lf 120409073901723) (lf 123151745089560) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 1117021358502264884) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 909801897828368392) (lf 15504023779) (lf 15504023779)) (lf 3350935)) (node (node (lf 123705863954589) (lf 1117021358502264856) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042086981) (lf 1008918473160097856) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407411962059) (lf 891800697082265632) (lf 131407411962059) (lf 131407411962059)) (lf 3342703)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 8264979100320919928860) (lf 12013887651) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 8265060189303468556360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927759) (lf 15570763924) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155085) (lf 109960223064116) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 1035937872303685672) (lf 26941055131661) (lf 26941055131661)) (node (lf 990904631520952460) (lf 1103473177566429196) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17181819070) (lf 882806692772347936) (lf 17181819070) (lf 17181819070))) (node (node (lf 14161191059) (lf 1053958868151468043) (lf 14161191059) (lf 14161191059)) (node (lf 97318457409680) (lf 981884780365135924) (lf 97318457409680) (lf 97318457409680)) (node (lf 2040033) (lf 16443572318) (lf 2040033) (lf 2040033)) (node (lf 3309861) (lf 7453367404769078444074) (lf 3309861) (lf 3309861))) (node (node (lf 121506572230797) (lf 136347495333912) (lf 121506572230797) (lf 121506572230797)) (node (lf 12684992669) (lf 9150539923744552026166) (lf 12684992669) (lf 12684992669)) (node (lf 128108474179749) (lf 6272586616372495335436) (lf 128108474179749) (lf 128108474179749)) (lf 3342667))) (node (node (node (lf 1089541) (lf 116557292929048) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 9150503880653881835548) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 8412724213885960978504) (lf 1646665) (lf 1646665)) (node (lf 974931) (lf 7453250300183650320406) (lf 974931) (lf 974931))) (node (node (lf 7527046286980775231620) (lf 918834384642424843) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511141) (lf 1117018059967332392) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198023) (lf 909811794976522266) (lf 13893198023) (lf 13893198023)) (node (lf 3482023) (lf 1044926384021225508) (lf 3482023) (lf 3482023))) (node (node (lf 30238650343447) (lf 1117015862219309152) (lf 30238650343447) (lf 30238650343447)) (node (lf 1387172460461703204) (lf 136347495432244) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 990912328639266970) (lf 7453160220494521352200) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326251) (lf 1044946176036126768) (lf 3326251) (lf 3326251))) (node (node (lf 2214846487) (lf 125351036977176) (lf 2214846487) (lf 2214846487)) (node (lf 12819292319) (lf 7822320309438543102010) (lf 12819292319) (lf 12819292319)) (node (lf 131407143526599) (lf 7453277316283856453644) (lf 131407143526599) (lf 131407143526599)) (lf 3440987))) (node (node (node (lf 13221798021) (lf 1116978478555529244) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981061849222) (lf 954857684640038952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 9150593979034708475980) (lf 1663051) (lf 1663051)) (node (lf 958549) (lf 828752501724708890) (lf 958549) (lf 958549))) (node (node (lf 1695883) (lf 109955995140107) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 900814488306450476) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 1103490771497566246) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 1044943976207532068) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 1008892084880637976) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 1026937269984591924) (lf 105015642742935) (lf 105015642742935)) (node (lf 1576312652513787934) (lf 828759097586614280) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3359031) (lf 909831584642318398) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 1008922871206674456) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 9150593969139103825978) (lf 15235326147) (lf 15235326147)) (node (lf 1117020816129425608) (lf 101165137297430) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539301))) (node (node (node (lf 79791760605864921497911300) (lf 128652189450280) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532267570048622602) (lf 1116992771199516712) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634004080183119200394) (lf 9150621011627589025888) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712016057) (lf 7453367395972985421850) (lf 16712016057) (lf 16712016057))) (node (node (lf 3288604689) (lf 954873081225707592) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 8265060173910305767468) (lf 16040452263) (lf 16040452263)) (node (lf 14295916741) (lf 134705745100848) (lf 14295916741) (lf 14295916741)) (node (lf 3244315) (lf 1071957877524906022) (lf 3244315) (lf 3244315))) (node (node (lf 8043618172539944263818) (lf 136347495235608) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1414164371814629402) (lf 954863182198341686) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772475619) (lf 675621317361451020) (lf 15772475619) (lf 15772475619)) (lf 3473729)) (node (node (lf 123156108132508) (lf 1008892084880736284) (lf 123156108132508) (lf 123156108132508)) (node (lf 117111478853827) (lf 1008922871206674496) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071986469458690250) (lf 792723704303190052) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 981870486714056732) (lf 55528894275619) (lf 55528894275619)) (node (lf 43435608825923) (lf 9150503904843137646664) (lf 43435608825923) (lf 43435608825923)) (node (lf 16040943847) (lf 909835986312708166) (lf 16040943847) (lf 16040943847))) (node (node (lf 81000834017446539126980612) (lf 119852807651339) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510458404) (lf 1026932871938015272) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1062970472097415308) (lf 1103490769752735756) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2105569) (lf 127555698163744) (lf 2105569) (lf 2105569))) (node (node (lf 12013756563) (lf 1026940568519524363) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 102258876825652) (lf 3691421747) (lf 3691421747)) (node (lf 136354475966664) (lf 7453115184498247565320) (lf 136354475966664) (lf 136354475966664)) (node (lf 3260711) (lf 882806693846089776) (lf 3260711) (lf 3260711))) (node (node (lf 103914654638221) (lf 1026920777309929496) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356244511) (lf 8634085132875273601078) (lf 35738356244511) (lf 35738356244511)) (node (lf 9003074083391570215076) (lf 828750301761896460) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178833))) (node (node (node (lf 2483134469) (lf 123154631229464) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 8412697168098940895260) (lf 1368103) (lf 1368103)) (node (lf 4899512329) (lf 8486529204579442917448) (lf 4899512329) (lf 4899512329)) (node (lf 679987) (lf 909828289865531414) (lf 679987) (lf 679987))) (node (node (lf 385035) (lf 1035927976698888203) (lf 385035) (lf 385035)) (node (lf 130304007577741) (lf 918828887084269612) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510207053) (lf 134702523744288) (lf 6510207053) (lf 6510207053)) (node (lf 3211529) (lf 1044928583044513828) (lf 3211529) (lf 3211529))) (node (node (lf 10256632915856606773254) (lf 1053968765970890854) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 1008916274136809524) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853197) (lf 7453178234893030866952) (lf 14832853197) (lf 14832853197)) (node (lf 3457325) (lf 891820490707484740) (lf 3457325) (lf 3457325))) (node (node (lf 4228112411) (lf 918844280247222296) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028256) (lf 8486403096093294919738) (lf 175926223028256) (lf 175926223028256)) (node (lf 1071984270166999238) (lf 127555697999884) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3162463))) (node (node (node (lf 188423) (lf 3489988619) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 1116987273641295912) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385855918090) (lf 9150566961834990714964) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007253) (lf 7453232287984164061210) (lf 2007253) (lf 2007253))) (node (node (lf 1433759) (lf 123154362794048) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 1008900880973955116) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 1103512761730449446) (lf 14698586323) (lf 14698586323)) (node (lf 3326223) (lf 828755801064947750) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897477251082) (lf 94560953106456) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 855785096552431766) (lf 1117012562409111604) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 15101304993) (lf 882806691161735176) (lf 15101304993) (lf 15101304993)) (node (lf 3440955) (lf 1044946177378304068) (lf 3440955) (lf 3440955))) (node (node (lf 53328528777241) (lf 1053962166686400536) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161633475) (lf 918844280247222336) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 720660612706992154) (lf 61030076604459) (lf 61030076604459)) (lf 3359083))) (node (node (node (lf 900799099506311300) (lf 900814488306286603) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102815948431523) (lf 1053944574500093992) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 1103458883646619656) (lf 1679437) (lf 1679437)) (node (lf 2105581) (lf 909811793433018394) (lf 2105581) (lf 2105581))) (node (node (lf 10805715085) (lf 1026930675532202056) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622125) (lf 8265096202707324796972) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832803989) (lf 111063023394890) (lf 14832803989) (lf 14832803989)) (node (lf 3375389) (lf 7453376409769309945894) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236557) (lf 918828887084204056) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 1116992771199598646) (lf 105016045559963) (lf 105016045559963)) (node (lf 15772442787) (lf 747678911399510028) (lf 15772442787) (lf 15772442787)) (lf 3195205)) (node (node (lf 1335331) (lf 774704902110019612) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 1008926169741606976) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071985919098699946) (lf 127554355888164) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p35284 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6fc04490f6a1f30cfc80c50f7821a0cfc82350f584f200440ad50f38072027a878c0d1063143be83a8730a1d7128c02e83cd21d543b602e90eb887a109a873d0e7018d43a602e843d0851439e36c907500ed1ab602e803b04061ab413c46df8dbe031a872c73110021b9409d50e38a02147a09dc05d029204ea870c0df0629437e2ef8460a1bb0e740f350db867a094a86cc6d5018d403e80782488e43091c39087c70dd204fa86bc3d10a02104a86ac05d04be00ec03950d386e20e8a81dd03b00f1414e0a480f104c20b5480cc05d20a61f1c39082470022001c80c505380ba1b143749052a1a301740a4813c8ed71fac3b55025818e40940f650cf819a037c18c50cd85260c42865c2b90635432608681bd01160dc419f815b215e412c37b5029802e031c81486a6a18f1f1c39a50bf837e022485f478190021e02862c20b0595430e0889084a1831134209478f8ede1e3a85fc3a302b61db43e386faa08b411406350bd809e0ac485dc20b046542e636b80c6a0570dc4063902b02b542de0808310a16b41dc0f350b380ba03a404d8075216341d436650af821a04e2139c37104e540160349004a15b022c13950ab85d60b1a854c30507891ad635a87268ebb20543ae50a78fd61cca852c67706d9428e3d3876f0da5428604d909f8e6a1f1c368509d81ce0c6284dc10105720c4284cc08f02020ae48355097900a1dd2356c735002e1f1c356509585d2094a335c66b102719ec40188151025424e3a887298ff21ca2805c0c7201601d2848c67706d1423e06680d9209940161749004a03b09d480e8730a11b183c2e0508ba0961cc2833c30d0779201640388048dbb1b7406347ab902a1eaa7dcc65906420ce2396c72d1f720c3a3adc20520ce403235dc3bd0d761d6a844c321066d421e07f90088e3303f438c50718cb241c2842c06703a60d340a35083820607ca838c32120e1420606390290e5d41fe406872ca0fb03f403d4fc380923f0a83dc2050b4a093a83cc8010e3941de387907590021b02839c05f0275411e02f9046a0e30cdc837cfe906ed41b640f875a80fb011c03e46cb901e1b2a7c2c6410cf63e143fe506b809e02c2834c08b00c2081482b906784ea419638d9063901e1cba830c06120ad417e0da817f018e0274822c6d5101a1b2238cc08f008a02c2358c045008e06ba357c78f018e1ac436f46a58e321c8435286af0d7a1e34822505d8db2031a822d04500ed416e06384270db241664008788a0af08141245055833207ca829c073000a04e2828c09b061e1b2c827c80f0e894136023807aa0934124063504b90021b92824c6db1f6a04e2823c0c70db21aae35586e5027d1d263578748a08b00242135043809e08ca804c08f03324022820c80d0dc1408602f9020a07f017c01d80f1029240f6039903b818e402e80586bca0731fac37c5015a02a1c6281bc1bd027140d617a835ca067203438c5031901e1bd23c2c80d0f0940be06386d90d561e24212502d818e40ae37a9029901e1b5a813c70b03d14096805870a82ef02440bb5023819a0c42810c10d203f031c36c901d8d561b9409d501b8222051a373c6e70fd61c7a80cc13900e6405e3709015901a1af211ec0930479404e3578720a023011403d47e1902a1f82807c721018e1abc36e423d85e20a3a11ac235003e08f20bdc09102f54036102824682f704640bd4743861e031c3a1900b901a1b52804c04d0161401e03482f5200b0824129500380ca0202800c501025d3ffe03482f5041209523fbc62d0d6f1adc3fb4ffd85d63e4a7fdc021006608ca408c8110cf53fe6081807a9fef02440bd4fe99fd21d6a7fac213042a193a7f9c0a5093d3fc633086689fdf05540c1474d902a1d327f6c2fb07791dc67d480348d771aec3b84feb83c60efa3abc771103e1d5a3a7c74f077e1ad635a87749fd3207c3a54fe786723eae33d8fab0e9d3f961df8fe38ee61ace35988130cf53f8618f824306811ffe3ff86408e071c0c3d6c8070f591ed63da881f0dfd1bbe08f864e8d731ae43774fdf8f523f7640f87b49fb71c0c7ecc8070e9d3f5e2a680a503e206b27eac21905e60a327e9c2f105153f46177828c9f9f1524303840909293f3634e86789f97007401884129f930834105838e9f8f0e2c1c7809304160bc41464fc580ca041403d4fc380ca114c0404fc1822a04a27c7c3d91f1d3efe04a84b707b211f27dec11102513eee094802f04713ee640687429f6f0e4c1c7407d80ca040c03e4fb58fd61b9a7d9c4350b5a193a7d8c0d701ba00d27d7c6550b163eb633d87d11f57201c40b4fa9841a083c3274fa78cee147a7d2c1031f47072c0f94fa18a8a126a7cfc1031f3b019403d4f9b82060194227807c8f7f20343df41fd822204aa0fbc1fd019a07da7cccae507262eca7cbc31901be07e27cac06508a201fa7c9c10706313e4626a8785101a1e7a7c7c095096e11d27c6c67b077a204c40a87729f1715341cb86909f13153434845278a4e3e1e33d87b51f0b207c4084f8385e60a3a7c0c21105153dfe22c85e49efb194c335858710061f3e40a87ce9ef70a7c7bcc67b0e7e1fe440c4f778a8a1a427bac4590a5519be329866e8cdb194c331866c89c7138427180349ee70c941ce83749ee30844177825a9edf0c2414f4f6d84860992334c6530cd13dae26584d118ad) (ReplayFast.packedGroup 6 0x3fc885912ea0fb434c355474581fe07ca03dc6ab00ce01ec0d487451c1d3fe603381cb028d06a60888e0e80f71aac16b911b00f639940448ff91d1a03dc1dd907d1b6205fc040d08f0101069e0d4868f034d423e01b80491d7a097414d90508e8b423c0a3408180c236c47468e6501ee417a03dc06105ae019c04582051ff241f403d8d9b1caa03b414b81b904ea1cbc40786d70e8a031c8a0825d1cb23a0402480812293112c2528e7aa28703b414b817f228901ee16b82052292019c8a1825d028e0334847807b009237f28a4c10b022244bc8a3cdf102fe36328a1c2d7011608141b882790e5e203c3b381bf22860a5c89d8da0a2870b5c045837104f21cbc40787452282368407691452286011c6f8514581160dc413c87350f8e1b4489780050135450616b9140a28705f47de8df0a28303dc1dd830e9ff3019c0e58ff8a27f09d439a87c70da2442c04d5137852e0a546d2512f811606fc1b8912f02b5446e16b8ee11cbe022c0df837121a63a2407b907d1b5a0a5c0bf82770e6a1f1c36886fb223543d604587110e1a1fac40787330dea43d283ec04500ce41f2827d04f0e5d434e03381cb028e044470250a1a14209da355c6ab21a63be47958e751e26391403082d5011206f4102912d1d4603dc3728dc3052e05fc13a872f0e6a203c3e386d70da2031c04d803700823d4c0328081088a12947aa512d840a04340de808905aa018488c8dc301da0a5c13a872f101e1b5c063912d226b4454766512d85aa0224102829704ea1cc440086a900c2097401f9069002e108c70c8f551eb2112c03e50d3a1a639ac7728f0b1c7602240df8371021a01841708205067e44d2869c2d70dca402403090d31cca38dc6d881bf021a0cfc07687211d7a012488a8e8d20bf02240328081089e112478b8f19090e0104252905e8e430184100825d0e41434e86983631c7d446e04d800502b5434e102808b05ae070c19f900d21a6366c72a8297077609d4896872ea1a70cfc0e1820501160b5c1b882790e5e203c3b390d3077642be1b18e9aa01b0cfc102808b00c20b5c80e8d9b052e09d439888010e3a403412e8f9f0092396280ec33f03860814045806105ae0dc489b500985ae01947708e5f1c6a36b404581bf06e2043414b82770e6a1f1c37d815b02fe3a24702810320991d6e0df8061067e42ba372c04501fa3e72355c6ab0dca3be47958e751e2635a4722806105aa022410281bd201205247518e1901fe1d6a804c10d037a03cc102808904c20b540308e192012446c751500981fe4024149901c8dc304340de86bd101a1b8409d5131898607a288dd11b098b09d4398872f1002203c36086d7098a01e288dc14901e60b54030906b1ead4396019803104763f3c098506ba236157436a880d0e160c240f6475ba0120a4c7ab82750e5e203c36b911a8df3022489846e58d561b947728ee11aa2397c71a808b06e206fc08686f902b61d6c7448e0521ca013404582d704f209dc0ff8203052608cc75a475b82fa022c16b80ff0eb6410e045808f04f209dc101829320d63ad237cc37101160b5c37c87eb0e6609e413b81ff04060a4c8218eb4a27b04340df805d06e20b5c374c13f0dd21db41d446e58d56018417086e5067e38b471d8e37011206fc1b8820504f21cbc40786d72236393289dc3bb074944e60cc8ddaa267013409446e585c201843728d3f1cd639947168261011608140e19053201a395438e88011bca1cc4843829304e91b96170806101121b941b8820504f21cc4400871d201a0d8c89346e5837e023c7858e371aaa414c74680ff1c12066402690870166182c0fb855f092a140409946aba2661aac3728ee51dc2354472f8dad05ae022c1b881bf052e09dc3adc72f101e1b5c3ad8f00a2570b5c1d2475b80ba0b5c88d46e5867e44ac71646aba2661d6c8998089037e1b947728ee11aa238d46d682d706e2017408682970d5609da372c1bf0112018417086e51e1638ec1b88205226f043489ac2790d571aac39846e585c201840df8089226a0dc410282790e622004372871d201a098469b810d027d44d671b8d5501e63c6c17084a721ed44ce77c8f2b1cea3c4c6b48e451b86018416a8089040a098407981bd00720a5c894d12904e91d6e72f8d3f1cd6366c732806105c2098404382970eb544c60b0912fa14e09e2896c80f0ece0e9a853d0a70df144ae0df808900c20b8419f8e3b1a6e38dc6ca826101e60dc4102803904f244a6398872f1002203c36086d700ee131626280c68edb1f1c3b647698e3a20043b451279e4609846b147978ede1e5a7e2c0491f891bce40686f2a24b0b34891c10106313df61128f7ca243072c072511f841208e236dc0c70db61fac3e28552a103420413c4f8381263e0a88ec065009201fa88dc0fb094e031a88cc0451f3d445e36d80c6a22b01247cf511382fa056a864c06121914446822809e9ff3051c00e8ff8a1b70bb418c46d980ba031c02e86d910021b9486d8138a21f0f348174789818e1b64400878921d144363c286bc8d5f017404686af21d5442e0be81f2a21304340de9046a20f0b6c80651058f0e1e4e4078792a207024c17380e488f3025423c510180ba031c36a880d0d7a01dc003900ea1ff041c0fa50fd818e1b5436c880d10021af43c480750012109223ec09508f943ee21f84d4a1ef)) (q (ReplayFast.packedGroup 6 0xdc40df810d04f241363989009a09604fa772c20505aa3f5438d906304f209d41b88293210e379213bc07b067a397c77c8ee11dca0dc416e81bf209a36b4702829701da09dc3988733218e41d4825876b0da2406c1dd8e892012354401c87ff013605f48348e3502223f4475a826320d7132c03b5069821a04fa804cdad01da3b8414b8e5f201244547d28eb502fa080c827504d9cbe3be40df8ee105ba0dc4772807b067a023c3728d51227a38d403390691d120eec1d187671c0a418c026811104f209dc0ff801104060a4c01a90bf1d6a05f482680b6a0d3397c89e8e3503961d14829c1991c091b6603486d8a0a303ec83546e9838e1ba21d2c2d30749413e16e9144a09b0084872503f810e414281bc0872221403e030900e9f6701ac7d946ad81161ab2357c4ab0d5d1a9603186a4a02306dc81f4fbb85ba44ba139c08b04e53e5e07a90fa903f023486f481d85c243da40dc06320f5206604390b2902b014c7dd480f820e3e5a406c105202104ee0db813a900f06dc8294801894a43b23ffc08721e51fe616d90688fdf014c11947ed80a604ca03bc05d00ed01ce02e807280eb017403a407980ba01e22c4c6550b11056e044815a848f0184123409f810e027a13ac08b04e90576044815c82c302240b0442780c6109a04dc08701351176046845c884b018c212442b80c610aa214c0630851057e044815e84970184125424f80c2093a124c06104910936030824c827f017c09f413d80be04f209cc05f0271116e046845a88bf023422f409d810e0272050c08701410ce632c83388677196419d44f58cae13d2279c65709e50cde32c833684f3022c13c4461811a1182278c65709e109de04582768b1719542c545858caa16122c3c6550b0d1fae033904c8fb7201c3ff47d1900e1f6a3acc8070eb11c9e40387268f97201c3e8473b902a1cea380c8150e01005e40080168f23203486c46a3901a1a8a3bec80d0f211dee3be877a8ecb1df43b247558efa1d523a0c77d0e811cae3be872a8e131df438446f18efa1bc23ddc7cb0f751ec63e587b08f3b1f2c3ce47078f961c1a3f2c7f90fc91f763fc87dc8f371fe43cd47d38ff21f4a320c81f0c811f7e40f87de8fb3207c3ec476f8ede1fba3e4c76f0f911e9e3b787a68f071dbc3c147c78f8e1fb238bc7c70e2d1f163f587c48e231fac38846a7901e1a9a3bfc80f0efd1c5640787148cf7207433d4817903619ea3fec8190cf51aa640b867a8c831ff432040178d52005a353c6a7002d1a8e35180168e6b03c402e8734a0370dc40df82dd07453f5603091069fa7043402f90369fa3014c0944fcd80d242527e0c65921113e6e0e690829f03024c7ea4f7181263f42397c0931fa51cb632d8fcc8daf014c7e04475812a11d205bc08f016d02d604780b48b3719742cd425380d2094a23bc09508ed11ee04a847a84b701a412d425780d2095a12ac06904a9096603482588523024c148428b81260a2a146c09305190a3e049828e8d83024c7c0443580d610d20a3c067028d020e03280828167023c05940b1811e02c22ccc65d0b31168632e85a08b3b19742ce459f8cba167a281c65f0a0501fe032807e8cf3196c33c4175812205d20b9c09102e505e604881788d57012c7cd442380d23dc2063c69f0d2101ee355807b1df23cac0d48ea31cea06d47898089018e38621d2c72d04e9031e07b8d071eae031c149829520fa3b32063c20505aa018413a872f101e1b5c06384b10a123d520d4cf351c3101ee355807b074a108c7358d5b19e63b947858db705c2081407481a91ff23a4c0bf91451c1e0a4c14c907d1d85108e16b84230d82397c69f8d9b1cca39541308087052e081413a904f22811b0616b808920361b046aa8ce51b623a34079826100720eec0bf90511c120a4c14d8ebd20fb014c0888067028e034c2848507025e3ea4280823b006a15cc1f14735a16a01ca360c061037e022416b8371040a09e4398872f0e6a200440787c70d821b5c368905701e6031c13080f300c2022483e8039052e01dc25e90f2a0fb373425885091b91415e16b8d452286347a80dc08905ae3b846a88e891b5a0dc4079817f00720a5c850442388463c3c8488f1c8e3b0a4c11944239e6a379479a81cb00ce38140a382d701160dc410282790e5e203c36b873110021c7436086a900c206fc018810b1a5e03cc13080c720ae168c2508d8d0072005c03b8423086e10d470f4f3583963cbe033901a874b01ec35583a51cd6356c7728f0b011206fc1b8805d05c2081413c872f101e1b5c36a8e9301e2031c79a84b10a123cba36ac0670396051c085908e874b01ec35583a51cca3b846aa8089037e018413086d51c113aa62be80348dab044402682d70daa00f48008f168dab03cc2848f191e3612c406386d5101a1af421e80768e7f1d4437ac7f90e7d0e9603d86ab20fa0e9403086f51a7e39546f28e7f02220eec0dc80f301160b5c899817d1d52031c36a880d0e16410e2ae81ea9d5312c42848e7a8deb0814030808b05ae06fc1b882790e5e203c36b87670dea03cc063904307763ab425885091d51410e0df912a8deb06fc16b913b1a890e9604582d700ce397c74481bf06e20eec7028111028e03341d2880f0dea1cbc13c90430022444a1d2c767074941f6355907d040a072c16b8067028e042c0888de5211f) (ReplayFast.packedGroup 6 0x38ec03d81cd01fe1c8482a8e149c4b3ea411d4cada02a3f52390c0ff039a03cc03082d3011607ec0f985470332067c3908743009e32b270ed07500ed32b607f8cad1bb61584348912b08fe32b42ad81bd0ac2389434884a709261e4470e879f1f2d450e0de90b90ff3129c7124721839a03fc0fd820505a61fe435e903320fe091c13c833d06de1c823fcc1cd01fe07cc0cc80f31bfa0a5401d87f900ee168c3158437087e10f47148e1d1c3e44f625d913b87a210d289ac0f305a60a54806512d8cb60d9a857d0af052a37f2857c0f305a640346fe507d9c760814169807b20fa44b46d08297215d44b689680ed1a3e36f410282d3222a44dc13a8731225f41e4897512d840a0b4c89a8d1f052e44b289ac103040a0b4c88a8f9b226e05f413a90c70da23e7401b80470136363283ed07d21f5383e7078730a2670ee417c8694a0fb01ec0e686e520f91d0e1a68742a25f40fc123512d84ea1cc483c8247067a0d8c6b1512b858602d288dc3c9084d444e30282c6a15f09d43989079048e0cf4857511183a63cba885c1bd021a41ca883c33d048d0b2625d80e4858b0b2434682c4a1f71b946a250f78466083c2fe50f387a2110c20b50ef8f3e1352876c4a71add43963018690a1bf12c436e50d982623f3c05b50d38b2e105a40ac8150dae04a42c790bf822e193a85ac33d21670dbc1dc50a18b2e08d284fd0410275422621b843d1e063bfc841c5010b2e415e1e88416a09f01340998129016e00bc7e7823aa07f0cf41b1501d8d3a0d9a806c203007609d487780729fa3251c4ba895f072e3cae30282ca9e3700fc1018f138136427c13a4ee5869a0d8a71dcef1214a3c0a1d2cfe50749356e3bd83be99cb0f5c1ea864e9377013c16184930169261602782c3016a180c4c28309137523ae0e087908fdb01cc80b8fd28e87421408d838f0e430ee417c82778d3e1a52040d04120e501ee03d833d04ee02047958e6b1e160b741b881bf040a1c7613c87330ed60ea225ec0530dae3ef41b043a782060c2e0238f9c81030e9c13b807b061612f47898f0f1b623a341dd8e6502fe1c7475e80ed19ca0b5419e80811aaa098401c8807207e38dc704829300ce0d240888053025e13e47d4864f11d608ea040cdb11d1a0eec732817f01da022416a80808e3b0b5412e80ed007e0a6c81f44bd861609dc16a83a700f60cf410284bd0e661dac38e90831ce91c7613b807b067a081416a83a7097a1cc483c824704c2097486386d10e661dac18587430e423a6c38e8f3a8e87415c6b447218e4203b414b87431d463b347ac817f0092026c801804108a23d4a3a1c0ed052e406c82783bb02fa451c7578e83008e20541b685cf20051c866d08dc30e3b0eec80d44bd84ea1d0c14b8d9a861709dc18584bd04ba098475e91151aa912f603d8277061639941d38db10e3a3c4c19e87211aaa00e407681bf01120b540308d5b0e36404c36586c50dba01dc71d8ebd0fda12f404e4e3b807203b480986c500ee1c6c365829b09961ffa6adc03901da06fc04482d500c20cf412381ff04023af43f68e09211e42e436590b3013523ae2b9857111d600d23f6c17d1d263822390c721222a3af2390c0ed05aa00fc100829b048e1c6c365809b02fa3e9238ecf13037e0cf41af8e37021a1c846aa8261067a06fc08682d50e3a1c7c126471d867a0b540df810d0e4235547048d5b04023af402981ff0e3a00e407687ed02fa026c85086cc8fdb07dc28787ec9ab7091c38fc71f1f6a04fa390c2d5222a1c8475e430b84ee0b541d3807b067a08146ad830b1b360a5c13a873120f2091c12e82611cb2445469f430b840a0b543a187310e6641e43b5824704ba098418591351ad10c2e130825d040a406c182830b1c76347c6a5904f02fa34bc749c1111fa138ee7d28f9f02fa01248278da49ab709dc10282d5074e01ec19e8d5b1cea366c7168297201a09d469f873104c2383e83c8fd49ab7081416a87430e62412c83c824704c2356c6b4912d1c89356e130825d037e356c8348d369ab7445480e8e308e8709e413a8371052e370a1d3c27700f60cf437283a71e5639ac7858cf31ab60b741b8820504f21cc48259079048e097c7918ec31e6e013c3a18e931c1e1d9c71d8111025e04a41b6854b034619cc3488595058608d23b3c1491fa51d0e19e8f2b1cd61d0c0e587451c1d1d0e0df8f0b06e20b7410282790e62412c8348e3a874f1b9413b807b0ece39947898d55011206fc7728e8d1c120cf44038e37009a3c4c1dd80f304c2339416a808f00c23c3c78d83a7048e07fc1008ebd21123c64258874321670a4c3f743a787761c7c3b583a69dcb3b940e587451c11428683a8077086e168c78e90958cee1762847c4a71e351d160cc87449dcb38240cc9133065e0d823b3c27705aa1b94030807b067a022c1028ee50ece35a473a8ea304c203cc40381b51faa391470c871b2026418c36e8275052a3b340268d07011e3d5c2588f551e7642260888067069204bc27c864f1f520f7401a4767840a0b5419e908904c2351469f83bb06e2406c13c90630ecd422610282d5067a3f5438d871f20c61dac13c8371210739541dd81b9074d3b9610282d5067a3b946b482611faa1c6c8318275052641ee8438e189dcb0cf483d81cb1dca098483ec745033234ba83dc20505aa3b941308d3f1a6e))) (q (q (ReplayFast.packedGroup 6 0x1c848288f4a85830b0479b473585323c6a370c03901d23c4a160c2c100f638ec03082d51d7a03dc3708e651b36022c102829704ea1cc483190751bca430c71681b721721cd469f82610072052403947359bca011c80191491d011b8676d86e11b621cd40a4901c8e6b00e40bf8ce304c206d407b873500e61af4379867b0eca38248618e37021a201c7b9815a902b0c841ba46e185aa081437080391e311b8607b82611b1a430c6ca810d0dc200f46e38149226a36940298ca11b9e20542cb817d046a0a4c7e846e182921b840394edb81ee0b540308edb1b623554704804720bd3fa67e08fe906e941c6243809c9db741c410281b5011203dc16a80611db6347c14b827520d7418c87690b89db700dc07b82d520d60a5c0bf8f1b0082400c76d8fc3089e3d7a76dc4531db541c610282d51e3241c468f507d889e400a838c2d5040a3c646c6804720d7400c2298dcea09f36548618d8c9f4311448014f9ba18634ba78cc0f702fe3c5e14b8f129d7b38ec16a82c100f63af47328d9b1caa081414b80ed04ea1cc486390750da23c5c69f826122a53c5e88a8f9b1cb205f478d4ebd9c760b5403082c100f633046d88e8d01da3af46aa8261203a02240de8e091b6200e484787910d7a01dc21b843f087a3c5c78e8f1900aa0f442808fa70826105c3038fa0a03b3b9471b4ebd81da0b5488a8f9b1d7a05f4100829b04ba00fc04d912f0d990b061608f37a14a3cda724c033047129fe19b8a6f8e9a1dcc1de47459f5208e22cac597098b19dc2ed42c18dca01ec1608ee11aaa018416a826101e638242628e8d218638dc73281bd009a022484781490f22404435e8ebd00e601e401e8437087a3c5c78e90831e3113160e68744898303fc0e681fb03e6067c3a143a58b461762160ce3b0dca0b0413090a51ae10b0616080ff01ce38ec10280610dca01ec1cd83a5098234fc6f2804d218638b40a481b7226a131472c8e8105261fbc11a802f041a083c2ca90d90bfa068c7e38a6f20e229fa661d06d1021130616080ff074a38ec03d84c11985389e8a586bc8dc3427c35e44c1836a039c102806105a6130402690c30dc2052465a907d1c62389c149901d1c9200f421f80771c9e1af433b90332077441c1b4501d8a0204bc0178117022a08ec2c8864e9c4f081416982750e6241e472782470cee0cf41b246e18982430c02680e7226a1c841498e27014a1b844ba82350c0243da370d1351c621b840398079007a10dc21e8ed121ae3b5276cc3d10825389e14981b500c20b4c0459051209e3b62260c1b501ce0184169808b098205246ed85091c3e129421e89858f221b7c35e878f203913060da80e7040a0184169808b215e13141498985128e02944b484c103d212fc264903a8983039c03082d301161c2c2608790930b013c0be80b71c4e25d430185fd0afe163c11b43a5874a3952390c1b501ee081403084c4858338ec102806105a6022c37282c104c234fc66081b50e410b0671d820500c21b9403d906b01ee0b0469f8de5009a430c7168149036e44d42628e59052602d44c28974858341ac71d807b19864294160507d85a6022c14a803b22511316169808b0989407603b80090849261630190f6858303dc1698e272186344c7278149100e44d419e8edb0582068c0d2898500e6407401e869113763d7a4c2c20505a61af48198247067a0d9c80e89850cb61a42835c07b074a39540e687451bc9409e3c890269987330471d807b1986033c06680fd20d53f267e48232a0d703dc0da820500c20b4c04590ed20131b7480990c721693e7e0be8130998738ec6608cc31f3e03dc0da90088583013410280b105820a4c19e8e0f04e94026647804d040a0184169808b21da1b7480990c7048e09d419e8293052a02c405a8d4b034606948534f9f809a3e72757c34d07713a9e87b897499871b9469745518aa235ba660ce3b040a0b4c03d83a504ba09846608f9f198636846a28e831d5e0a5c076804904ea431c3688df1102a400c0be8451013601047534f9f84c2097410282d31f3e0e9c893906b21860d8c13a8d37067a1cc40de810d20113e7e169906b04ea431c36880fb1a5e3e7c88a8f9b006e45146d2506b852e44dc88a8d1e9983098487d8261040a0184169808b039a03fc66086e503e607ec0cf87431a6e06f4390c0fb1ade129c36e90c70e41330688c91268e430c1c13a43a59c760814045807b073641f4079872120d633046d08297074941ae390907d1c7601ec89f80cf01e6081416991551b7a0a5c01c82750e62431c83a86d120d545568ab81cd01e60b4c861914b0d921af48aa81cd040a01840458d95037a45641b783b9067a3f548098dcd0db94566045827920c642e46e6c4a71b99455e0e682d32296363435e86c901e6455614b9153807241ae83587fea2a301cc01c8dbca2970814819907f216b091c85a8278a27f1c8483e8e3b00f6452c0e680f3040a0b4c89f8dbd039a018404590c303f636542ad81bd1b9a129c8a7d117229b1f142ab514b80f60734390907d1c7608146c6913f81e60b4c0458297007244fa8a2c17d01351c8671d807b0e4237c474d90c31c5e06f4086914521223aba86fd01321bd451619e871f1fa9429e80e86910c0e08d2161c15b214e09e2160c04f209e02cc09982c30582152480e8690a257129c7564721a0fa) (ReplayFast.packedGroup 6 0x6a60a9810f00f63abc1a181bf17aa371c6e1803900e61af48198fd5067a06a26e3c1bf17aa0b6c6e8907a868701ec08781531d5e0b6c102808b00c20d0c210827906e2370c01c80730d7a1afc36190330f221b2c3888fd5067a386479a8ea302fe427a210c2db01160184398906320ea41e485c807300f24184250803d007210dc21085a31b8e44ec6e4434380f6043c0a98eaf1da20b6c6e8813505f6386402680b512ca0d0c76687ef12ea083c781c6030bf90d0e16d820521aa1af4819907f1faa418413c866506e60d0c76ac75707793b4616d8205011601841b88f3704f205f43989063213241d483c90b921aa01cc03c9061094200f421b84210b463b4489d8ed49d5f0b6c1028f031c8a0dc479b827902fa1cc483a90d500e638c401c8eae9e070b6c0ad9019067e40fc79d4eafa13236526e8c293057240347664153821e01ec0a98dd11d5e34fa770c6210d293abe0828e3a9c6f04141854dd19c7603340828101020e347c6a2817f1ba234dc7cd8d629ba306d417582db040a022c030810d05860dbc1dc833d1fa63ed487691168e8707ec0f983950e85057e0af90b899b315c42cc47eb83a60bac75746f3836a06f471744bf85b6081404580612011057e1889063052609d20a9c10f05b60814045806100f6054c0828101020e34fc6b48d451a3e2f541b8817f21ea0b0c13c8f1903d2001483186c9217212fc04e4153821e01ec0a98e751a7e057c71687eb1bc9057e19f82c11b36057c72a81b90de60b6c102829904ea2066398904b02791bce7e28e5882bf0e9c6f24153821e0b6c102808b00c201ec0a986f317aa20640af82db0e6a33647e28ecc99b30b6c39a90c919b21fac7e28dfc99b33f147184819812e0b6c102817f228e3514751837104f21cc4825875b0fd638ba379c2db040a15443798d6906e206fc86482791a5e34dc3998f350ed61cde19e83a88de70b6c39a86f28e330bb418a46f39f8a0e9c6fe455185b608140be85511ad20dc413c873120961d6c7d18d368aa315441d38e188aa30b6c102837104f21cc4825875b1f4a0e9c6ed4153821e0b6c102808b00c2054c38c8bd50de6057e6b48d4506e243d413c81e90e66418c81c90b90aa2057a379c10f1c6e1bca38cc153021e1c646b48d1f219234dc69781cb20a91c660a9810f22321bce6e190c91b2a1fac6c64153821e0b6c102808b00c2054c5ea86f31ad20dc483582788de70b6c10286e50e6e370a0a9c15302fa043c16d8205011601843798d691a3e0dc40df808f04f21cc4831904b21721d6c2508d3700ce4482379c10f05b6081488c8dc306e209e4398904b0eb63e946ca415b837e06f4722415382fa043c03d82ed04d6054c6b48d1f06e21bcc15e82bf071a420a0a9c2ed05b60814030815317aa0bb40be82db040a022c030871905260af415f8275071a17ec83190b902b620625eac1bf036a3a8a40cc4a91eb60dc42638bd48e6f451c1b887eb04f23654398904b0eb51bce0be871901620134697426b81be07ca0adc55b05da1c640228293057e01fc0598275086e11fc2a28737092a1e9c22284d5095212947b341538116370c6e88371037e12a4840410f80f6336472f8ee11d7a35440a98dad007203a482982eb20be423c74481b521120b7c782831901a23c0c03a88190d7a1b0c13586f30e22056c0af81e9021e15742934f03886e10fc21e8f031dfa3bfc1e885b10869422603d8e5f1dc23af46a881531b5a414c8478e89036a417c074803900ba022439a8eb5211201d435e86bf0d861e443658711213f027425f81e8a11303a401c805d086e10fc21e8f031dfa3bfc02b859707a2422420a86c908fe0272847c07b1ffa414a844c089203a1e4282fc17d02fe3a2408381cd03e5414e75e8d5102a636b407480391dc2397c77c82dd20a61cd478c8eb50d7a01d47028053087e422477e50539cbe054c6d6807b02fa05fc7448f1b820e1ab60f9841f81be3e4a0a9c07b020238ec0a98ee11cbe3be478d8e5f1dc2107c7448ef905ba054c75e8d5101e20dc40da90f503d23c6435e807b0202022403a86ad21963ad2356c05d040609e483184c32171107e829905e82a701ec0808e3b00f604040be8e5f20be3a24702804d01620afc15e829301663af46a880f1036a426475a8f0300763b84101805d01123be41c682dd06e209cc398906320ea42e403a841f0216054c09589a70a9214d220fc43709423b8435683c7083e3bfc21a85b1210717ec4d5505f9d7a354403d8ee11cbe03d482f8ffd1df1417e84c8eb50406022416e8371037e09e4831805d217240762538f009fa315243484f379e321af40398f1b800a001c7dd4f1986e20b74379907f1db6004413c4f1385d6426a76dc371037e056a75ece5f00f638dc76d8e891b5a03ac0bf81051dc23af416e87351f8a3ad276dc3a71c093af677c8e3b85d60c6271bc2c100f538262bb85fc9b9f0f2421242c180ca203203dc2c11e460b0403d8f0e9983339420b4ca186a6193a390c5710bf901ee1608e711c76081416a807b052e09d486380ed011601841608cc1036a05fc78c86dd0dc200dc0208d631e8212947a38445200501ee1608e71058236f466081b501ee022c71d82d500c20b0403d86e51ac6098439081491c2a38fc0e98111028e0cf42848f4b1faa437c7a3472184c206d404582d500c2)) (q (ReplayFast.packedGroup 6 0x3d5c15f81c1016a1e4423f84930f3e3e5c7a9480d837e371c0a942c3835201ec6a5880d1a8a34bc1618d3e9adf152c34842c39ac635bc6b482eb05b606d4102808b218634dc0868e3b019a040468f817f05860dbc1dc833d21da411a6b7c1b5040a01846b7480d80f606a471b8de505b63f14032880d228e12f26a5c07b020e06a416d820500c238141d38d3f191e383c0f981fb02fa06640ce819b1a3e1cd46a58d631c7f041c1b686a10d220aec18d4e0580f606a416d8e051a5d38d6253815e9c1f06cc0e68d691adf383c6b74e059f8a446478d817d097935466e187351d9912f66fe87351b1906a6087807b1cbe3af46a8805d097a3a2407881491de2381471a90c31df23c040d484b10a123bfa718c3dd07b6193a0d4ce89036a054c00882031aaa3ad40be9099035112f675e8d5101ea12f47784dad8f1e109225ecebd1aa201ec72f805d1c0a38c46d680391ffa38c46d68cdb1df238fc75a805306c612f40be8f190d92026c04e8293090e1fbc77e802f1f5213ec0974e3f837e080c80e81529c63041c84381991b2a0ae40f98ef91d6a3c040d982031c1f129c0a94d5581160b74815415381160b741b89080821f054c0878e0f01ea3552707c10f02a601ec7078e8d01d60b046d84e0f82a6043c88c80ef1b61043e0a980f5021d1b5610283710daa09e419e8e0e821f054c03d810f1a7e0b042a8c0ef1b35043e0a9807b0aa2043a714c12f0a9606b26cac1cd20a91d6e07c80ef1b411ab60d7839706211546175909c821f054c03d8551021e1ab471b8d1f01d63512356c10f02a601ec16080f91a89043e2a8807b021e054c05d80e70d5a38dc0778d1e8d5b025c0cc875a8aa3054c03d8d2f0aa20b046f880eb1b191546087807b02a6039c2a88d2f1b2a446435681cb03f6151c713c1af072e0c6a6cac0bb1c4e44640778dc321923652356c0e70d5915462a89147058234ba3adc2051f46389c88c8dc30eb63652713c2051ad234dc3adc3710eb6422c13c4dd18a02105a0a9c1531e1e054c6e6d0a51e39369610090d5202a091a368c44900fd0e86082815b88a6020a0a9c10f00f6081416d815302b60bac1d086d11b3600e46d2825f1cb23a046e88e709b4b00e403986bd040a0b6c83f827505260bac811914a8da30e8417586d104be426c72c46d187420404175909b1cb20bac16d90cd20190e861758dcd036a0e847c98e9a874337340da81bd0da2097c1d082eb05b608143a18da1035236923a1cdcd037a06cc0838e290e861faa1d0ce3107411b467138e3f1b9a06cc17582db0da1389e71f8dcd074206cc17582db1c4e435271fcdcd037a06d40d982eb05b6452c35e90d500e600e48278e3185d6426c71884c11d05373616d820500c210846e64e2f888610d26e6cdcd05d6022c6e4c6dd218e37226e6ce3b05d63734717817f1b4b36943704e2f820e44aa40cc4a70f211b468a586bd22a1165603381d301c91086175912287433c4c763415b82a6043c16d820500f6056c73a83a1084206e472a81070da2366c01c90d500ea396474085951ce110860a9815b00f6043c1d08d9b007239d416d82050842097c72c8e811ce220640678dd18b2a01d435e907f1b9309d46d2c2930625165621b843f0b2a39da4d5c5970bb52066210825f1cb2366c16d82051bca372402982db040a3a4c716833f103209d414987ef005e04a2368c6bd20fe1b4413a44219b3600e416d8205084201cc13c86bd20663f541ce8964874339d408089ab1b4a06e472a83a10d7a435472c9099033237921d0c2db040a40cc83f8fd5074209e24d5c1011cea26ac72a8da505b608146e88e2f0d7a1b0c819907f0e223f5486e82789c5f040486a80731cb200dc01e82b91cee26ec7534dd182020b6c0be90991cb21b4480649ab820226ac6d2c25f219639624d5c1011cea0b6c87c8e2d039607ec15bc69f0d31056e0a9810f00f6056c0808107056e370c751817f09863d4c10282db0dc20a4c39a8ecd21423d62261c039087e121c03a82bda162027215bcbd505b60814045806106e209e4398873320c6108483a904b20721c4485c825f0eb606a476d800500ea0af46e884c3056e44c474d44c3a26238ba15ed1311be106a68a38da51b2a05fc717415b82a6043c16d820500f606a412f82bd037e2f540ad8ecd1f46432c0be89ab1b850af60a9810f0352097c16d820500f60af42618ecd1e76370c70c8363097a37260be89ab8dc21b46149831a898701ec08781530352097c15e82db040a022c030837104f21cc43999063218e41d482590390e2242e4368875b1b92393c2618da51db6001403a8dd1056e36f471f8e9a856f014c0888e93025e0d8c2a58349035a0e4434682b721ee26aa6d2c17d1d2636940bf8e8289873654717803902fe07a426180749c9f451c76d800500ea36346f88e3f813a13240f44dc9821e0b6c102837104f21cc4825875b0e661dac03d81530352097c15e8dc91c521cde39b8f349c53393c8528e3e9b93376c0e58dfd1f4607ec2a38343835e0adc18d42bd857a432c76642bd85b60814045806106e209e4398873320c641d482590390e2242e43ad83431b920af476d800500ea432c6e8d1311d050af60be90991bfa013405882bf057a0e344d5831905da17ea6e4c0670942023c0e580e505da3e8c0cc8dc7895238a21a1d0cb1c61) (q (ReplayFast.packedGroup 6 0x18144444873810e022c6b486911a9621cc4444d4b8112022c1c98d4a9b9320943dc86f5010e022c439c2a3060e21ca6b1c08d01161792682c3930d21242e84b83be83df07c40f780e492030c2415147618dea1d82412c651125a358c6e48921104a242c328892d0996145448048258d2a2094298846b08c618a464cc2f90d31209634c869505f2209423584630c512096328892d0d2a183c26b8c99122a2094042808d011614d46fe893d0bca1f8c3f287ad09e20f9468284949bfb1a640e8869505f2191430186210d2203941bf810f03e2158a6edc7e50ff9326626f85330a62197c044808701161a6434a839b03a20be425c86290bde17a42f9864f0d220e0c08f88cf02e60de40ca8765193219ea6e4c651125a0224046880d0a1e24526b1c089011a14ec2a18921101a24526a8c39b077d341e14185f891530dec46746519a0e35446b1892111ce372446788a90d2219143288cb517aa21546e6c16b0a6532d6384867a9153021c0458cb507261c1444488a90dea0a9411088729b933724044808b1152371e408832120da0dea6b1cd6310aa02240468dc70a561eec40b8dc98cb222a26e3c6310cf61c245ea88e69ac735446838089011a371c406852b122a18c432f86990d220e6c6618d629b8f022404587bd1fba1d9440886330ca20dec3488395119d365614183889ad3194440b4d638112022c1ca8379119d35466a88d6310a935464738089011a2f5437f87091fba3544490852b0c6219ea6b1c54d19713546266853f1215352e46788a91a8b0c841bd4d3784160a32683cd07099a242c3018607127a24e468fc08d0116206a683c7e51972341630389390caa1ff267fc8050fc532e6266890a97ab02240438bd4996b0224043839510aa2f560f08184903715a42f3480d89b214aa3fcc08f01fe03923edc01d04651d6e29f85368e87014c11c47378d961e1a39ac4270e67443403b43a385ae0eec1d147218cba08e238ec5770bed1bce01e843b084e1ba688680748dab011405946ad82323fe22d3c4e50a6115460e7811902e51306305849c897b04140258f948927141c298434383860cfc09c431789ca14ec29842c3822607240c58172858303bc0208487013d06a63008720821f05cc0bb81210a6101ee03d810e82bf1af403b410f9b9a3c3a05cc6750d2101ee08780f50172043c03d80f9058102e608780b9062e02e43728d628173043c05c81a905b6081403d834302be0b0c79a90c31c6e0cf43568d68868734fc88c8550858701ec08780e702be072c7d181fb0a8e34bc88c8e2682bf043c07c810f00f60b040af810f03520b0c03d415f821e01ec160815f021d0c5e0778dbc858702e407382db040a38dc69b810d01de347c8438d95052635a413a833f20990b066a282c10eb5057e0778d2f22323632087c1a9021e0b0c18b815f1caa39c46f281491c5a430c73a81b91cfe0b6c030808b094e15741a1415f862e0b0c0d4810f02be01ea1e7c03b00ed0dce2bf8ea882bf0b6c1028061011612f41758373019a06cc0e983cf0292371c0af43cf85d6022c895815e86e712f424982db040a018404584c10222430c0a38f4b1d3633fc68083530a0e06ec25385090c9e1b7482e8f470aca431c82c843d0852169c2128279079e0dcc7c244c185d60b6c102806101161bcc26081491b8e3722260c2eb05b60814030808b2256372225ec49305b60814030808b17aa130406f80cd0daa12f4102806102a6142425384a51ec51b5624981d50981148e2db864e89832f5416d820500c2022c17d84c10222051c19e86d51d4634146838f57094e157479d86dd222e0d2428385092026431c3e2864f1eaa093c13c85530aca206c2d383730a461f6c3fa862c8dab0b6c10286ad86e21c72260cbd505b6081403084c106e2054c6e3810d02920cfc3748eac89833a8c0a48e44892701841028e1509263b945ea8e190ff2054a249cddb029237c218bc1a900f60c5c6f282db098239d40e6849289830b6c2608493892639c2260c10701be39fc25384c1039638b2260c2db040a018404581c302bd124e65c810703e607ec0be8199033a066c71f8d9b0e6a39621a1d1170f8a071c2ab431780f606a41618317020e0b6c1028343039a07cc0cc8743092512fe2c0864e8927041c0e681f302fa0bac6de90cd0dc10d0e1a18f3b040a01840df8153094e3d2a1a1c10705b60814030808b0686037c0d981cb092612f671a8f5689270b6c102806106e2054c13c87312096371c086833f027d0d0e08382db03e607ec0be8199033a066c1a18d071c7e35421a1c10705b608140308371037e054c7dd8279021a1ccc3b590db05b61cdc2548e50862f3854083834305d607340f981fb0a8e1ab40838343039a07ec17581f30d3e151c260909b033e124c65a8316892707340de8dfd04be1fe425f434385b6081403084931c32041c1b8827920c61b546ed81cb1f4607ec0be8547068612f236ac08b2285124e0838493009e386416d820506e2352c13c80df0e6207cc83c880d22721b5412f8dfc8927041c16d820500c2124c84d8d4b1c310c5e34882bf062d352e16d820500c20dc40df815304f212843989079101a352c0e58dc7894e39326a5c08f03e603940339138901b0cfc6fe825f1fa9124e083808b01be0bb40f981fb0342067c2ad880d1a0e3d6c25485610d22) (ReplayFast.packedGroup 6 0xfcc3bf86bea34b14648d288349a5701ac695843d087e386a695c06b00ca34b421c8d2aa35b019c0328dd6a35710f421f8f3ea3531af43c284248e6f1cdc04e51a78c121a426ffc2251bfd4696268883ca347173c2688866a343435435e82450f2129fe18f8a7ea33f1d343b9919d861a0f12379c3c90de5466e84e8336a33322ec495824310dd375e6948ded0292375a38fc71f049d465e0118019025d465606c80cb03f5464e12e8d5c9c9b0e5c726519191f620d40f188d4a31f036c0658318a31b1504348518b80d2019c1d7832b06c146260388d429c7b01ac03380651c7a35840a48e98a30f352412e8d56a30b098412f8ec0a30718242d0518180d601a42b785c29e4301ac0328d6104c23c828bfc019004a08e28bec6c30f1610f4212800900e90e8e0dc83a2a2f70b5480746a58d4a09228bcc32b22ef0e4c1c551758a8206c28b9c20105c6092270ec4d51c3a1e8a8a8c04522a141f6025907ca2e31e043ca516f897610d28b6c5770bfd45ae2da8f46a2d33a541308e8aa2cf038406881faa2cb123c8b1c3d308e945867fa82529f130e547c4515f8a4a0582834c1bd20d1457602f81c50db9456e27383e10c9d456606580c907a6015401a515785b6093a099c191026545560e1813ea2a714fc23185a6a2a303f403f514b881e014c2cf490b921619ba8a4c4b90bde0f8423b514783de44c28a2c7fd0fca17823dcc7e50f71450e03482550056039289fc8030f9e161289dc7b5030944e626e864ea26f011c801513587da42062b485848c6f18dc31c9080a263151c2b1512f89ca14c4716850ca2570fac2c24eaf839a3aba894c225066e1d443a987d30f62161c31d84f2a1db15bc8764e198b36166402b8e18a24f15c413e85f8a24318442b685e0a2330e5c30580af059544561fc84070069441e02880b69c1302540498e08a1f719643fb50f98cb2426221dcd4f1dda10ec77747f58f961fd287bc56f21eb10bc2e150ed8b96166286fc39b0d2d437614d8dae9f0b159c32a8f84a1b3025404885410a69435e3d884f0a19b023c014801b0122432e09781aea193153424d50c38ca642d635990af900619ba853c6691eae200a6f0cded1bc205fc6c250978a76425a850c74d1f71427e1cd82b69f2b3e5419c509d8fa61d4284dc31f067142667d58fc0a12f02540488534a11f11642f0508b867241ac844c4d909e5420e33b8df2a10313cc83dc33920d71d543d94e29811e00a400d80911c52069a82fc01b005608ca82acfab066d16ae2d5864e8fef1fdc3fe50538ffa1f4c2c2504f8fca178a826c2cb205703540648318a04715bc327501f803600ac11c501d9bb6178a7b3c09501223d9a806c5690b0d40261cd86989f2b1d547ca4fd386423f9a7ddc0d501920c527d2c6b70ff9215642a86a89f47383c2784f9b8ca619aa7cac80b0cd13d9e27285389ec70bbc10882549eb7405c09c4f5985d23d1a553c05101692a6e5538a9b07d62a427abc6590d653d56136881120da0dd27a9c2170432193a7a5c08b05a61b727a3c20904a91a8e03082010d4538be1e88e2e9e7716942144f3788ee11f479ac53f0f793c7604684ad0f213c6e0e8838502e53c660838f13839a0392246c545091a1a42787c2e706293c16105828a8b1315a42c44f019d5e0394048838e9dff120c2408d889dfb194c409c8130cd93be61848f8c9dcb18b435b88088dd31ba42124edb8bfe180c23a4ed189761a52399c4a5087a1ccc21443dd87ba1a542db84349d9b00e4241809c9d8f149422d4da985a60b546d44ebd80a604ba75ac2eb07713abe04982f101c93ab630185f89d5304346bc4ea7823e3fda751c773077d3a4e02f901e9d1b015c2cb82389d13015c01a4e838af2193a101c2d304060a5413a4e7f81c6034412a801f00fd38b625b8e2c9cef07441c282f1077139d61c2872e9cab143c28a84129ca30afc18dc10101690c4e18d80cf0625393e7ec87749c9b153405781b09c8b159c2c34133822605ca096c133003a04b271fc655102d38de33d876506f138d632b87fc9c5b0f6421a47998f961f8a20dc7990911104620880210835389e028848f1c330f4c2094e15863e1d5419b4e0f8f62205a702c7ab0f9e161431d84f09bfb137c2814dcd810e022c4804dc98a7e02bc0b581ae9ad310242814d6390221f7c2f24d4b8ffa1f942f34cb98fbe1ce24a0c4090b3d24f63af8fd91f7124e61418fb6925b1eb43af49218ae217da48ac53f08d614c2473c5411b991e663ef8798919f15d401a48bf811202343dbc80d09b21edc42ac7ad09e51946328885520da1a744a08653102122a645483389113049c28148738aea15cc01a485590e6200c42a48738ca21a744a086530d65215642a892110e6194434e89410ca61a0c33e866d117e222432788e7119e0ebc34d83890c1e17c449e8ddb1ac5239e044808b06f622a631c866891130224045831d065622a2439c6510d3a25043298089011a135c7c3852a90ab215449e84e50ca21a7c49686810a6211ac65c48558ca21a744a086530d3e24b4473868101120234045881710221c1c3ef8bd50bce215431e837b119e20960b587bd89ca14ca328c651104a1ef43b287b90fca1bd43dd8d4b127a347c49c88730c1237244444651904a1eec328892d0a86245432b88169a9720943dc87bd0eca1bd43dd88731b92))))) (q (q (q (ReplayFast.packedGroup 6 0x23404586031ac622aa2c5c2a10c120fae43d830710bd0a8642f8eb9115e3b0c45586050c02180c150887b114e226c39e82230f960fac2c54ec39e161f8c3e58eb9115e3b0c43d86090c16229c44d85690b0a0fae1f583ef1132147444e4f0b9a3e229c3048ec310f50a86043808b0c0a180443d88a704460a8275cc67f1d7222ac78587e10fe618b48f3c60f0d293c2e04680870116347c2f388a70c6a1824334887b10061cec1514ec38cfe021c045889305463c2c37a877721be0ef275cc85f011a022c3028601062621ec453823504463ae42f68ec29e170234043808b0c1e479c43d82a30e721f7c2f288ab0bd617a41898f0aa3cf182430288a71156347c3f087f30c5947961118e44a3c70ba412c51e1805e007411c50fda1fa000c00786e8a3bf00bc1c883891fea0e542728174a3bb082412b51db8f22475e007842499ff33fc33451d58ae218042cd4edb9db617e28e7c0f30d494716326835ca387405c03a5141852a450239ac4b905e617cc31446a58e6a1a928abc20522ad46fe0298130a3733d347a885df1e21453e1f78588920f10f4483514d8ade16fa89fc1050631438e1c782a91f8d434e1f783ed151d1fd63fa862c8dab03f436a50878552165c11bc20b046d414626f8532a077193c67290018af600d27d3c3cb0902116a7b8c5b122dd3d2e1088f709e7f04842978ff69e2b040c0ad4efb82324212767c283058d3a9632186491fea391e17482549c7b0f2425282c10d9a388e82c84249c3f19842b3913f0cd1386e2a485029c1b06340594e0389b213c26fdc51306d937be119859e9bc70cf473b4dd98c9a0d826e2c2a9062134ae0e2907289a7152c2694d2586120f12483c43f1eb9067e0cf86908abf192428144db8a92134e26e850285670acc269806b00ca157c26982b3120e34ac26d843700d6019c33b8d24920f01ac032883d9ada10e46b544db8566134c035806509b6157e8da8d6089b70acc03290a51c7a34ca159c43f05650e9614d809e856710f42698907086e01ac0338f3f1c36342472381c501ea129c7ae8677107a136c75291c30abe158434882b300d601a477d91b91e5a098416a8dc5074a0922159c06b00d23bec012820504023c5476782b30fdd371603580691df60b5402d9079202641747a580871e2a371415a908689b701ac25380671c8e052426d483d80d6019c7239195237e15740a4883c9a5f15bc2cc4d2d901219ba26dc1c50ab6145c2878841106e19bc40187ab09e2136c26c90730aa61f243754d258a3e13e428644d3803210dc01384d3082613dc03580670a19134e01180192002134a690c77b077920a68a6878a89a7241c41484b1239e10dc032843d1a6634b420484d30ab63e9a269c0651a4a134c6904d25810e023468d848f1a5d34860328d2500ce34840e2805b229d34b6414843d239e01946998677238920a68e7890721c6134403580651a5a388c8eb867700ce37640e284a701ea01a4701843700b620a48ea905d20f2176c2cb8dfb04be080481d482980d601946968e2300ce376421b8de31bde0524414806b00ce37640328d2d0292475c0e280f500d2380c02d847f0a7e38346c5848f1c3e14c478e84df0d7a434c86a8dfa9c1b01ac0338dd900ca34b40a491d7038a129c07a805b010e00e481b90511c19378e290806b00ca34b48eb80671bb2071425380f500b6378c36d51d98402091a6f1c0cb00d60064043808d0112362c70f8de3031a123c05951d780d201ac70182d51c1b463c70651d581ba01ac043808d1b16459470f51d380d6019c324850ca3a31d5419d51cf80d601948e785011a5210f470951cfa3a2019421e91cea3a301ac8718e12a39f465c69451cd8c9a14328e5c7911d261af40028072a393081480751c7a13a162a830c2db20c1369612f8da4a387008c00c819b025134c60b5832b0715241e6988e3d120d3a6621e8e98a37f10f475250e38a02465a71ec50f232d241e71e8d31086e438c2688907238601948df91b58872357a710c2251141241e4838e3d086e147a483ce211a6246d42688e3d120e01ac0328d6d238b10dc2ed490780d6019421b8d6d09fe132c48386070046006401291bb046646b409451b5a36a34c2710c4d1238534c6698806b1c4120a603580651a5a388c69580691c0610dc0138019082a165c4148dfa9a6310f469851c3907a01c44374d3180ca34c2692c06500d2349406d80cb05aa0c6469351c18f1641647da905d001641ca8dfce3d06d946f62b7859aa327464c6a951bb8bb617642b7859ea373036c06585db0c120c528dbc5670b0946d621b8e3d21c5434e013801921a546ce8208138a3630e0c19a4d6989ba15246b4482984be20a28d6c60b015e127a8c3c3cd08b540860de90209e43200c3a683369d5708947e04e9d81b2032c0fd91ac9c7b3aac33b8e9d1c7a144c21b80db019601ac0348065004e00648c38d611dde46ac20b91a306323c828c3c43701b6032c0348065004e006421e84391a9e357c20b91a30b2e0c648c34e3d8cee019406c80cb004600640fd883d235a38f421e84392002357a8d2d1ab1ac13a7628c80d9019607ec755867723223a72755d1a50a32144c06c80cb03f601940118019025e46c47558d32a363008c00c812f01b2032c0fd91911be51cd600a80070e693aae0358067087a392c0a48eaaa35f) (ReplayFast.packedGroup 6 0x197495d4fc7843a3f1c18e8336a477152c32485750ae648ec28152d984420cda96bc15104d218ba559cab3066d4876303921ca5ab19743038f88a5a7494c2cf529f8c924a7a968c32b075e0e2a967c269259b0cac1d78388a597089c948d2911f354b261109260a58f198c85352c58d664b0e3b983c4a58307849588188a57f201433752bd8c1e18b295dc3310aea193a95cc29b06752ace1108ab2a56f1a7434a4a7f8612089c53f529f8a921024281860701ba192c2ba83e1253a11f408980e1253e05d295ac681201138561138e14a567077c0c152b18cb232d282ac22720a94abe1108f6ca55b089c1128a58a5572c1c9318b9aa55315ec32752a7844e4a961128a5ea54701c40a74f4b9e960e22950c40b093d4a7e2a48095111200d41e9849f0322140a94ec38f07160bc4146529b8c960e2294cc32b1e154a5e02a8414a52b078c0a5529384422ac2948c63924254a3e19583ab07114a3629e84df2517015c0298502a513196470a52878cb60cac32751f1a3e20a32942c32b07214a0e1828a7ea1af435c840528187da44d486bd0d70fa93fce2a68ff2a4ff3eb4840527d87de0fb460e51f18aea47c293dc3ef24dd49e626c926e9c0b0fbc7025277844e490240dc269103541ee83d84f4a4eb1ef41bf86988c830c7c3328640919f16842cd840d119d3fb61cd8feca4e71dec85452718a5e193a937c6571f4549b65d09263161949ae1138f219e4219b2865c0a5219549a617d8f8ca4cf07840ee8992a4cb1a5430785e0a4c7089c930c31f066d1d862a083950ec147468e8867aa4bf183c2df4e159c2a19ea152cf790549497602780b2a42f07847f246378c6e485a92dc3ef24b3205c7d583390f62495e31f84f0a4ab0f842c05253843a0cda928c2251c89493e04b82cea49b0ebc34c524b9f4e13c2924c32b1d05491e1ec84b708ed49163079144a4873edc1c481d102e949062b4923f9f5a161a790c31f1e4145162b49144a47b07840ee89e2a477049401a4e8f861a3a3a91cc659216926de4db8a22a46f00c423e48898a92102c44452358ca619545b552338d3a1a62482c2b31209235615988d4a46346ec2d0522f81c2051a916c2e70521487e06f80e1243d48ae0188021025d037601380dca453075c1df46a18cb61a8434840dd81ba11f2913c3af0d3548962b785c69a9719647e9489989720bcc90f462f913218bc31885e70f7214aa44cc8111a963f7444c52239f0e2032910c2190416166a86fc60f21bd487e148803308f933fe3308cff2241487620090eca437073c08c8174a43308742cf52178cd2200c838c74d0f5641c290ac63f09e5484e790866ea4231d3c84d520f8d661aa44018fd91151483625c915b08f9482e0f08188a413159c8294d2f8b9234ba792c56907d53a3e747855d1e49481e0a3850ca40b00d4199920389d2193a7efc4d9101a3f7c2785201823214328ffc14323fb13a409151fb9c9e0f128fcce0b1c0209746fc51f7804208e28facfe3078147ce06f81faa3e3082c2cf4d5b9ab61eca8f7c4010b3d47b602b849ea3d710348f4c2310b3d479e329865716b146b67ec909aa2fb103424f48978566225a8afc2e7063126de0ef89b6a0d713d4835833a91ef0acc47b4f818caa3e0289cc1e10305252e0f1894aa24f047c01a5087819e0334148802f02e541c62798fa78c7e0ce27c0c5691a95387607a8e1c9e2f03b478b4d55837e35520a9c1bf02a53cee07a917c8e6703d439946af81ea1aba767c6051d9d0e9601f83a49e3307048af4f0b8cbe44e2761c4b31e753ae607790709d4b0bac78c4dc9872a3722261c0ef098509ce16e8272903f12bc40f479b8a821e6a435c53d10d5376e02b90869b9b128c7d34d1f8a9a46b2490c2ed1f2524263029126904b150441247ff81d21ffa47ec601124123a62d78ea491c717c47c048a38d3a1a5a360c2ef0d81226e23c847709be0f4c28146a58b4a1a9244cc63b0a551e6e0b585348ec305ac39ec5330c9a0e3a2f2c089011635121bdc2f301c90a86150890911fa1794044808b0e7a23a446286050c020c84471876106f51cf62f2873d0f36133444c88a30c0a18042f2873d011a021c26684891132143c44d88831253236437a8dcc92131cf432c868b0cfe0224046808712521804484879b0912158c0eb850f1136213c65a818491c7021c045887d1156238a484c5e512121cf2494c5e50e7a228c484c4cd1131228e2f288a30e7923f634588250bca23f444c89091251226e1f7889a9253179447e88990cb202240468923102e1eec406850f122d2426345867f01120234043808b0ac6240c2f485eb1b62063473249038cfe1a5247ec4cd0e791e6e3cd88d98cb21ff2455c2270549228e26585151205226e28a84cb11f92266043808b12621814300888510f624a2445cfd9067521ae0b590508bcb19fc046808b10d6479c2f248818412094a435c6591bb51cf632c808701161cf43048607110221ac443cf79054521ae18488d88e7b1cf432c80870116242430588871ef20a8c18488e28e7b222c39e86050c16243468f85690fc61f2c1f5886a9117022c043887b844e0a943a086590cf51cf644086031116347c2b487e30f960fac42e458b86560d621f5c2250b0d0a8615083eb0b16226430584cb1135162e2c588a70e7a226c266851511451cf6150862b0caa)) (q (ReplayFast.packedGroup 6 0x25fc4c784c90cb2266a56cc51317f1263e2898b5692ff2d045778b850cb22be2435c519156621ac4bf8ab30caa263c3548fd909922bec9318b92931f13245a7497f8caa2bca435cb4b0a3203745598b7510d625fc32a8ad9171121ae06e851916962dd432a8ab30d523f6470a932710d6263a993cb8324c62baa4c7c98f184138564128b3c96eb2acc5ba8e1512ff132432a86a91fb225fc992c6b30ee61a74991c1e31aa3354434c4e158caa2acc3548fd92646116432a8a8522892e462898b3a96eb2acc1ca8b911c2a195456cc6a91fb2132456c926316e9385634e865b165a152c9924b918caa2ca456b8e1516e52d2e28c8ab316952be63548fd924c2088454a499b97222be44cd86a8a64b18343484b89904a2cba579cb8915e638545a2532395ce2e049318b38971b0fb493c4b4b89de263c62a8b4b09922cf49888b8296972d2c9888b8c9fbf0fbc93c4c558cae4a0a4e8c1030105206e22c83ef1c063f7c3d781510fca206c1c7499b953e3f64964498f98aa239a4bfc9d1131e25fc931899aa4831954920514f8cae3eb48a7532187de435a939c8a305e60a325a4c04d025d2c5617b9160954f0c7c84547f18b32015c11940dd904a1fc496a869d01b9299e35b87768fe32a9c3f88b1514ce2d54595c65715862afe34e8b3106124c7a533cb490cae13345958abf14ce49cc4c7531f8d661dcc80483bca63b183c1cd88a2a6370c3456b531989ce10b41f1527383c649cc33d5307860e18b2981c4e70c9d1fde18487f6a6033f742944c5582d615041ca8c54a4a701440d74a858c1e4ada3f8cb150fe22acc34e92d5150a2fc61b1872c950b173c2e492530cb21acc3929301099a2b645ba8bf1150a08841838f6ca6031acc3f984cd260213445735301861218b426886111835494e26684d1183930ee88a859896f70c749294af7861218b23f8cb150fe2209457b4aff880e167257bc6590d3a4b5440b87bb0cf61d5461d8ab3154e0e545bd831f066e087457f8af7260e49e46f783e502a24c042ce4af7a6062bda57fc65915fe2fdc986c30925ff4abc7c64b7b96f64abe1cd92328fe32c545598b0b173e19643f84c558c9a13b494e801f25fd30ee559869d25aa19642e785c918761acc3928c5525f61acc3f9862d0996184461c4c5595ee2e3c62a8a9d255e314a559c69d24991fc618f867b0eaa2aca3ecc7d90fe1315657b8307153930ee62a85cf099630ea97dd2fb15be0c3452c52fb86120c1c54552db89ca193a58ac82501bb03749868b1525b62d2a3eec8090fba16a296dc4cd16b52c569868b1501ba2d442668b66962b03749868aa723ce4bec5538b49099a204c96d8b14969313345a453098ade4c2297dcaa7072a2d5426c88170f764bec0a892d1262f204c58c530d81ba48e49868659160e1aa47ec931717364c5493053178cb22c1c3fe86f5072a4b3460182691ede4c561108aaea6270bdc1295311863e3f9a986d023154e318c2668c4ca5cf082c973530b8ade167296dc3950cba49e41f292db25c14c2621785bea607088454e525f885e497a979c56f0b9643d296bc1e307894a0e40b87b12111408e26c865910a902d60d581af01fe02d27e3d2d7259937be26c8f748cd7007c01984128867197481142858cf61d5419b86390cd50376412860701ba10046f783950a9a2a9c8be849f011e0a1496684330b3e08741898fc906ca4c0c0a8818d0736125422b90c31f8e29c459b8e8f16cd3f1e9849282886715d48e992f281bb03749858b4709a22d9a06ec4330a9a03743de930b1f8e0f949864fc7872a195c3548fd92602181c7e3859ea61f0ff42cf40dd82d603741f2843326164c3493c8b5ea61b195c3548fd924de49e431f8aaf25b22c1a985c4330cae42d2983caab25b22c0a219caa721864c1a06ec16b0c0e153406e8432a613195c35488111fb23f744069261173510ce8be8607086616642d08575046510ce8be8163072a153496a86070bb246ec1199303066208241d88693093e489405284331e0145f62a68607015645f2983cc6309a230aa982c307053d4c0e85d823306620e22980c64b0aea4a7297fc12f25f14a0e5cb8bfd15524a0c580449b811e025424d4835856620d297ed2ef071147c6048802b2539037606e8494850b47c406d828525e537be01980210ae637ba94fc4cd09a22ce2553c513154d4a6623c8efd89724ada553c86b154e4a6494f8efd25fa13345a852fd9f36198c2668b149dfb2d9c77e8b18a57715b430885e2a53f0e547e7929f0c0e250426e92bb111208ca97dcb5b169a3dd45b252f9872a4ba41c592f7839a06aa97ac38b071a024c977523b8122024c1c64aa7a476103c1ff8409072a152c71484dd25764bcc06580d9154e07ec28081b09c53032406981fb1c514bce1ca92ef006a4bc60b3929ca5df0cc41998034a5db024404781aea5d707ec0d6523b8a96137428181270a224aec28983950cba3f9c18e864f253a024491c8905247548be7df8479245e14327f3c6591fcd4ba60d581af01fe07ea94cc39506560ebc1c492e9051a15d494c52e9875e0cac1c482f3244d4b9e173828c96f72b3477c8b7aa5cb0f8c01a4f4b86560ebc7a58360a5c719fc34b52e18656489c1d792df8712238c32752db8c9a489c1d7838905e64b6a96ec8111fba3dd296dc64d0d320e2433f91f0a577) (q (ReplayFast.packedGroup 6 0x2e3608a90be898315342604b7d8a8214c21f1c4e707c507560a281d482a708140a94b1b956a090c63b4ad989da14ca39ec1450a19009e1cb8283004e05ac2a0873c804f19742b88605050617e42fe84b9163611d41ef83d30b32167c0188027012a0e5c30f8ad90c9e028c165810716fa1a042a58b0b1d7a069a5bec69103621a742ec85111d792da659b830d14e12c6e2b88605050617f404a85f9072e02bc2a691eb223211a416682ed045e0c640658107006a059c0d64b198a8e031a585c3830d312b6631180e50766058c1c64acf89d611da42ad1c7066d179e13484570bcd0b2606e850f05911fa61f192ee8c1b15a42f042c9a09e0b22248c3af056d0f0e1f7885485930f0c248864701ba151c1ca82c90c1a031a164c0dd06560ccc326839504ee0adc1d883b307063f5c2a387e9028e145428689050591206e30782768fd3006c09792ec8923145c06e43c38caa0f0c24888250fd2206c62d8c73131f0fbc455ce0f1c05206e1e184910fd2037428a8825072a22ac40d8b8d183d22ae5838bf918a11fa61e1849101ba319c626882518be1d6e22c85898caa491413b449181ba151c1ca860d0d410f0e06e8277104a0adc307839b0a2a145c1e1849118e62e34624449181ba1a7c13b860f056e0e6c28a924d0a2e0f0c412858909b212449408af4892313642b480dd0eb605444c7845724de0f94248475b980203742a38395253a0e3c00f8269025e266c0d787e30fd2025c3d6874111561d6a2c4cb0716be2e6c61a8227063e0fb42c443c38d3e2c045fe91310612075c1e14acda60220424cfc3950766058c1c5485587da307a3dcc3ef07da3052248c69f0a8e125c0c69130850b1ee47ba40dd90aa2b3406e8285092231d45b092c718122e72142c285159a03745b48855092231f460492c717450a1614280dd159a2b64195831d0ca62c2c359867b258e1dcc3aa8b7d159e267c7f5833703c60e6c85383c50c6a2c6a585c65316150a1642a8c091632037442a865f15b22b3426e864f0aca194c3598773258e2df44cf81e31fd60a141e2839b159e2c6e14a8f4a963321546048ad90ca62b3406e8b0b90262c6a56cc0dd159a124442a851109a2310a566c4911c9e0cac56c8acd16ca31e4585926b173d2b3658c90550ad22b64727832b063a385456686631f29385611385869633393c56c90550656385458c505589222b647278b67161a0c7482a4ad9a09e2b6282ac65520a92b66727831d1fce19542488ad89c9f21548a7909d1c9e466c60492c71599466e563909ca29f42747278491158e2c32800c64f0af2400284ec855213a393c32a8c09262d435e1fd8502a13b393c2488b669c9f413c72745879a5a161a604c65f181116268cd85889c9f21542488655072a2b6426e865f0caa1aa433d877b1116089c57289871fd60e6c96f869a95b32b2459b8ad9132d30261ca84dd25c11d6e3ad8b4697f3453c1138b5e90ab430c42a849101ba319406e84910cae205c3d88825211231c242ad09d10aa19545fc920f15852fe642a909d0caa0e545fc8c091c9e2d92604c5690caa1acc40192cb21ae19b458c4bf990aa30241cd8bf8981319546049277166147c685184d4a13b215484e849118f20e545b385690caa1aa47ec926d21af4b341348f4b90221f7c63085e290ab413c42a4b338c9616fa42ac855166538fe3dd8e3e90ab21547a550cb8f5a42227a5c491104a19541ca8c0321961acc7a586ed13c204d494a509d892219541d7909d15922b443548fd9254a498284ec491166620941cd909ca19719545af8fab2555427632a909d10ab136432a8854a13b3be4601477d8efa1b22696c7d31a592cce599904f8caa42d2727c2270509385632a881298c3183c34d4b338caa12445808c6724ee2d6255fc7b11c0512465598abf092203745ce8b330a263182599cabf0922037458486570d523f645b0929324c12afe2488abf18122c2c5b28395044e19543fe92890dea2e7c5998f6e957f12442b48655157e2b0c3fe87d31c291fd618687f520191f3e3eb87cf0ef61fcc1de8e45a63a18b270ac3eb14b130061ca802f25e12fe632a8ef8957f195493b8abe971318942ea4b758f9639125abc6a91fce1eb490a4b3384d20cac1c48afb87363be2575c30d0c592b6e18492d695b30c2456d4ac18d661dcc692499b8ad2178a4b0c225133521ae11189608eb70fb470144918a3221ac5598ac115b212443ad4adb83c64b124cdd261213a40323adc5130eb613445748aeb154e2b2a3adc6592619124634e865b1f1215341ca816b1336193418e8b890eb60e34248839b035a075c57d83be95b32b0428c8ab301ba209456d8c0116fa0c7c8458ad895c7089c56ed19b20192b6e563851315c62b7456d4ac78cb2089c562c6a91fb21f2c19b863d0b0d2b062898ac094cf299c1de4ac1904a146406e8b3316ea195c9868ac715822af426c928115892b861cd87f3257a228a1e1c62d14ce0f0a56ecadd15ae2d5c5704b93820606c25c4c331070249ca5bac4d116752cce5948b35165e2ccc5968b5787da136486b4b4b8ffa15a48274afb9c9e0ce257cc74d0dd92bce2b686650c22090c2d4499b8a9a266c1ca91f1253a0e3c1c5801f004a00bc1788f530766039426f90ca9337118c29a498f901a1ee42f0497f89b249f4937486b90d62d2c28c80dd1566) (ReplayFast.packedGroup 6 0x4df69be89b4a6ff3f044d4537d861a25ba9bdc6090b354de69bc85c90b96137428f53798b9227a42b7866f10061d3432e864f063a0ce44c95377861a26d29bac4cb13854cb69968034a327187c95b4eb78c3e17021a0c2430681353675b91931a993ade75b826104be3b1275bceb704c63b9a33ac67506d94dce02e80f305a6445a9b8c50722c14dbe32f853d0d214db629d854702e94dae345868f059545c61e5845d22e20fca938d271071d4da632b8659132115ae14d801500121c6c3658715074a08b42b583e720a54d9e30385a0a6cb044c08b8532a6c7152c28146a589661a928d7c03d079612148d7936181d201da7b9c2f30521161e33282430b0d1aee7b9839d0d754d7e7648f2704ba3bd29aec6570d65379e6f98d9102fe379a9adcab714e2089c52f53598442088c5b55219807648629abc03b00e91d1e3888746a6ab3fd412a5353971a04a23a1cfa90e854d46086815ca69f3d4c145534d842216cc12a529b8a4205d2912cf530e5d409616b9024a433098c0394427879a12ac2134d59807201d25fcc01d17f10c9619283769a4f35646934d97811602246cb4bf980621052523c03300622fe23c1c7830da528960248239046618242cc495b948e256c0f18a24a3a715bc2e4859a85df08441778252a39f4ba40e581aaa333011c7de5195808e04ba8c0c10303f5341e3008d06a1cf14ec299507785ee0962828cfdb1fdd402e2bc84310b853df602b927c9e671acc3b98f31a55e0efa5a5c65516953cb62d28f489dd30b548e74287850e09ec06e41a1839205ca0cfc1a1033d3a4630583129c7306440ba4e2180ba439a70fcff504ad37562da8e2e9b2b12ac1e6842484330a3c14582190bed04fe0e2813e9ab305246ea4d078ae217e2465c8cb0ee524ce29e9050925f03cc03b415f84be057a495c4030c1243b2493c5770c2d23ee7ed818291bf17cc23b48cb8eba22ee190837686830c941a041e781e2079c83b807491431d741bb486f89ca1432351c64b06b9057e01d86a302bd016e02d886e8b0f0c941ce834080b7237c45082b311f624ac49985870b96249c112805b125e15a48068f7d0fae198c3aa88bb1f82462c465405b91be187c02d4aeb872636522c3c92b1266228446f806b00d2170c8c08565124e08942c3492b856623ec46f806b00d217348e985c291bf237c49982b30a3223ea46fc92b00b6183c330866910121adc57588de9047185c141929a8c2f1814683405b80d201ac02d9225124e171415988fb0b9a24cc8cc8e211175016e46f830d0196036c18c882312563cc430b92b712661764330866910121adc02d46178c2e4adc49946179256032c06d831900d2237c1868ee90c2224bc46f892b0cc219a440486b70e520acc47d80cb01b60c641868f311046387c49385710c02016c132844d2431016e159830d1e6201ac033806500b609049a68d591c723ccc8ca844d0c2e3a4479680f5036e052401e900aa69b16943164f3180d601a479c8f310b4a3b9a70fc66700d601942c18e1f0ba60f9422a519991be0c3406580db0632160c3338069067a4d34497934f2332174c773534f80d601a42bb85c6a69b198c2b48f7d11413886035806900ce38842e3864b06c20e6c337880b0ef6419c46f4e218c3e24bc2b48e210b0d4c9e2de8fd69e77129479d44c1815e13028f5c60b23d522662f988989283181c4a04ecf87263b3a1d2c0ed0749326634e8c9895b3150456c52358c124c9a8efc6592469468603091a0a213022488451c18662477a824c05f2091126602f91c0892f126434584968dd310fc01e80748277052479d843d1f6a04ec00980050dd14d2e0449020a3f747ec7dc52b98d661aa43b98fd925720f129a4c6550d654d1e34f853b0ac54d1602a8fcb02554d0e0ee87029933326434a5341808e01fa99fc6270d2d4cf61868f8ca677015420953399fde4cde7ed8fb8a66b0c241e0446388c614c2381c4d909e61c0c7f753338096400a96fc091011e4b7a998c08f012a127224ace2d09294cbe0a1835ca65b4154901532b8c9a0d6a994d0310d7d483e977854b241e00d2993c575045e166a8f9c0cf23e54c760e48ff6a62f00d40b392f4a60309b414f503b89ba40ea97cc409093d4bc61ff84e10a054bb626e8888a5d7088453e52e184d2205286ec09101260e3a784c68303613aee78490dd1d754b7e06480d325d549f604a927ca5970db41ac52aba0aa4b6a56cc16915b14a9617382ed0bf142ee2b8859b2176015c2cc4eb980823ae23f8c64b041a1fc294ac1cf0232051a940c1d11fed1f6e01787daa4fb0f4c01a527785e20a4285fd0bf159149ce2ef827487bf0f7c23a474f8e9e0cda3f4c64d0c961fa28f3c65923cd49b659b8a8d04422b92935c2f504a9491674c8d42a42b13b42a08b7d0a6611dc0b48fb082cb0594299520f824a059c97c51c785663004433519b95322ad42648aa0a30b41543274c01980235248c28eb29eab0c847aa514f8442099287ec2211f8142fe593826d16dd42ee2b885fd2176166a82ac32d20a94276283864e9f2b13945be4c019f2a300282ac32f00693f5e17b82549f2b098c12e8d4e9e9735947938e4f84c23bd270ad1151c1f13a4197864e9b8f02bc8644c7d8c9a0d62604c6591b8d300677191851aad2fe619a8ce49747018c87e4b9f80aa04ba5cec5470d41)))) (q (q (ReplayFast.packedGroup 6 0x3d1c6c585a30b66364c25986f31d1a36223b3c7671af150ce177808b1b011b6608680890366037c36c5431867a094a710c0f51c41509616f8d9305a6360ca0d9424a7f74fec6c0542f8b4643a2a16c2e91eb20964a068d7ca857128c1e5845c9e2b3c546c854298386017c19f871f20ba411c83c8011049d1c7e005800d0e3d1b9e16882e905d635fc6c38205067e093c3739068a84f35dc1ab8d86a02b405403b5425a8465092868d01721a150960828d1b020e35eca128d7f019e50a46c5942704a950a60838d7b020a346c073813aa84f041468d81071af6509410a8d7ea84b022c16d825f2022508e2538d8ea8430524a0fc1471aed42b61698295216642b2356c1c5038206ec6bb8d790d5a35eaa0ed3f90846506e2d98d90a83316ec32754178bba0a42a0ac44b0b6a39fc21a541380ca041407254119af20dbc0b9540f81160b7482e540d84be502e6c2834f1afd3a266728e88a81336141a78d76a69b0b4416982d505b236046bf934d1b25501e21c8d89009610dc80154058c56360aa01c1031a361aac131803b2801085664a821504264f82a00c0f500ed1aae21e84391a361aac6c453ff869e36129fec4b308514fee17793f9869636129fbc3cd0796362c6c493c1888a4f028e4c08b23914fd619e86a59b0239dc6bc40fb81f60b8c130843d0d494fce82c8428a7d34fa46bd8ff927e304649f7cd7927db07046c753eb8c56364a9f4c1b5252a35e29f3c37d072e1cba9f2c4431ee14f8e1cb80a303612b8e26e8ae2a7c3141432753c987264f229efd05506b505962a08164a7bb121c2408d8c991f322c9c18c8ea23f197488f53db804210d264ec65b06da32729ecc04d02614e0e028865d0cbe4e0a9ebc05502614e0e1e99382a7ab196c1b68caa82bf0f340af53d386da0d6a9e8c65b06da32229e7c65b06ca340a82bc05120ad12667498499279b004c21253cb9d923bd412f8d64a7933edc0e88388a2d345a46a3494793e2251a9e3c64f070217f24f8d3c703c6077c4f853c7951607744fb494792de25940f08946a78b047c0b953c3a3ca2a429e0c04b00fd4efe0828082a77b007c0198416a4af495c7f35269873649a29ddc6f505454ee6303854908124cc29dbc32121154ed604780931e5537de14c82971bed451632a91449f17182c7c5516d812a024c8b653b384da1aea9d8c1e125894ebe36690591b294eb6303849aa7570cac86e53a9812602441958fb6a74f22048de5285812602441d79284a74b05fc0f453a3a0da22ea9bbc57726ed106620c8454919f181c46753a1806600c419a539f8c0e1662932c56f24c9157e2a484090abe2502950c0a70726182c166827f254200d29cec57100620a0c199861703523edc25c817108e94e6e0498095035147a6304840f23d14e6614183931d9e4e5e166810101654e562ba822f12814e4e2048d1ea7230c8c19c538f87de42029bfd37f19214ab69568b58a6ff10f468752ad87de2d42949c17d26fd081e1008207066d092e100825f04952b0e5368b6104462b0a724c0571c92105a584d2ad25262c229c6c22513f94e2e17182d519f14e2610082d504914e1e00a8248a707123c20c537f81de36542418736a6fb041c167537581ea1ba28a7c20b1ef9449e323868901aa43741dc50578cba197c82b508d932e089c4f54fe98cb60d9c67d4ae38a1a14448b745c18b82171c21785da94df18142bb85f893cf424c8a749e38aee187c2fc480990120d8c57149b58cbe0e5c6b748099012278c4b7908d132625bc5718fe913ce187c4da836d061a228c1cd8a6f26f93fa640489e315c615a480687cd0fae1f7c3aa8fc113520ebc7f492cd04d2178c30788a306d93fa65718393130226d41b683090f9d2b8e571880913c6449c4f4865b0d3a25bc4c9822526ea1a447f489e7201a1f5c3aa89e312de264c1128fc113520e4c4c08235062626d41848ec0a6fb0ebc9bf4fe9a24e27a434e865b15c64dd4348880913c625bc4c982250aee187c2fc88a304d20e6c1be89a906423fa29bad12713d24dd48c989e6a6eb20244f1912713d21cb44b78993044a17344e1900d0faa1ec49ba89d707da13d29bad12713d21cb42e689c30a92273e26589cea4cb0bbc2e3525f971a00d2893c9931012278c92f929095c720244f191270c16260430189e713262b8c33f8321063e26a4926899ca24f273c9ba92650d0a19fc217912713ce15dc30f93830d2d449e932880913c6273c89389d707de1a2c342867f21021f343ef86950d3214349be81d3006215e4981938586a6051a9c1c42f2703193c2e390999fea42629bec5dd139e20244f1860f0c4a183423b84590a62276a932c80913c6273c89389d707de19fc27289db26fa279c2b4845921021f343ef9264a6fb19fc9bcc61f0d294dde30f85bea4bf08944b75127939e14449ba509985ea0d44129508d844a264a41fc225252120264b7925f26f215bc30385990812275c32b91bd043a10341fe805b107e19744048307130248d44c99205213226a2404c80913d24adc307862d00b620fc92f93790ade181c2cc840913ae46f420683fd07ca19743f987ab1c06276c29f84e50f7a193c7d491269013497c9bc856f0c0e46f410e866f10121ca435b937704ca18b411f908ca4bf4e0c4f4938126fa4de42b786530d661fcc92f862ca70714649c0d375139d) (ReplayFast.packedGroup 6 0xdf20a9cd7902a6435623e84770a7e14ca0a9c0610bba17cc0a98d80a1a332546c784ad1b1a4256528864ea02f0e4408c8d79037e03046bf8061011202eca119116a02317741be8d808be30e6c34d437d852245dc14640c1a7fe030210ac46106de505a060c02f04a502ee05d82d1005e094c05d80c11b260b9410a4245887a501c68d40c181760b44017943e817f16e432740bb81760b440858031003a008c014806f1afe0b8c17082d505b6364c6c38d831b0202fc75294131af6346c060836f25de0e141be8d79048a438c6be86291b1e17c408e84ed1aee11f40a48d8d21aa4ca478c45f1992a16ac6c842459afe0b6c6c080c1006200a4011801d05c6364c0178c950be24812060cd7f00de0b441708d8705b636041718d93005e325414885f11c1e0ee205fcd7f05c6364c25c8d8d0976362c1e68d8f05b6360416a8d8305c2361c06280c3018202fc168810b005e1884146829105520dbc1c28d7d1af208042928f190dee1bf400b87c90076155468d855d04893bfe2f8864e9d53129c64a8efb210a35e408d84e90a12362c327843d1d5236342928d950f161f142ac4ea9a10a00c41a68efb14a24adc1b54a51897217bc79b4921838e4fa41a68d8691d3174c6c84801838641d402f8391281e360435e800b0f220b846bf941b1ec51e260e181490dd643443b3c391192a01d421e8d8b1b2223a49f046eb8386017c1c880030012001401d81391afa1bac8258f590f1e168c4008d8b0b7a364c3a4c4a905ca417236ccd87038e363a25ac261125d112626a847f06863e3a1aac3911b1a4f7425184d4868714842a942418b4636442299094827f04fc0e381bb1b0e3ff46bd413f887a0e44259806305be022c88b87910dbe3ed435e878f04820d0c2d28d7f1eb2478c6be833d007601dca168d77279a04fa1a1c08b05be12cc03183910f11090603183910dbe1e3ca1741cb8bbe18720d9c2df24e501be1aa81b3086e0e4480b8d8b00de35fc070843f1b12364471785a30b6214246c78d931aee12d480882e328524d2c6c381d11af106cea118355039635ec1c8806f1afe06cc0448003001635e40e781d11aee361c0a491c3068506ce6c890171b1606cc6c985b11b0a111c84a41b38722405c6c5806f1afe01840d9901105c6417483a8075000a3a4c3b341cb872209040378d7f03663c540e581c9039a346c6bb8d791d52361c04482e1067e440482482612022360c4908d92872303d407c86d8848b3c546bd42418b46405c6c582411a36112480b8d8b01c2033421a802100fd09062d190171b1601bc6bf8061036603841209327086a38b41e383d11b1a36240468eff007a41743c083f31b0a36442c184c4848301bc6bf82e1048a09046c3874914a20e42993d0171b1648662238d90a02f01bc6bf90171aee074c6c382e10366073c6bc8089039635ec07c8d8f00c2129488b87c5228315742ab50738872373a80bd0171af6129407c813b06ab0d5468d5017894a01bc6bf8f150392073468d8d791b0e03d440e44b58962362c25a84ad1b2636341ec8f7094a3405c03c47678a1235da3a4c1cd03a635ec0a48d768de73d4c14840f381ee03cc36ccd7b1e2a346a24cc0f324310e460e681d303a235ec3b38d7680df01bc06f8c9526e23612037c35500dd08569fc8d86828308542da825480df01bc6c98d771a36404424c86d880df5104066801f028201bc24c8d7680df08241088d81042601bc0668d7b039207346bc83911b0e0dc486d8d811afa360c162829514a11b666bd81cd1b0e363c0e48d790de651046c984b505ca1b6407994368de735ec0e68d87039235e40378213042236041c8837112c5126668d806f01e2052424c8d93288208241088d7d1b0200ec03986bd0d8a41043a486f31b0e4504a1b46f383661bca24ccd1b029250f424c803b286a35f224cc14900de126407881b320e601cc0058f5aa0e7404402e806f036603c424c87ed207a35e417281d11b0d01be0378d77019a037c8398d1b1f3a007c9ff8252a0e701bc6bb80df1b0a50e41a7888080df037c839833d06aa346c0379011029201c46c98d7b287207241048f471d52363c99385a31b1604fc2589386a0e7033406f8253003e08247ce94391a351bce83981d11d510d56066815b1b21050603f84531b2101be06f8d1b00de3d1ca1c406f9b22346c02e81b3019a037c2d185b30b6a364c6c584b300de35dc0e981cf0396361c6bc8d7b05ca022407886f321723624831814104a60bbc0ff8d8104e60a4c18383151b05050606c80d3192a0944a06835502823a246be406f9b2216cc6c985b51b1612cc68d806f1a36033406f8253041235f4131813d8632360a037cd8b1b26168c0d9833d027a1bac3c78429085601bc007801320920b9416f93fb1b0d510606f943fa83609529c3c6eb0f1e10a2808d387202235ea9c3c0df192a05246bb8d85270e35fc9b8c34f26e14e1ea1e81491aee14246c580f1036601740e98d8705ca073c6bc808920ba41e482c943f1d8610ac0389386a87f1694a1d5011839640446bb543d896a363aa1dc5091b1540460a48d7b01be3e4ca024499867a0bbc6c082df0116037c12982091afa007c12c81b3019a404403f8215086e362c25980f90931404668d90111b2212cc2da8d8aa87335f41319437a19e360aa1acd911a3603c406f820922d6)) (q (ReplayFast.packedGroup 6 0x1b1209fc5a31ec6360486d8d930df2362c0f58d1b027e363a37cc2e90df1092e125803b20291e260258f9c8ed701fc73f93da8df7360c6be824185ce37120d9c315052606ca0f5cd910df6364c0f58d8b08963dc4010900283d71bec6c983a11b064d341c88f151af607ac6bb81b700be12942298d8526663f0c6c48d7d08721dac82e905904820df23b5c08b10d2360412e8d7f0b663d8a37dc3a1280907ae78a8d7b03d60e8e0dd8d8e83d7363c28484a703d6360c25e8d890746362c21c83c9105210920f5c0bb00de32540f58d8b1b0a112c041814720060344285834900423eca0f5c1eb1b12012c7d043a39e2a35ec2ae8d8e83d712949a68f151af60e4421c83c91b1e15746c280631e2a35ec05d806f028e421419e8d87084a0eec3c590590e221dac82e81eb074602240be941086fb129421c911a86e3362c6bf82d500c60e44250862b1b2612e46c68d8f011a0f34122902f017601bc0dd81c51af635dc78a8d1b1b2a1e343c790130d8e0dc41be46ad9b2612e46c68d8f048a0f340468063072212841088d8105a640bc35681c5038e509a37cc1411b211b9e0a494088c3b478c2acc1071af610ae6c2833d069e0d2c1a38d770f12361a1b8c33d028d09e62b8859e84e7051c1a4909c842b0f449f2416185d2207a0a9c605059d03060dd8f1c8177030437c80bb1af20484286413d8be63dca05dc13d042a364c0608d7701121be46c580bb004600a403782ed0722054c0729413020e346c6bd8149094a40820a9c2151b2603046bb81bd01121be46c5805f0176128425c86df1b1a1e3c0a9413d842a364c0608d77037a022437c8d8b00be02ec6c180f304e61b7c3c7813d097236340a9c3cd048a109209ecd8301e603046bb81bd0176022402f82730dbe1f2485c906302a635fc0b0833f1b0e0cf409e8d8f06e236040a98d7f040a03046bb81bd017600c403785590a4214946c6847d0bba42cc13c4371818235dc10a8d931b06363c07981bd0176022402f82730dbe1f2401885590a4214946c685f308f909ce37c8d8b0962363a0b0c6f91b1612946c180f3085504f607982151b26054c6bf80c11aee06f437c8d8b0176042c01880e305f20bcc6c38d81067e0dc409e842b02c212ac2908d8d0c4611f210ad405042a1be46c581531afe16940608d7705ce1b9c6c04215872250140608d7702a635fc139833f1b0e1be46c584b3037a02ec044805f0dbe1e3c36e87c7217240c410a85a5021600c403783b906de18740b085dd0a4244fc68d831901a211f48758d8c84e71be43f58d8a842b1be46c584b3018235dc0de80890176042c19e86fa82a700bc139815301e6391c6c1415382a209cc0a9802f042a10aa0a9c6f91b16030401784b31b260bdc0a9825a84e700bc13982f5103f4fe412942738722168c6c38d910b5e16cc13986f91b16364c3f5c4b3085703046bb8089037a042c05d904684e71be46c58d93096603046bb81bd0112017c05d810b006200bc19e82731b0603cc12982ef21721b7c0718d8120621e3c1b881610a423b6c23e8d8d079a10aa37cc6f90edb40fc6c246f9818235dc05d810b0df2128425b8d8f1b1a071404686fb8722411a37ccd8f072200c490c84350b4613a40608d770176042c64a81c5094e411c044871f1af235fc08f941888c337546c8437d86fa01da22fc261096a0df6003824684e70ba40179430842b0cf412b4153865e47f209ec6fb0eda431c37b9079040a0cfc1398247060a406a060c0bb021600c464a8119023604746bc808901824fc409e8d9305da0be417982f71b06361c6c08d7f01e60dc40308d8f212a363478c84ad205904f6060862b1b060bac63040c1827a047408d8031192a36440608d8b088e3eca060c029004601bc09e80e501ce054c6c380c11afe018408c8d79011202ec0858031042a364c2d2862b0966360ca098ea51a3635ec0da8d85222e1b7435787eb20721f1c6c6836f02c2148430e85dd08f9085601881190236047409e8029004601bc0728c95018235fc86880e700c235e404480bb0c9e363c0e091170f8a08546c685ef21a908560e085250ab104f60a98d87018235fc03081191af2022408d80bb01a212841c8813d042a362c22f862b1b0636143f58fb70621085610a80c11afe0e4409e8d81040a128406881531b0e018408c8d79011202ec08584b70976363c6c68d93038214942ef86df0df21e5c1b7881f27ee346c1308d850fd6360a10ac0c11afe0e4409e8d81023235e408e82151b1612dc25d8d8f0a7236346c981c10a4a177c1be8aac842b03046bf8391027a36042508061023235e404480bb042a117e6c984b91b1e36340e08245221d085625081191af202ec2d293ed239104f60a98d87027a36141a693e8827b128406880c11afe018408c8d79011202ec88b86df20721e5c10a8d930c5604f21becd8d0942022405d80610dbe1e5c2ee88fd06fa14946c7437d894200c400e846108be0f341e5847f1b1636242208414842b1284085802f097612e46c58d8f1b1a149478c83cd0429054e0608d7f00c204646bc8089023602ec085802f073606fc2f88391202e40e40a984a1097612e436f8d8b1b1e36343cb85251e320f341b8901108c1054e2f88391023235e40608d7f0062046c08e90d1202e40e41cd810b005e32546c781531b1a3c641b88d811dfe) (q (ReplayFast.packedGroup 6 0x19dc71783d106d6415481d400b81f635dc07980e701a207ac68d805d1b0e070c0088d83020e35ec0a4800b1afe0cfc6d28d91039635f2005c0111b06002c6c3814183d6346c8028d7d007603cc07d8d77020e35ec0a481c301ce01747e682ef04263604a0790750ecd004600581eb1a3600441318261048a35f41048d7e802303cc07381eb1a36017407d8d771b0e070c0a0905d20f2412c0d98d7f067e0d5400891548367002c0f58d1b036600ec6be820901e6033c12941b3801603ec6bb8d87038607ac68d805d01e6039c0a087910d7a06cc6c480cf017601bc81e94211af622041d18d7c8283002c6c380fb1aee03cc06780cb0176022c046800d1b0236340a08d7d04163df46c4824503661af48198355110235fa1aac33f048d091607980cf03d6346c13082531afd06ce0f583911a35050600580fb1aee361c0f58d1b04c605046bf833f10c10506a19800b9b0e05046bf83550366362405d808b1b0208440468d8d01e6032c7be8d7d00160cf407d8d7703d609146c1810907461af48209154874703cc06883a283670d540058003067a03ec6bb81c301e6039c0f58d1b0366360c0838d7b087e05247ad807483670d540458d811b2206cc7b1435581f635dc0e180f301ce033c0f58d1b00ba1e4482e86bd20b209141aa8d831b120e441318d911afa45ac7a38d8b0b460df21aac0fb1aee070c0f58d1b00ba03cc07387910d7a034406580c9017632541228d83021236141a383551afa0e8ea0184611b150d561048e88848b03cc0f585591a35072e09c879120ba412435e9079000a00443748075049e362421e85a31c5e362a09cc0f301f635dc07381eb1a36022c0058d810272376c7da8d890d861ba20a0c0f301f635dc11f835f1b0e039c05d806f103a50a41b08d790b460cac0b98ff70a8244bc09fc51906d903ee07980e703d6346c02e80bb00de04fc0838d7b01f61e14a11814128421b9c6c28d7f069a14246c38d8b03720b8421e91da828305040e58d7e84830aa41894141a7fe072c0a08d7e839750ec07d878501e604fc0838d7b01ce07ac68d843d094a3b0c6ca84291b2636342d187351b020b6c1d18ba2828303ec3c280f3027e033c0f58d1b192a18742d191610a16362ca1190e881f704fc64a80fb1afe141c7fa8fcd281603ee3cf86bd03d6346c07d825f1b2235f46c280f3027e041c6bd80e701a207ac68d80bb00de325428485070cee09cc6c58fa91b1e163c21e84a51d1a157426a8d8908fe0d5447483e10aee11da07dc0f3027e041c6bd81eb1a3614246c58d8f094a06ec07d82e11b0a3aa46c3413fa876050435e8785048a360c09f8d7f05aa07ac68d80f304c240cc05d8109094a109400a8247067a3fe20a0c0bb00de051c6c1813f1afe0cf46c782d503d6346c13084b101f606ec6bd86ab0d8a117c0048dad0e4503ee07980e703d6346c02e843d01f504fe05d806f27fe051a07dc98500061b12079c0f303960902079c0f31b02024c07d8d8b00d604fc037814101ca0bcc9f54141827e03ec6c584bb27d503cea1180fb1b1604fc0a08d7f05aa07ac68d826101e6017404591c920ba168c83a83911b120f4420e916f27d510760f58d1b027e05046bf826120ea0e446c480fb0882362a1c8c03d087e50021b8c509048312846bb41cb81f650ea09bc33d017601bc09b941e81f7107409f81411afe0b540f58d1b04c203cc03780fb06e210f42528d930396360404982f301ca019c6bb84a1104209020e5c1411afe07ac68d813f04c203ec6c9841d06e2072c6c382f9072212846bb859501224fba250c1c51b1d0e460a08d7f011612940f58d1b087a04fc16a826101e6090602e8984839705046bf8205011612940f58d1b087a04fc16a826101e601744c284a503d6346c21e813f028235fc16a82610396091c39190330d7a12d40048dac8397070c3f54141827e050417b93ea8283364409f8141036716cc9f541418282362c09f82fb00de501412a86ad228504fe6c18717027e1be46bf413f9b061c5c035806f036604fc25484a31b263634176809501c904fe6c1813f21b6364a09fcd83027e09046c082db072207ac68d805d0942022c82e907922ae0cf40d9871700d602ec03781cb1b1a025407282eb1b0e0cfca0f41cb9b0604fc1208d8105b60e440f58d1b00ba128404586df0ede072a250cd831c761b620d9c2411b02081416d81eb1a3636141c88d830e2e017407184a1096e12ec6c78d8d1b2606cc49081c51aed06ce04586dd218e06ca120c1eb1a36090412f86fa84830e446c1871700d604fc0378d850bbe440c12084a1096e12ec6be8d8f1b1a364c100808d22e60b8c809881f201d177e6c283911b061c5c035813f1b2207ac68d805d00de360404582db20c241e480987490bbe039425086dd1b1e207e490915d1aed177e6c0809510ea177c6c647499b02022c1c881eb1a36017417682eb1b26361c36c87488bbf16b42d885ff1b26177c43b42418482360a3f5c33d27d235da38bcd8b094a07ac68d843d07221c5c09f805d0fd6360418c82eb1b0e1b649f9940e8fd701bc8c791028f8f0bbc80282cc8d8b10f4a00413fa2be364486d8d93027e35fc2d28d8b0b4648647168d8d03d6346c6c086c51b1238bc38bc0e306311b162ef84af007a10fc9ee91710b061752116c25f040200eca00822d0e2e) (ReplayFast.packedGroup 6 0x362e2a490d69b13034c8934d878aee3ada6acc0e91ab1361601c93608edf1a7c3b746d183321b4236cc18b0db133663008cd89b07021c6cb417b839e05ea6c0c4391c7935fe1ca9316842308448e04d7d803a48526bdc2d31e2d35e619692a887b70f441ed850286f717dc2fe84bb06f5194e329865916bd35de07f8e0c8ee3014c3b84d6f81d64e926b3c05107a6123c20a4d2185e617cc69b42f58aaa1efc385425985ea09625b7c6530d511a9e35390c316dd346e3308f9a992b0c0c30c862c8b0b19543fe926f0fa618ec2c24b65992a03725a2c7bd24663bec89746a78a321a9c5b284d1168932563058f889747160c2e94b7d84aa3d642ba859a8437094410d4b578a8a031a566c15515992d3e77286688d4f1a7c3534b358c16341238dc65d234d1a9e3538545169e132c28a8b448d4f1a9c2b182b70736075c4858b348e2b0adc07982768d4f145c5b7456b8caa159c7d6912a86473a8472181491acd08ae29f860708ce0ff424e406184ba0804030829b007e021c38d856b0e2a1a9c11583231fcd2bfe1ac814688e32df4238816501c92b1604c8f79054d1b0630f871d0bfe18143604aad8caa195c6124a9f859e0b141c98f72953714043b64a9580aa3742533c10703f5261602a85011f9604ba496c35b06ba0bd49aa49219d0e38cc0a48d4e84b70bd412d428588b20a142f049158ace142a474c6b7257922067fa8fd690ef180c7c44869843a3db213cc60104f12186112882088b70e6c22d4855861a294a414c4e51229208632c8ac4903f19648e8481d8cb22d5a40cc92d11752006093850125c904ee252813a8fdb06dc0f447eb864221523cbc5b320ed1dbe3128694880310049b3471f8a6205e238bc7170e3e2a7a3b6c0552456105a39bc0ef00721cdc8754767812e0a5c75d426b819e09aa3a4c02f006619ac46784168e3f2a6c38b83e915291c5e8698a9a8dfb127c29f847d092d1bee89986988df312b476346eb8d8a12948d446e980a6013c0d741f98192034c0fc46e784da4aea36fc39305064e7401392428dbb044c0ba46d9822607240ba46d181fe1ab602680b28d572be47dc46a58bfa0b3425c91648c3b012480145df90e616722cac60505060e4c166458f8cb23e322accf071dba097c6ba450b87de1612250c40b1c3511862b785cb15fd117e0ee91fa88b709a41ba442b83ba3f9220eca670c590e8e018802102510dc658684cd15f901ce0398db91b4e0a546d943558aee15c42e8433f8afa4c0a155c1c903e90a9604c82a4848b18242cf41eb8c1e341a0e5cfab259106ce1868d2082c3181414185fc82bb11ac78141418c06182c06e4139872a197c6b741378c16371a084c64b06b103ee25381c70f2103ce17c8f12818b04b46eb40bd822638e205dc0470da1002625380ef090614940ae86fd20721e5c367845b00120272039c0731e1a0a64762407385360a5c75f406f8d023c22008c0f910310036028927c800f04041568f0e800b1db40f5800d01e604240088d7f000a03ec6bb80f300e6361c0038d81284a35f41048160800f01cc6c380111afe001c07d8d7703d6346c0068d7b029203cc07380bb00de084405e8d790fda00dc01d8d7d055208ca039c0f3002235fc00380fb1aee07ac68d800d1af6052400280c50186039c17286eb1b2601cc35e8801236502f61c28f1b1cea3fdc2a093e28023361407d8d7703d6346c0068d7b029203cc07380111afa00ec00282e11b0e0b546c182db1b02001c05d806f06260aac6c89091067a1fb46bc83851e3645d47fb4011800a0b546c182db04823602003c00503d6346c0038d7f05aa0b6c12f8d831b0209046be4007801a35ec00280c503d6346c0038d8705ae360c2158140800f00140628006801b001407981071b060b5c6c382d31b020b646c982d5283a35fa002d4230009002e2238f70800f4fe407d8d7701e6039c06781eb1a3609648038d7d04c6360c6c881070b6a35ec09d8d8a800b00146bf800b1b0a0d2c1b1400583d6346c03780071afa080407980e7019e002c00281390d7a40cc123833d001a41fc0088d83215a360412480fb1aee02f473b91a1037a35e2006c0071afa080400281390d7a40cc123800b01e6039c0f58d1b00ba04dc00687908273001c6be820103d6346c01d800501f635dc07980e701a201cc0a48d851af6041c1c886c51b0636246c58d9106e238bc2d1917b207e1c7a003c00501e6032c0f58d1b017604e435e83911b12001c80981b3011602346c0914f1b1906ce07980fb1aee039c8ae8d8e800f00140f58d1b02721af41c88d8900ae001c6c28247067a42446c8400783d6346c1c88d8901e6032c06480bb03fe001c01a86c507a2362a09cc00b03d6346c07d8d77000a03cc073805d206600342508790801b022c044800d1b0235e46f18246817b03ec6bb80f301ce07ac68d808b011202f46c08d791bc64062008c005001603ec6bb80f301ce07ac68d81071af606dc80c833d0022022c04486a4802303ec6bb80f3020e35ec0db80e703d6346c02e91ca800b002c07d8d7701e6039c0f58d1b00ba098412f8d831b2235f46c281071af605240db81390f221af400880051d2504e607d8d7701e6041c6bd81b703d6346c0a4808b01124fd409c401181e6039c06880cb019207ac68d80bb192a1ba403a8d89087a165c02b8d8b21e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25462688951167922864c9851326d24ec22c3c39d1daa161a42bc3970eea282c77283c082f305e40bb921b024200c407086ab886a1432319c65524fd0f063ba8683218634ec5af8b670d320e6c1cb8a0d166e07847518393164e0e5c50681550eba0ddc31986b2829f430c3ba8d3b07261a0c42b814f0d562d9c59b8b5f164e07840aa869907362da48fa83c10c6622843b949918d064022355d0c31a76053c42b868305261aac7cc8c03064205544c88bfd136640241bb49b3a1961d7a4c8d0c3029e1aac3ba8c0b0f5714442688bec8d571dd4861814f07261a0c3d58bd70d562dc484d89df13591aae0a790c307261eac35589ad09ba1a246bc88570eea2f5c0f086590d061a344ef833b0672087418e8f0b0aee1acc90b92b10ee60e6c0c483c50d2e025c17d8a9e8f571dd48618d3b029e215c6a889b318dd1aae3ba90c31a76053c42b83930d562f5c5e88bcb03c21eac3b983c5061a2a023d5c7ab21111aae3418fb90e9641b435581551aa231ba355d0091175053e4c886ab10ae053c3ba89f513ee144c9db8bf693ef4edc7dc87530e0e3fbc0ef8513136127d60a7885713220554355877513664cdc89c49b39f721d4c3838fef03ba20224c8c6ab0eea0e4c4c88513103a2f224c8c5190a26134440e8bb68d571dd41c986ab12af2c9428c84d11641254659f8b3b03c21c0a355c14f10ae14643ba86ab167e2ca40f0870317211aae42b87751a761aac59885131316077c4c846ab872e1dd442b814f0d5613445b085c90a2604b40fb899303ba37ca355c5130caa13445aa84d907da3e8a0a7c8570eea34ec1c9814f175e2cbc5ff845b951214645f189b303be3ee457c92a2829f146442b87751a760e5c1c989f503ee116c0ee814f179a30b45558fb900e21d444ab872918d208944a8414f83ba1a0c0a789f7044a467c19d414f8d061aac0a789f794f63ee44efc74d1d411aae28c868d185e474c6978513043a0f948358c20829f01c44ab814f0d562f3a22dc775072e34ec42b89f503ee276c4b681e108b627742e48513134f04b46f9445b8726269c19082251f822b743a5845b13bd27d65ad851909a22cf242bcd3b072e215c4aa8d3b072e215c4fa90c3148614645168a1f0eea28f45048393142a0c840f1807103ee255c51f82251f822b743a58a4108b741b422d49578a321a348e98513025a18746914857a1861dd41cb83930d1a284442b8a171416292428c8a2f12ae27dc0388e15148a474c6978513043a0f948358a389c2b08947e087510e522546186826690af0e4c1cb90c31d863bec4a885191432216c42b8e1514964e3487c4951872e1a0c1c990c314223bec32c86b31d4213444a84ec387260e5c3ba90c31db63b0c77dca0d1dcb14642688a069d870e4c1cb877521863b6c7618a0f154e28ec28884d114693b0e3418393072e1dd48618edb0a320d8c76186789db7285c5058a490a263b1e9db8a389d87172476184d113e53b0e1cb886109a228c2508ca11140a289c1908a05211628762898a1c9d7f0f4476884349aa33ee43a687730d0607846a84ddb8c3e1c726cbc179024200c46cb81772436038439e81d11bb610d275bc1e123393aa62e591bc9c2b172c70a4ea18ee64c8a70ac6890d1a48d4876856f1c2929be2b7824488b71a0c30f869708b629ba4c4c0ef1311232e46583be9d271ecc3bd8d509d1b075c7f24e43a1421dca6adc519142504c60188021026130ee91a8c3a8e8f035482a8d5a861f015c2cb90f281ef03dc187874703d9356e81a93de964712bc8234991965e1c0c59649898906128c81b48198b5a38ba3d4c1cd0d311dd63d4850f0a2a145c69d83930d06390c4c487750c6e1a641cd899113c226b484481551031264631b8d3b072607744c88c3517a23ee43a986b9134b053c0388aae932307746ad90888eeb427c3ba48a99f72077482847758eea27544ec89a502aa22ec95f875e8eeb07743ba8bcb2672317a3bac3bf0ee61dd43a68805115126264c48b5913221a640ee890b8736242a4c4ce8d13122c8c34c81dd21120e6c6ad4e8da1862d7c9a189969c871ea428b83970d1e1a0c7218a0d0d3219bc1cd880b0ef60efc0eb85629c87145c1cb850f1a760e4c7218e7fa18628ea721ce431cb7430c5214e43a76e18dc50c47a98a1e145c69d839707260a4c3d48a1d144e18dc50247a98a1e1a0c72187a90c6e2fd45d68e478d320c840aa8fb9073641ba721c50f165e315459647a98a1e145c3418c0317fa3e64844869902aa1ea41cd93a29c7b4ac40c148fb9f72077447d4dd181d6027a192c39d0649371634786830f7a1a646e28dd09c772fbc1f48be49c570c841128adc9bab195c32c8a689a770e5c1c98dc51ba9201e7308e531cb638ac4038d3a9bb71a24a0c83609b8b139434786890d061a543de86991b8a0ed429884b90aa217bc6ed850c9bab0e4c34786831baa1ef271cd3370305386e8418dec9c1b078c0ee8a169bc707849084ddb8b6e18a26eac6991ba3074437d42dd85c20b7476f4a1b9436078c5174dc7a29214c26e2c4e50f7a1a6432781d1278936ce8978dad8aa21ef26d3c6470c9a1bca1a8c3510d2d369638f85369b2f047c0bc4d6f836a35ba360c5770d812d9643b8b6494a30f845284d9381164dca6bec02f1af90b262c182c89b2312ac8c34d8f890250aa6c6c4a520e5) (ReplayFast.packedGroup 6 0x3084459c8b318612356208889707862354472c4cd184523561f788b59a3630fa10cc2f104321a14302934e91671ee490448979ec23d7c2928e7884330bc420888970516086410b861f1dfe196c4594897873609a45568281112e196c34e869127ce284c5038cc31029225e20888970c8617dc30f88b38ba2344c65d8d171a16149461787b91841225e1cd826911221a4c38e8aad112e20448368815177a413c5e14897968e346c5a14891829e1a4205bc0b7220e013c13c4879a54a42da1e1cc2b0786310a433c3730c9d218e199812886e700641b948358c3e249a0f5c26903d51d86302869089d700643b088e704fe13aa1bac6990d2a0e6c30783750c7a178a188d31d03610ace0e4818b03e5036e1a582ee81b30e140bb40cb820e457a034c25d1905019e7da8f3a80cb18142fc40238cbe150c06340198046429400c40258a7a37f200cc0250032019c159806900ca032c06d831104663532035ce851a8e097c745406780d2019415980db01960c6441a802310c6019c186886706da01ac8b488911a4d01ae06c80cb03f601ac0f94867856601a403280db01960c648bf8d4c906b008c09f883490830e546984837a0661af425a482f8a4211d2409c60913690ace15988671026146443c48138046199c1b6466d872e02bc30582ce80d70e5c3048b9c80b71a7c34b40238046016c44b883680b7008c02d88410cae01ac409882e804719b40118019112e04bc28a8e9c912f1444336406b80d601a403391c50a1919b602d8905112e19b431b88f68cdb218c44b805b120a0acc2879191116619b445a48b380d2019c485835e8cdb19b4405877b1e420f1410e82fb1165230e2808b9e916701a403291c680b71464396805b0b92036c065831900d2019400c80250472471a448c513232d016e39685190baa036c065831910c6036428b805b03f63a3c8d1486391aa23b44488a6111ca28e406d80cb00d2019443183191fe23004401821d0e9a3f044618a7b231622ca53dd261112129865308a3901b6032c034806510c60c647a54a6181b6032c00c80250b96218c18c8239147201a40328c008fbb159c3ee48ed8a3223b2520c577147f187c2e34a39827e2352517c289071d28b602a925294571a4c30b4a258caa4822510c64f070e4d3a50fc64b0c9a170c58a8b32943b17dc2fe82f3269d241e1788da6907b241c41e4a158cee3b023eccaf30fb218b2508c5750412166a504c4830ffd1e6684087990c1927de5848ac293eb05546044099813200124efc2951b4516e62dc861c9367021c0468d9a81831574060499187260e224c5c4a309061354851809e90af138c28144b3879212ca276d303265912ce03184b320b513ae27684eb006916e60248f9d019e3d1c227820910ae16cc2dc8a2490af215c225898a90af01247ce80cf1e8e082442b8238931701247ce80cf1e8e113c10485bb1449255e52f8309151925568df93d70b3d25460b084b90c2d23ee027823891d7140409648df840a0b6c13a48cb8c0a15fc14085f891430e4c1418f2a90af172c8a6476b8972237a225c44b282a16d4019876b019e09523d5c08911d5030625180f9018243ba3bac1d107064f123afc43d1dd11d6632f8fd08e9f0194023925e82db05b43de474b844e43e2381cdf70009155e04582d320b912b66c891051b29116e8498266878332d489c43b5844a1faa1a0c7551f4d0ce61da933e83b308743a7414f872e0e4c86183c103b2053c6a58a1886430f9493c414f8eea430c69d81d906820f041c9814f17ae31bc7dc87530e0e3fbc0ee89e8829f430c69d81d906820f041c981e1029e0c848cf8aae829f0d040a781e10d063a4c84443219f722f420a7c34103c21dd4861839703b20f040a783930d12116c1908a8103ee26b41b68ded0aae0ce43a986b9254612b22abc9ad1502137418e831f16e224b48cc8d4300e212b62888bc2864307641a090c31a760f041908aaf13c2117e186845e86430f041a0815503c21a0c190445b868207848618d3b03b20f041c9868318be2f2c0aa8321a012232a0ecc3410eea0e5c28981d90642078422d432187260e5c1e0851303b212b4268855721160c846ad45578a3228aa256c34103b234ec3ba83970a2612b40fb812d12aa078c70d44ad83b20d043ba839703c2144c22dc1f7025a386a0eccd3b0eea0e5c1c9834107820a4c0ec8bcd155628f47dc874d0ee6276c0ee919c83b3144c0ec8a1703ee04b44d481dd1c350766763815503b223ec4eb41d982aa136499c8fb903b21d2c3a98fdd0e0e1ec44068529030e13c42568485008237442ab87bf0d910d061e090c30eea34ec1cb83930d1e1a341a08bb117fe288460581550a262fdc28c8fb909b21d2c3a98fdd0e0e1ec4406818709e2115c04b83e5093a38ea1a0c3411a760e4c1cb90c318062ebc50f845b07810d06861870306821eac5fe434187260e5c861870310ae1dd469d8513175a05541a089b103be07dc0968ddf0a32365a1a0c393072e430c0a7870310ae144c5d6815517f60f045bb8665132222ec3af875906822a1a42bca1d144d1c0e81183c18eea34ec1cb83930782144c42b8b2d165e28145988b1f1316077c381485787260e5c1e085130eea34ec42b88a114d6298453489470e052286186895711420c340ee83c50ee61c040ee89b30a3225424d9cfef16b5)) (q (ReplayFast.packedGroup 6 0xf0c334437386e6185a1e1c01902ae0adc1d8869f249a09dc1e184f10bd636248a384b90c4204dc16443c384ee183c15b839b0d3e055c9268825072a2ab420884f10a162fb460f83c3186a380c7f48ef90f5e031c57a87e50c0a312422c860c89e31a7c0ab924d18862e1433184f0853f2d1c1ca86a90cf649bc7ec874107ca347c57a82270612498c14f92cf171517ae59a8877059113c68538b4086eb439c567853485e3139415b8165226509c62db850c82af17ac55681570cf61d547dc8b2882af09c455684f106ea055c178853f04e21a7432d860b1b8a1a421bac2710d3a0bc42f58157155a0dd431a865b1f162b5c3a58b288c6b2ab413882f10d3a196c7c584f1a55e3be442a8f8c86eb1a7432d8f8b15de204483687df105231041368374821f043c29a42f184e2145c17888e518250bc6138851705e22f7c2668be485e309c41788aad0a2e48cc1cd8ef909e22b9c0ab84e5155a09c42788c1724660e6c95b860f0d3a196c0a786350a82485c51446358a621a4422b8605228a3072278c6a90f5a0fbc27a42f184e2306428b86aa84e317ac0ab8aad04e20bc431a8bed0e2e30f42788af50a7e139441485311892115c1368f8089e330ac40887df20da1aa43d6853f09ca20a43de85311892054422b85690bc2183c34d839b06ee18fc27883e50736347c90b8a348e2f2fb43598773056e0e6c91493468c6b413c138450b8d523e6c3e586350cc6142c5c042f185e219a610c85f1983e133461e42f184e22ab485a869f155a0f0c51286a9188e1f2c9bc9081189109be1488f7305e21a5a0abc5c704de055c55685eb0be219a438b8ad7158e2ca238bc67b0eaa4c3455e8eab14a519a65f3930d15dd17c62f88d4b167917c632d869d1f1617c423f8aad0cd2055426c87fd10222b3435b8fdd20da203495b92330c1e0e6c31688bb06f20b4c594889501823f92334c65b1f1617fe503886113e517c65f38b41146222a44e245eb977a2c844308a78899f218454c426f84de30946158b3b107e2a42137caad04de0fc6556928287c3182c05782cc84e3430c621426fa16a30d210ccaad2169055e10c8157183a30645479241044a2ce20abc219155a09bc0ab8c210f7217aa0abc26f02ae09c40ac8459228a183c13b88e484e309bc10c897f185109be10c815704de2ab46128c41185e116426c881125ba1f7c0aa9121146217fc61f426f97822ef45db8bb902b30fbc22c8a850f31055e0ab8c1f209e30620abc219155a0f846108bb711f230a447a8c2508b2204493f8f81228a41b41f383f104e209bc3078613099e055c96e863f0be20dda0abc15702b240a22f5d27f18650f86556821907c217ac38b87fd0d521f4c40283ef2102142c62486350cd11c5e6208c2f09b24b740aa8a310bff17fc355c4cd186d17fe00c88ff0d3e09dc3b782b705f2451a2f5cbc1177a2ee426c932087c30f841f78a2524fe31121f0cc2f1882310c61f845919fd086610c83e1232605ec95b92330c424a0401881210d550f8644888f7116a20541f78a2524f230c210cc717232617fc2e382190bd6135c1f083ef0bd613c43d787d3236e2a5c1da8b428bd72ef42f58bb68e2f1c5c448c5db0d811f5670290ae8d834ddc6c38f8f0d811c5e47b88b50432135c93d8814843308642ffcc19151e218459c42198432171e6128a9110c22cea10cc2190b8e145c2668c2c8b8f3f7c2e345eb87de17ac5dc45c7977a0f8661793b71681086610c86870d021a2c1f085770c3e376c34b8f8f27010f8647b8219116a1744208881507de39e42e383ef0bfe055451283e08b8f289461843e19466151c2668c38843308647c787171dfa11d41f087d50cb6193c30f85c72132228a3eacefd08ea0f8434e8aad0faa22ac4488ae9116617a4451839b1df22f82459cae9155a17e430787f717c122ae5568c55116630ba3eacefd08ea00cc34e865b0be617b44518691029e1cba38bc2191f1e1c5c60f8f9b0cc21f5460d471784323e3c38b87d58bb64dda38bc8e7116a3f7c40a45ff87de17ae5df91b7157e1f5210ccaad043217fc2f5869d1122235460a8c1315ce306c4558c19155a1ff43e991e50e2d23562ff869d1122239c2ff8aad11aa263c5748c270ffa1f4c9e148d5955a4a0c61248978d661fcc40d8af69123196c30288908bd708642ff88f70bfe10442f588e68bff15dc30f85fe8bd7174444b88148433086446a865b0d3a228c7a986230bd6224414548d58432242c47b821911aa2414485c61f25c6376a482c815116a0fbc5128faf15e2089c5a148d58c0a376c46a88f7983e346c60d48d58c0a376c46a88e7985e308461887b9144923563028ddb0ba2104440a86051bb6225e44b88b59856346c613489787de225a40ac8b518850866134839b0432235432d92250c0a376c40a8c15176a27d459c4815955a239c61788151841239e55688e7102a2edc4fa8b3a902b0fbc4088a2520da2efc40a8b4291cf2ef44fa8b4091ab0864178839b04d22ab447388d50516085c485890511ed242e95486851bb52416178828b0afe085c2e889050bee1a1432749059dfe32ec68985251a2d2356556839b11ce053c46a48f7985e308461888ed87de2892473cc15176a055471b48d58c0a104446a86430bee187c2e88d130902342a46ac605155a031c34886930bee1c741aa88d5185e) (q (ReplayFast.packedGroup 6 0x195491f4c199832350a698c0310a7a11cc6d249b993ca26e2621c4691e0505960b28c431f29349e3268d23888e143268bc469035133fe917803108f5330e28093449977307455d45ad8b5a4f8265ac5251ae105266f981491bb9170e9f085c292ff480c4bf8034988f15dc7854c458062105a4e1c4d109962a724dfc9bf099a270a4e7c4d1139d310e23680e4987f30fc6a74c4180ae105261fc43d1ddd30ee02a8416986f03a40788d9e98673acc6d582991dbd30be15492e683eb43840fa4c2b80720012614c0f103d930966b2843f1e85306e60d91a49847359421e8f48983b2a8422c8aae86eb14ec1ba4c1ba35646d260cc43f1d2d305e1768628982b49ac1ae4a618e4a099a2afc5410e3502c63f48a608033157c9dc84090a92181c978849f009e00649ca80b101a211f47e7410f959a14ec2488277021e12e423b8375006205ca2d3c66d07c20b9c37941698b4e1ef423381690069304e049808f20993016049808f05992d062e58b4097f70e7483344bda2a212f41674be7881200925efc60723764d9a5e7c4e304892f260f1919c95bf077c56f4bc18ade3c2a5dec66d01960f825dbc2cd245a0b3a5c9c08322a244dc5c94bb58abe25045d7c127024a1fa24dbcd1f0c6a04da135c26b053d252e933894a92b3256491e89b718090f7676883dc970f425c18d44eba1b213aa2f5c54d0bd51d260158748948b129c5c349b381f2291209dc0f10275142e4d9850a89f7172c984411789f6045a06cc1d101b12eb60188d7c959b1a7c52349b38ae62b32483c089136520061c0890689c313846c544f989f220025cec65925711a9635285f89723195435447b981921ee2238c4e508e12df61748b7c8dd710f4375476785f61d9a39bc4830e6d1d2600f8748802306ec0084b8783764502125c25f049500260e08008970b18149cc46418cb21902522c1bb2085288e30090ba8e9748ec3a545e787c2179c2604959944625640f18a449297252c5054b819e8610e47a44b77815a015424f4af98c9a2be48734b718c9e339427d933a87e30ecc1d883f0968343dc989930886371dbc34f82770c4e21ca15cc2b906352a1e52b8309150d2cce3408698965b059c01a4b1f83a61a6250fc647143d2c560b284e515b2481a215c053006906ae1cb81670e2e06bc7db81ab014615848b3842a95bb14ec56e4a7994f20b1a584c0ff05952be63ba82b695e715bc55644cf8cbe133a577c4dd0a7a14c2574c65d0c0e2d5a178c69f104a0bc256ec6491b8e09da567c3970e352b361fe939e958f188423a4a979ec62a5a561cb8d02552afe01a87e926052af629e912e875b0ffc1d64aad88124e7a08bc117173d22463048890953f16442764a9784aa0ba416343ad8ade103c1d64a8f8cba15c47074a7b8d0206b2484c2551fae24224f2c95b03ba07844f24a79a4ba0b2a530c5ff1e151fc632587f094a7187499985a08fe31fc42cd4a47876e1a6251cc4dd0a19059627281649463197c26f864e875b197c10c87f887570eac1d680e49453053c1664a13858e23ec16545bb8c9216ec2864841875e2102503c2510b851896313862501c927ce16b80fa938b04441ae498f8bfe13b2411c393104525fe2738854924f0e5c485c0af0a9a06b2482d21b06c123fe32a905291ef38c47d94759829e1d6247ad13b0a551f363e687df1335133e26e885482af055c28984ce91cf187c34d48e59e9236fc6c08f4291ab034407081f2919f08841118b409177149425648b5916a120c2408dba916b3d042438dbc86230c440d747eb844e1faa459ca4708290f861cb83e09157449416348a9a52a473a44ac29b14a5215e0e892f6899f430c62184cf168d006600c885689db0064276477180321dc23a3c0190e8d0dee00c837a9123006461d471580321c52238c01908e1200600c88008bbf00642ef474980321d22439c019228d215600c9000801b0064006483f80323a2240ac0191ef903ce00c80f28ff300648c247e9803221ca3dcc01925411e6600c92048e97006497e4717803235fa355c0190fd119a600c920e8c6b006493e460d80324aaa2ffc01920a9171e00c92ee8ac7006497a450b8032233a271c019222910ae00c8eae87e3006478043c180323a9214fc0190ff107be00c81ee81cb00640724035803200d210cc01909c505660a883c082af171c0ab821902b21a745949311249a2dca0acc159053e086455683f10bfe10ac0f08f3288572cfc4308a9287e320745a043c383ba0f120acc2190cb6055c34e829f16ca0f0c1ca8aad02b2205c354867b0f623f643a083f107de492c94f8b3e87e32ce4573822724c63dbc9678b8082b3086432d81570d3a0a7c5b283c3072a20940ac881d167105660ab88ed07e2207459e81590d4d0fc61418835259a2e1c9888b428787196c0ab869d16ca30dc2668c18853f145c10ccaad043242d45f6421987e20a7c1e18aad043230f451a88170e0e1aa43d681e1030642240a88f3518690fc655683c3216a17c21e1c1570d3e49341e18bed16e64b1c59443c38786151415b839b0d3e2ab4746856287870a7c34f8157249a2ab41e18be70a162fb21e1c2b707362ab410c8a350856272a14fc29f0a9a151c334429f87e20a7c8278bec853f0fc41e18219053d13c68d686a8853f055c4128c3509b22ab414f43f182ae20941f88c2e8787) (ReplayFast.packedGroup 6 0x186e30d845c8b4b373c2148f450b4a3bb26e0cecb1e520a6c6e04e85846a333455bcab726b50866093821895d30c1c7bd4ab7956e4d649538ac8956f2adc9ac8b0e8e2f0e5457483af25a24b340b3917d0e2e0a2413f80dc957f197455f47178c0e1fa498787168d4b0c744c8415d8c1215c4013828304f21a940ae8e84a03307dc6f650179f5e305a80ad0711d41204e34e8812a023077c99c49e7860e090c4f392c88e7f0c1439f500f9afa3b1a806c3070e7d0fae31e83ea8e7f0884980873f21f94026326900798360d242865005846208bc01a460d8c1a051a800c64f1f52047c40a407981e201e250fc66f168d02fe17b9355017e16cc1a38a1e84bb0b5412e91d8980f121c5d1c4390d9a1e0482c83c906fa0fcc2d18ba280c3080412e806105aa091a4f2c1b1035a044c8ca495b92b627940ef8c06997314640419003019a00740a3499b8b924dea319c05700a22eda136c26d260232e44cd45e78caa18cc92087fd07ca08743f285e69d5b2cec7568f7a9ff324e432581609fdf100c13c4fed87de495a7f4c60723dd088e1118a769eef19747bb4f91890e3e441be4fdf819e03341dc40ed81da155a7edc21d21f12a668618a989fab2e3475e4fd1894612047cb4fcf87063a9a7e6d0410f0a12c49e68d2a9f970c1c186897a9f6f09f416642bb85760c4a0d0c1a121cd10865db8421058d3ebe07190f09ee706c47b981ae883f107c5334c45803a31127d6d15b08e93dde3038f769f570bac4514be584b241dc4514a1b9436077c0ee8be49f4f174474f4d6180ba018c6b049c5874604a42ff89c49f4b1a0c340806f035e07248c04fa3a11a261a7aaceef09623bca4a2c8b1128a223c32c8f549eb33d641654eb18b9219e274aceb10c563a524afc95f0612259210dc27f04351d1e20383f90e8e138a7d0c2cd01960b3a6ddcdbb256d3e6e32e86490ae624b2285d235006a08c4285492d8bfe24b401a474782863c843a382549f331824118840f24613e0e3048575045e167a584c64923d2086253ccb0914f13df67d48f149ee707245334f718cb61a747c54f6b865e47fa7b3c7db09c511ae272846a9ec315b480e446b8cba15c42354f5f88122f7a59dcfa5260d12de32b865916750dee25b837a8b3716642cd805709d910361fe840d0bfd3d6e2eb807f27953d065d9930118213cee1c992d09e0708747814e079fb60622381c0050e060a6c703497992d20fbc4b5486b90d625e279ac507194125e64af822512f13c86197932e9e3b0514995850c9e330e8c270447ba2b611ea78bc12510cd34ee2a58127145a4d8a234c469098128761138d3a88d711ac50e4f159ea6226a575c32b075e2baa435c22710d512762a48c4307f611a4158849c8b170ebc2c54f138c9a13b2787c04b082d3c362a680ab23d93c2614083e09e0f11a401a4f03815e0e5c301854d177a0f843368e4d035a09f41408113063243248ac849e8a6b05ac29a446389be118a780d2371fed3bee10c88669dd31dc46bec03323ed1d2e70288228d571aac1c743f18c060e4c1418595015a029c621808f0b8e1d2c6be83f11c0a11942fd4ee584d2278a768c31d043a3b4276dc5670c813ab630782691d592b3634f8acc9dab053c1cc497392e62eda566cacd1c0a1a52768caeb1fda3b3a0b2c02d02c91d7e130875e843715ec10d4c438afa310a27cc12509f11ee62a487b88ebf12943af4e1585ea26ca5c2c61f04ed273e1418b851d0a273c00e8021004a3b1c3258e1512713b1e0b0895108e93b0e30788229d5f4e848ad455f872e157a755c395259924b60a1892c931703bc4c54973809a25ca751c53b1b5a3a8a5d7c1451c090ffe3248baf26c502c620783ff01610c462a5801d024e0c424aacb8d12a9086e196821a9d4b25fc01a864d08621432751c53b225d3a7620383f90e2d3a5e1ca8b188357171c2a580350a0206aa749c2890cd13a3e1cb865d16313a362e5930a9d1704141674e898c120b3a352c39305061a9207bc2d7077603da742cb8500a2165251fc571147e37de2d88f8f11f925ce44d86ad019e0a42482c90522ed1b9e4ba895f12e61b9c4b145238b56148c6cdc83d08aa055a297c52f026d31f614086a492af37dc4ab436198fa366c1b04e79a736381271dc6e51f8a0b2a46fcfd520ca237a71bc9e108b2274a70dce2d22de17ea138c64904e21a6a6fbc30d1bed1f363e6900c9c2b4f240ba44bf9f5212fa702c6230c42039258acb151f290ae602782b89bfb3d4c1374df7860e2b926fac9471d3d377622b81a897cf088c69d42858ada0554142453588d614fc29a401997ce00626e8cc6307de315a6e3c6112039075607283b703a92dd65ba86a89b8b0bec9274dbb993218a26d2c6490afa10542814da38bfa17dc3118f04958f2b1c2fe4b15a48e2c526cfcf83047a1a5a6cdc4e9210a1a624e7cb85009a16524dfc9cf137d1b1601d86c49b2f1c0c6fa4a0183c628020b4cf6702d13646499877511cd362e29e85111b6528060ee8a009aa335446c581e31491362e4de8d51144d36266248c1f08b230d26bfc3e5236d35f61c481d1071d356e2808d5a9af338b489e85f69ae33be44de4d479a8e25720a4c1491a65356e0988c3a9a634a54499489ba72e0b1a2f8cf6b0be111b6270853d1a623694236889a9aa3077c0ee8c0a9a8f27a40f089bc9a77)))) (q (q (ReplayFast.packedGroup 6 0x121c7788eed0686458a2aac06d03ae16b482c90751ab2248470081111b1a0f264618eec8183018c25385ad01ce3bdc3158ee3020e3a1c1e48ef1079a120c26a80c10f461e842d287930c350f2677b862b1dc604140838063079218ac77181071d0e06ec25385ad01ce034430c8f911dda16943d187c309aa155423f86c58a42458a2d2c5ad20b24ff21e4ce870376021c25385ad01ce004482e86bd0f3e416477a84d508fe38042d280550a020f4c86040a781b23bbc77981011dc6029c6078ef1079a03fc74381011dc603f46a780631de616b430786c507923bb2362c4a7007a3f442408e1d0f461e8406082630f021e4c16983f30f9a363a1e4cef1079a03fc74381bb02023b8c03184a70b5a039c1e48edf1c46155a1e4c0511de2040407e80cf079210ac1588d37046e165c511442b9a9e30043628eb287930f3425385ad2351029e07f8e87037604047718063094e16b407380a70d7a1b1c83a87850f4e155c21584d50c563b7c1e3847f0ed63bda053c0ff1d0e06ec0808ee300c6129c2d680e719a6029c26a862b08fe3bd477b84491dbe0b4c2ab83c920b210aa224d15b0ed50f260808ee300c6039c068800f079242e4776906300a211345d3442b8b5a129c21240a781fe3a1c03184a70b5a1e8c3cf9059014e475c00840a782023b8c0688cd305b20b4c77b8edf0be6029c8ad8476814f040477182d31dbe0b6477b80fd014e353a06ccef3094e2db406c8ef107b210ac6d580fd0202353c77182d905a62d9477b8edf0f461dac83a80a7814e123c6908eed18020e42215cef316da036477884a708561b3436990750f4e2d947718107020a29146a7442b9de62db406c8ef107b203242248d4f020a3b8c16c82d31dee3b7c3b585f308fe3efc1d2853f1d6638049b2820b0855112606c8ef1094e1efc771810708911efe1ec85ad05b20b4c5b28ef71dbe1e8c3b5907508fe361417e87fe8893036477880c3094e16b40738a450d7a1b1c3df87a7089129360bf8e5c948b01b42d68a4c81b3129c2d68a450f461e8483a87810f261b2c06c8ee30202041c0828dab1a9e29365268d5881b316b466982d705b20b4c7758ef71dbe2ef46d58483074a3acc10580d91dda085402b8bdb1a9e31dc70040d99b9a3ae4290852502fa036472e4c7781a203241e88445006a10d42db8b8c97b7393c6c24bbd81fa353c77a8ef70b5a0854776803d09020e441e58d8f07e6098c3e64a458b5a039c26a8483090236ac77681011dc60b645224b6d9de6129c37c8dab01fa040407f8d4f1dc62db43158b651dee3bd477882151fa23bb25b6cd4f1d0e16b40738a4d16d92d962d680e709aa11fc5b24b6d80ba1e8c3cf90750022000c03a4b659f1e334c3158ef722924b6a37ccef3094e16b407380870a1238cc02f81c50df1291677b82151de927b66a7803900ba3b8c04384a70b5a039c06784831316135470e8293052e1e7c6008edf0f5603ec7828e5d070a3baa37cc7910db61e7c29084d508fe120c37c4819842a303c77145ad8b5a3bd237ccf8f1de116b65de843701a216b410a85b113da38b4779810501fa040c45a8ee31b563a1c5b286c90f7e29122d6cbbd086e03446698ef709523bcc5ed8eed1c5e0f4440c85ad0a1238cc02f81c516da353c6078ee30202041c6d58e871242021c2ae8e010a0201545c68c5927ae3bac0be82e50df1316606680cf0192171c2ff83b8981f18ac77b4b6d8952039c08280fd1dc636ac16c8087208a2db25edc43f1a9e04143158ee2977b10dc61f8eef08724ccc7764ba787a61dac23b84151dbe17742cb82031d652db60258b6508fe120c77883d3082614047004b65874a3f0c7594b119a423b7a55cc8c30875293628489208b4b353c6ac89210a12169477749ed9a9e30fc21f8e2f1dd9275e4908f2f1c0126e6508931292a7275c0f0895292b732bc34849438cb61a745b245358a6a0372379cf83246a173c33546ef8d0649d476a4559846a0c4c762452f8ab2405c6a6450b92b626e2234c56d1b8d0d662ff8358848b39e4314422b8a1639341cb890b022608ac1f093931d7908ae2858e4d072e242c0898469012202bc32e8245200a0ff411584c122b60e1c90f8ea6848b142c72683971216044c048866d0a5e45f43f4824507fa00d413f86ee8a5f19b417383970a16242c726811308d219740b5852f0de51bbe8678ff68a17142c37784690cba15c45c6446988d215c48f5939b200a3c2401a446987fa11a2377c9ed072e153405781af0a164e6c32e857112860484377450b8c123a3c2a693ad22ce04dc4f6847d149a2b642854a4d9a3e165c5de49ed806600c401089b6928740145de4717981e37745ed8717149a250c7f88c7703c22db471e81511e764c445d3470983c21dec38483c51b8a482a4a1cab916221c5c5268c0f060a250c1e189ec92872c445b682210ee61d3419d471796da31ec7f88c7718b240846ee8bdb1d96250c5b6867b0e2e1d5484d8ba6a0432db410e8ecb23a1406e10e8f7a9fe32db484f8c0f0b1e0c3455c4f458d0219fc1cb80a326fa4f8a62cc4cd18b13ca632b92589c0f426c0ef8e069d9719645b64ddd9a962db263dcc7b10c22ae26cbc2691bba14aa3eec22126091df632c901d0c7a3f9a37cc0f1204d12161e584850df21df404e44f789ee105a330c6610fba3fc2381c7031b2d) (ReplayFast.packedGroup 6 0x4444eb835306560cb41ac85091dd604cc094812f078e3bbc7aa8e5d0a0213e4044843b084a4164a07905d1dbe0b9409e8ef680030324066809f000236ac07e801102fa01d44eb8e01009a271203ac0011b5603f46a7805d02023b8c779809f1d0e06ec2ae80c1094e029c2d680e7019a028476f807505260ac4600807901ee1af43618eeb0e223f3c0f68e5d06061eaa050c05d037615742538d930aae1c4483a81ed061a01e203ac0011b5603f46a7805d02023b8c779809f1d0e06ec2ae84a7014e192c32680e7019e334c10b828b14420e0472e8eeb01120eec8124011800236ac0808ee301fa353c779809f1d0e06ec25385ad01ce0044387871120ea364c76f8ef501424dd49ab80751dda3acc01b8597056208da050c0a7000236ac07e8d4f02023b8c77984a7013e3a1c0dd80110e22364c76f82170856046c06680cf13ae3804195804d0516028c0944011800236ac21581011dc603f4779809f1d0e06ec2ae80a701ce03344d981e907763bac1a989d680033bcc04f8e870aba129c2d680e7010e036426a87a10f3e1e943658711038226cc04e8001007e00e40088eb31a9e3f1477182ff01410706700809f1d0e0304066817d02fe0f3206cc4871dda0304068847f0906458c778409f9c02033406780d1053e36ac0818d4f0072041c0608ef3014e19342d680c919a6045436c8e5d0382036404f820d0ee20f1c0e38f4b047208cc2c1859705263bb424382c10f060fca0e3c0a7013e083406680cf01a20a7c6d580870206353c01c81071dc63bcc25385ad1b0a388435f82d705b20b4c3658eeb1dee3b7c4008381051617cc1498a091de1027e06680cf01a20a7c6d580870206353c01c81071dc63bcc25385ad01ce30047598d851c420a6c35f82d905a61b2c77b8edf1412027c2d28ef081b3041c77180cd019e034414f8dab0206353c2d6805300aa30047598eed1b0a0a6c061d0b105810306053864d0a4203040618e5d0a661a2c347853f01b236ac0bf8e871c02040c0838ee3038e014c02a8c011d660b3c776829b090e29520e3c0a70a4203040618e01022a24cc7cf40d9814e14840618933018205f4700811527b1030e060817d1de6129c05380cd023e1dd40b98eeb070e0cac0e38edf018636ac07e810101fe353c7718e871b2615741dd871113ae30a2061c0a7018205f43ba8eeb023e03340b9838705ba3b7c77981c7094e039c0618ee3020e04147438d4f0aba017437c940f0aaa3bba061c0a7018205f408f80cd02e60e1c76f808b0eea3bac16e8ef3038e0bec14b80c31a9e3804023886281873bcc25380a70c9619342d680e719a601b402e80391c42262481b8c011de2121c8008eec81833bcc25385ad01ce18346d5808705ea3a1c08181071a9e3b8c02e80390182036477780c30a1238cc17e93511cba1124251809b1dd627cc36442fd8072017404386f7207241d436791171b0a0bf404d44a3814e1dd40c58e00818703647778ef3038a142471940c185ea3a1c08381030c1a36ac77984a301861be44f68eef01823bc2251c0e70b5a3bcc253860d1b560bd474381031a9e041c771855300721f0c3e090750d963614183809a85eb18346d58ef3094e029c2d680e7019a075c2ae81bb05ea3bac25183431dda154c3e4871303d2380422e89208687121c8f88eb885eb3bcc0dd855d03ae18346d580e705ea07a44d983bb1dc604146a789210a120d0c77742f59de606ec2ae84a705e9183677984a7014e033408080ff1dc63a1c2ae81bb0856128c77583bb1c29128e08d938488573bcc07f8e870aba040477180fd1a9e16b407380d11c6624843f6870f0e1641d47e6937508563bbc3158eed1c5e16c477b445d889e44da224c0a70c9619340678cd305260a5c5108ede8857353c2d68d5900f236ac0808f4a8853128c77843cd8dba3972101cee31d6610ac85883a4814f034466980a701b23bbc77a80ed888e141447b40d99de6133406c8ef1019a033c068855d1d0e0a7c6d581071dc603b4149829b052e3acc76f8d21181d03b606680cf01a21574743829f1b56040c6a781071dc6129c2d687ff0d9a416483a8bdb085636342148eed0b46165c22685d481b3157474381071dc6033406780d1053e36ac0818d4f094e16b41e680d9275e282206cc4830b5a033c149829b052e3acc76f8d370bba11743ca9075060e3612053cef3094e16b406c8eef014e36ac2248e870206041c6a78ee300720304778848313da262c17e8e1c8183040c6a78039020e3b8c06084a70b5a039c07684d51c3a1e8460086cb0ffe0a4c14b8b1081db041c7718103010e018c25385ad01ce034406680c919a611fc24385a522923bb476f83d322c60b4c23b85dd01da1cc483190c720ea42e48ae842b038238cc02b8e5d02321832076c29705a6018c13a820303fe005475988151c4603b40e081c51cba046471944498182021c03184a70b5a039c06881bb0892004482e90b90f3e155483184d51a9e11fc2418487020a3bc47768ee300963bd42288ba68893030425385ad0686353c0828ee305ae0b4c7758edf08921e8c3d090590d96186c6ca8ef08c37039c06785f30b4a0e94759820b1a6e04f41498385149a02822d2c47f090e1dac1e98eec889316b40738cd309aa11fc24184491de10d0e0dd84a70b5a039c06885550f461f0c26a847f0906)) (q (ReplayFast.packedGroup 6 0x1c3c83a93750026353a000c0111b56066474381911cba06d4044817d00ba156c00480f903d21c3c38990750f4e00047778063094a409c22e8d4f187e01e49ab808106023acc15c8ee28003000403393c11a9d019e0088dab03323a1c0c88e5d036a01742ad800902fa03e40f487130f4e1c3c83a81a30a8e0004036806700f24d5c75989bb0d42020415c8f4b088626aa040c47f091e10a426a406787a200446d581991d0e064472e81b500ba156c004817d01f207a438881a3009a023c21b8ef50a022a5499d830f0266242c07880348023004477680671cba044c461406780ce3a1c0508d4f007203a40088eed00ba05f42ad80091ade1c3c38690750d96356404e843708fe2612033c0a11a9e00e40088eed00aa05f402e8009031639740408e33019a02cc033847f1ca9020608681bd001202046a7803901d21b24766809d1de211fc1e98e548143004422e8eec8023028407480eb0022353a050c17d00ba156c00080a101764d047778437094a0d0a050c17d0012130c6a740679ab203a415e405d8002019c07b813d0012017477693750d861c4474380f902fa130c6d581911cba06d40f4855d1de50176743805d014238ca02ec05d08823bbc227813b1a9d019e02e8437018200240778eed00aa113c2208d4f1dde03ec09581fd1de6042c71980671a5503ee6a78eef001206646d58d590d7a02847198fcd1de503be07783a71a9d03be060812d001205f40cc80ee80bb002400080fb1dda4d046a7805d1d0e4dd435e87852082363477785091c66442c72e818b0555017602e813d818204b202ec0012682353c07d8eed001205f402e80ef898636aa02ec0ef02fa000402681911cba02240da807f01f200240008d4f00ba00f49ba81e70d7a1b0c38881e9098e1e44168830306323b8a07dc0fb018231146698b8d0b1a3bd2099ccd30b1a2e3207dc0c1173d03c636180f100ba022400480011d661d2424c82151dc63bdc18a84a905a2445a060c511018103de1858d4e818303dc28980c081ef140477680ef09de002400093411a9e00f49ba86bf0efe0fd42c1815681df000421c843f1dde02ec6a740c18a023bb400484871b5645446a7843f014f263491c89ca80eb134c28f4011874e3a1a004c01100123804020c50f025900460088e8703ee002600480111d0e066470040099b5600447438009039239740608e3300823bb47008501021a073477580a700ea017c077812d02fa35540658ede81b3120c45d400980823bb405380c11c66017c6d580ef00223a1c0008cd31c0201547fe8eeb03e6299c159817d033606742b08e5d0d223bcc08684a7001235547788edf07a617b417382af0ac60a3a060c0c11c0103366a7803900aa0f4c1e88ef11dde30fc9498fbc818301040508eec817b407c77440b38a1230fa053c0a702fa00040208eed0f1200447438e0103363bd440c844d1a9e36ac7778c3f01662a542ea83d30b461cdc77840b39dc636ac2cb85931d6630041678894814f00040208eed0f123b8c6d5862b1dee3bd410a8eef089a38046618d5b08fe165c10140a18222230a020c001008210dc21f80831a9d01066d5809f0082004474380751a9e121c050829305821b4c3d38f970ab6107a050c0111d0e3ff47758d4f00ba03bc0438001014205f475c80a70d9102860088e871ffa3bac03a8d4f00ba121c0778087000202843cf80a7862a0b4407d8ef281433e5c2ad81f48083027c6a78dab1dc602843c0809f1a9e3b8c6d580a120ea2f6c82c848707ca010404a849711e636342238eee8143121c36687950ffe0e943158293052e3acc77b8edf04163484179828d1de21774a1540419dc6353c243804120b241d46c28bdb180238040508d8d1dde334c3158ef700160f1c27383f30b063ba2050c0310c563bdc0058d8d1ddd027e77a800102b501d62538ef2802300040088d4f06163802009c0011f3900460eb806d1242142403a806d03ae3d5477780111c02248408880f10002334c283909d002636ac047804d10aa1fa45a488c30a22144c776843b007a373c3c786c700ee3ba47ad40139cba3d54777817f0025026e499812c80eb01b40eb8f5500223bcc0dd8e0112420444078805d000202440e7929515fe026c6d5808700ea05f40ef921b02e63c6c29083ab1dbe1b6c2a982df0f8a3bdc3d284b9187e3bc424184d4813702440998191017a0eac8a986ac80eb3bbc009c1111186027c7768dcf0f0e1b2c75c401180da075c77981bb1c02248408880f100ba0004669864d002236ac043803900ea0d4c195832d1dd6230c776809f0a123bbc7aa80a100263974048817b0aa23e540be816501361dc46198d8080273bcc0dd80f102fe004a050c2d120ba41646e7409b810e0a2c09e82931dee026c1729044813f0444461806d0a1210ea03ac0111b5601b40eb8ef303763804490811101e2275c88892950a12037c72e8eef1eaa05fc55c801387923bac01c808700ba00046e7878720b21b2c82e809b05ae0a4c18a8ee28023192c03681d71de606ec7008921022203c402e800119a6013400881d3039e3974284801301661b5c56189410a02144421d815680273d5477780891dd60134047800102fa004c10b8035078e30fc212905920ba0b5c1728ee31dee0ab438c40139dde3b7c6aa940f0026416461f842480230134047864b1242) (q (ReplayFast.packedGroup 6 0x2f3484487b30ef626a45d88e0d2339019e53e8103177626a40388d2922a24efc03341d3820e2eea0e7c1030c124bac56941c181fe04b20d0c0ff013e18dc59240ff8a2603fa087cd570cee3572083c4cb1789040e5e98b2510c229f207fd0c317ad026e2e48bf08073430c08781070136145c01c82770c1e189c34f93790d321dbc84b84e521ce05440e880e501fe4d1c0eb829f039e040c0d08399047a00bc00e8f77047607043818ad51c722b22081c517212e00e413b869f0d321dbc313810f21ce07449a380e5020614ec298810715f2026c248837f06ce3ddc655848d0a45073e28b869f021e026c29d81cf09222cd41b38caa839f043c29d84e50d3e00e49bc82770c4e425c34c90e703a21dbc9a3829f0c16041c07280ff210e1bbc16541c19432289c5068a4f1496280c184822704d9043e18b80390ede1a7c9bc83750d32041c08781d10df60dfc73b8add15f2026c938912d1955041e5c38038813700e45c38039013615bc57c8a310259026e29d9365007209dc461809b15f204a409680470cbe137c291409b85e21a7c9268039268e2e1c161809a81ff041c9a34039a68e425c34f80ff249a070401c85151d45072e1b68c14838309dc25c831681ff0adc0e081cb039e033c06880ff1fbe145c13b8629114201720e7c1cd212e09dc07982f909720ee43cd81f28397425c15b8faf0781070618b81c104ed071e0c6826a8383197484b84b9038207bc3148af90ae24b6a0e0c4b9212e033c38a41bf88fe1c5c5b581bf255a28920dfc4cb02ae133428d8b66837b31c41128aae83774c445d041b59c0a0dca078c0f115a1068e1128976833b0db42c5419b8e5a1a745f2818b86961a620bfc677000105961b1815b97ca0352066c69d250e0ebc1958360819303244cb85170199032633380c8827f151459a413da54a448a099c65d0ae205748f5822f0506345c3cc412b9c6e27ba082c32b120903ee3478389071a0ccc9b640f78ae6167a036c86b00d903c61118ba481df2ab420493b907fd03ae2b88161045e08c49ce8473006903a60268113032204a206ac2430001034e32a8526819b03244c9851909a22632064d0c3132d030601580930036025411d86050bf9027e5aa8aa50cb22fdc99e809f17ee1a741cd86970c1e2a9405dc30d21f502ce32c81ca814319641108b3b03d63dea04fd0c318c50206308830d0fb101ce112830d26922982036c983132a08844b8405da186255c11a8ab706260db47604041956a302c63c8b0d17ae1cfc5b3403983de09dc17c82b6802b00e40368001067a010421b8d65010200546df809f1e2100e6036806300e63c8432e804f0fd222447fd85ff213a0d7200ac0810082359403692f300c601cc000833d0b0610dc10590bd0e8e36fc66c8f430072361461791af0d7a1afc7938f4d20661dfc16a824d048e00541f9847f248e1cd402e40818102018c32e80a1041e083484e40a180e601b479092f300c602841188f9b11210286036804106263d2a040c06d00823d2c0398f210d462244189407380da000419e80410122024c042808f012a36fc6b28f111e9a39cc07482db00e602047208f51037a0434591409f995a3612039c04100da4bcc03980010102142402e408181ae035406980c900da4bcc1224073812a4e6c06b809310ea24fc7a58c17237101b60318041086e082403685a3085e2d0419e8d6100e60244049808f012a36fc6b28f111e9a3d2473980e9084e12ac3c590591f6a41a472083571e7a06fca0740738cba01b42b7806304122d040208e0f085e138c22a406d80c647747a380d504121d1c7eb8fff00da4b8c2cc406d80c647747a380d504123e6c0298e1680c7146420090c300c62a8428a84cd1569018e03192f308c219742b78519218601b427d82f71d1a0fe4040864d12fe09440398041062613a446183691bf2382c1318d2881031fe48b040799a9a220403c406380e60c4c28c90c30102183c03980411a9a018c34b82590696255c79340638a32430c036867f0b4228441b68062810301cc28c90c300da010432e80811a9a01e483b8fd7003e00bc2ba8a110426177c327867f12ae1a641a581171c150206039831280f33ce46ba82631db901ce28c8401218601b48ea8041246a053c8c1937b0c120f94203840309c615942b78717152e01e404b808111362eb40398abb15423074308841b0bc1020604b8269055a353455d8aa125761f9c3ce848908ae30742668317156901e63049235029e4dec2b78a97218615948ea82cd04d201cc55486571576371c38b407386da4f2a036c093011e01b43048a2880db023c0498fbb00e6223a020c13f0081018e3a3825680830104031844f0b3a168474685750cfe3f5c935869680cf053c74440638dca010420090c323aa1464979871700c63e743c4859d2306011c189935f1576297c3088dc111c61c0a031c717019e0344082862926be018c5508445248e22d2020c0410b724bcc0248f9d0192033c06887e9089e33642cc862912050106227804080c7027c02ecf2d1ea101062dc813f1e42336401892f3009214643728f9d01a21f6c30486fd08ee1b948618717013e22d455082431729004e32d85911fa90046290847c800300047004009a18617c2000c05d008201742ad800902fa00446d5804d033206447438e5d036a000477680f903d2) (ReplayFast.packedGroup 6 0x152c97882388687144c28883431e1615c4623836d0bae385a1a1cf0b188e0d0c288850f0a260c5e2be85710afe18140a7835b00a6011c0268127145207dc2eb831686b700d4714812883bf05c4064894b03be28121accc3500f22d1c5e18c3d202228d21a1cc470a26072a18cc605029e137432f90dd12720a0c08980e90ee228a218bc36d1ec64f2c6fa4315951a27f40f08ab48397050c197802f03964f4a185cd511a8d083e32e840d153d04269408f9502e5018e6d382ca802b146400a928500c60e6c9cd90c311e222c44698945029e182414d4063802a018c59993ac80c7146400a90c3126e13344874015802a018c10781090b3e0c0633f8698821300540318e8d0a320db4107857502123f5c34d420f802a018c13c851907360ebc10786091f0649dc180420f86da430c1074301829e1082107c31312ae33a44ab83011f1a49b2031c063061619741078f3506160824196851906da0d72185c01500c60c2c18b8cd90c0243b428c8314862f19742b88f34862b07040e5430b80c60ebc32e85190a220c2c707839b062a2afc4c7864d06a610b42864315a3ce087411890c30601018e28880630a320c2e8f3821d0616207c06481710d661dcc401866f166e2b6c564430b8ade15d4118836d1f35018e1858062861f1a0434186e8861708c4189851900a60db486189571c150c0e84e835a80c7197428c806326060c7410e851123ce430c359867b0ee61d5419b80c9166e29c45e4817080c7197470785ff006a082496540158a32005422680628603255c3fe8f8d0dea3d0457240158b2e0db400a42ff8ace2f9a17ecc0705810bde10488fa85eb0bbc8f182c685e7046c90142f1a3c23af2173c65924b50b7e69f843d1cf50b764fc8a2513f50b661768faa85af085c183931a85a7090c5c742d185a225244bd81e113010b465008adf13fd0b0e4a989b0857b0fb483541c7860a01c40f182670d6a42a20c6c1c7031a235215cc56714390abe05382af0a2e019a157c0a709a20aba159c3970ec10abe28c8078814f26b495f8b6f135901e603c80a682cb088487c4079855e01e44e49193138e0cf40b28012855f26bc157897d0612032403c89c902ae028400942af933201e44e480c915d6352c4d1429b8cb2163c87c867b05f608743b292e1058d01e614d807912fa26bc06486590fed0a6e54280a680f3055c03c8013135e0c3405385c9138e184431687f31eae032203cc013135e0c34053865b0bba0a6c4e3856d0c2218b43f9874d0fc2178c13480c9083a055c1cd860914a601e410e8fc1066e1a944d140798c124dec297864916fa01e214dc157014e096410e881f0191004e14d801312e20acc289896b12f249e44b68039055d0ace14d82b30a2e25ba159c65b0192004c4b8869d056617ac7b8896300da43e2159c55b128e259400989710caa3cca155c5690bcd07262a38ace80270a6c28b829b0026173c15c896e80270aac4b5829b055e181c159822b057a25d48ea8cd907ca004c93c896d039211aa15ec2af056608ac4b782ab12d6195c2ee80dd0ffa1f94373921d0573134410b42b3855625ac32b829b12ca251c79942af8536146410b8969099225ba155c5130537430c4bb42978cfe3e8403741c99b9214d2075d39b01d5071e0e481c6851f1e5c4dc428d87aa13da145c11f236109ee3028fb684db073478e426b8c16127211dc4df047509762bd8a0684b315bc4cd425783a23f3a128c0931d2509363028c7c848f114425e42458ae2369211eca3f1b0d08ee018846c82d314fc0b4423791fa0172111c60b0c0e017210bc9671532145c5498a831532299434e90150a262a4210ac39521ba2cb494e4203807620dc12e41fd872a0e220fac6590d52088444541e98662284a0f3cb1b174106ce2b6908e82e307f45b182030d3a06cc0f48b6114da080c10a86a702e22d34598830d0f9e079a0d9c2150d4e05c459881f503662d820facb31040607f45b18a6d061a1a7432d81f5114a18248e98d2f045e0f941d680c9013e085c3b983c314160e5c8c6927916b5085e45281f50c1207f45b1820323a608bc69783ad26ba027a10ac20303fa464c5b1417183ea182c598817116ce1a74536830d0eb208520b8c66f100a085c5c88b6082df137c2a484630cbe0e4c79d92cd249205c40b7827b0f72039210bc1fd16c607d4115860b21862d9c69785c908122cc44a581f7134d07f60fe8b3114da0c342898215813e195c9ae8ae11f19084e10e8b748407430c5b341fd9a362d9a0fad0c316ce144c04f90c316562d9a0f9c36501a907b67028d0683d73dbc0f58af683672d342b481b3228a120447f41b3969a183c0f681e711461f5c1cd81b314d907b65a68b670ad207b428887d5013d07b659f8d2d225507a61b18eb083cf160c2b4938f2256027c28e815683a7197c57181cfa7420cfa0e0cd270bb103ae075815c80eb01d40fb41a19f96257a083c9d924f22782081c45b1f8103fe183822108b64b62033c1a117ae14640338bbb14fa03fc5698307135201c413387250e9a0cec59240ff976229f4033810317760c344d4807104ce1ca43bb83c3142e08ac0834067964a019c53e810304422b4c11581d280cf2c940818bbb0382073c03389a914fa294c0388d3280cf08740d08bd7020603fc04f81c114fa088456981d300ce19cc0a7871b0a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc016808f0052378442d40198cbe137432789330a1e0c2c0fb800b06d6144403180331f4e1524305851100321fa42048111092a28e2019c30b03ee0dac67f80331d36362480191891975018e26785111782055c287800b06d607dc1858cbd102e1ae42f885490c16018c54d849f22a23062031c50f09ba048c09a850909a23a640a68808805743141674029805600a41ad403386d607dc861812b06163a6a012c033001b18142bf828100b1002e288865f09ba002c0068063004a01f46be84be80fb00940318513001a002c26e865f1e1601f405e80370a1e015c029928d0092013c250936308f60db40fb86a3243637842ed81451e8502f626e865f00c61d14012407d89ba003432f8e83004a018c03e8549188213740058063004a003432f8f0b0b5e02f42dc8d9a828b35946df8f4f1e9a39cc61b848480fb197c01284dd1f52018c9458238804b144403e8513004a0db470b40c19bfa0ebc34b4025828a0094305806309ba003432f8e83252e030428991370bb6366a0a2c0c100c6144c2e891370a02366a060c00d004a3c2c33f83dc817b38c47fa94190b0100960128063001a002c26e865f1e1602f40608ff50b761602060c025001a3c2c351814f0cbe13fc33a8690817b00347858025029e197c27f8691017a19d435140bd829e0034785857900662a5a012c14f180a018c00684dd0cbe050c012805519ca105401a8f5307c223aa012c0bd0286002c0a784dd0cbe030401280b1025100960128972818302f403e850f028a050c0a78c050a260304094804d059e43fc082d0c306163a7a060c00d1e16050c031800b09ba197c1a79085020a264429e84931ea614248ad92550b8a05bc3b540bd80fa018c0938509029e01fc6cd40b18a922dda03ec0630a26176a031cdfb00c501d628d801480c714440a7865f001a13742198f0b0aea15cc30485131f32304c496404b8d3a1a42012c01f1e290036289851100c6012c197832d0656002c012800c80c7143c00440258a92182c998802509b600d409483d909810036025800d065e0cb4195864b001613742a4860b2662009426d803502520f8c49384670475012e289804b065a0cbc031808f006a02c41fb83d122a20db42ed8c2302ad018e287832d00960cac005814f0a22144c280806300ea35a4270901f0bfd01d6288817280c72edc305800880970cb4195800b0a1e00942028172801b0cb4195800b029e0034287804b00ae0144319867f04de1ea453382c480970034287804b024e07da025c5130a22143c03a4025829e137430580ad0942014c5db400d8a1e47cc012800d22ce002c26e865f065e0cb432586950d3218a46508ea4801b053c287800c804b143c0a78025001a17fa012c32d005a37ec33f832f0656192c005814f0cbe07dc01280630332012c06f8145039a369c1af8ea51eb1018e34081f71bf619fc195800b029e137427083db047a09b46bb804b83f6299c0678062804b1a0419681f70cfe0cac005814f09ba197c5db85a70da206341ed823c801b38a40fc400b89ba0d0c196832f0016003402580950c6a00d41ec85110a26009410e80bd03ae01f4286831d026a0d2460d807902961bb4378874d10160cdc50f40bd8686192c302802509ba012c006832d065e025401a83d908e608ec0058129029e152c0d682b10bf2028c5d7834309ba012c006832d065e025401a83d90a19009626e800d06860cbc005832d0096025401a83d90252144c302854b08e608ec237850f0c96009406085f904fa0db40a781bf017a0b3a0dfc14f055a06b41368a6681830254302814f0be6444c51492a5017b1b4405181d48097002c280800d06860cb419786050c9617f4049803507c610c498c800b029e13742898509017a17440ab804b00fe0db461240bd8c9618140e0859880970cbc32f80bc804b181401285fd012600d41d183fb0981009604a8f06801b002c3028055009a00342a4849e801b144c28883430656002c02a86050c96452c093800d2186143c023831d06b200947c79008804b18147f38ddb037e2d42006c53d0a2236446d9400b86860cbc196832b0c0a13740608021094209ac0058aef004a4a340068a2912663c6c3b5869a8017012c30283430c96137406084a11f1e17dc25d832b0042144400586c10869012e1a180c10c9647a40258057009214440ab8c1b098a20f2025c34301821374250827b0a260cac135850f2186012c36a80510a22401c1ac4059958e17e2025c0c10c0a053c167804b09fa14449df8058809703041a1832b04d6143c0fb80c109ba140c025850f06860cac13590c30a2609ec2888359061647341a4924484f70d0c19580c104d614f46d6886e84d7006c302814f136a02a4188928d1e8a09ec238423d8e7a4ba211dc32f06561cf47fb40c186860cb4197814f0c0a030460280350a2213840bcc50f02e7144c004407fa2a23a2c03f40c18686192c060851102e503069cd80c082e70d0c325832d065e05cc1ae832b0c0a137401a826b047605e428186810a260d8411e859886a3306c6eb8078847b176411e861f06a10d86196823882f30d0c196832f02f10d76302814f09ba152c9b181af0c6a0ac42fe4179816208e20b9c343065e0cb4195864b09ba197c048803502e6051439e8ea50a220f44012936302f105ce1a1832d065e024401a832b02e6) (ReplayFast.packedGroup 6 0x5bc95b83971b06037c0a69119219e044a0a6c14d1b05044e7fb803102263e4c726847481bf037c1768f2b1e0105be0b4814b11324ada0b4c9430296016432d81691dfa4a647d6828302de0e0c6c1416f8b2a009c4119149201d05a602c8087011a022c6d88907070a48ca0a5c397017b196c34e80bc80cb00ac40a4059872e196c34e80bd02d21a740a580af072e196c044808d01160164032854b136a1d8415a92991cc90196044808b00ca05bc4648c09113d05be044808d1c7e2032032c0890116231c604889c80b305a434e8089011a0164466891f114e17941508763136a1eec406891280b305a434e814b014602bc1cb82930cb6022404688130c121bcc0cf816f232615c44848059056209e48ea85cf048e389c6bc8d3f05be397c1168e5880b31bcc0b785710c12196c04281a900b201948ad8efd0c4607549d0416f8d3a0224046808b253209bc73241698296028c05480af072e0214044808d011605b40b792991cca32dc158816904b21944234890d099a24c20b4c085029605bc1cb80a9014605b4044808d011605a448f862f127505be05484ea82d302141cb80a9014605b434e80af0112023404592991cca0ad44da816882db24e41418333071a0ecc0da41698caa0224046808b10223e047ee8917101a248a0a5c69d029505360bd8f8f0cb647342868fad01c23cfa0a5c197072e196c0a2c2a10d2104d6043808b11ae21fc10b88f9060a4eec71a4123810e022c7bc8900823f20343da8186820b24f42f240e98b663f5a05ec2a1231902b646e803911c101fe2c1805c80c703247dc82ae805306ec0b84025946e2fcc0f08c56801b1444005814f0cbe143c014860500c6073c03f854b004a003494a80ad1ee609ac05782ad048a278c55e8058815b00340a7807f0a1e152c014860525be197c0058063039e1374093812501d20d6c3b88281145100360a7807f0a1e152c01492df0cbe002c03181cf09ba34ec49980ad024a0d6c3b88f09001902b62a5850f020900960a7807f0a1e152c01492df0cbe002c03181cf09ba02b405e8d3b1266009401a8125020b22a4974885711ce074c34d40bd8052181403f865f0016018c0e7850f029e137408280bd26c50416093812501d200ac1ad40bd815a053c03f850f0a9600a496f865f0016018c0e7851104d609144598f0b023e0cd48028281222502b603f865f09ba19b411588890e8901fe32f800b0052018c0e785130c0a14440a780ad00fe4ed405e861f188e1c744658035023e045449981051f1e136c01480bd188e02b400585110a26197c03181cf029e01fc9da85770c3e232c01a82f3023e24cc08286050e3a04547c788e718b2143c0fb836b063a123c1678de1043a44746eb80c924262572082c60513c6187c9bb92650bb502f60318d8b029e00a403f93b5015a002c32f81cf0a261814287851106d607dc05e8f0b26a6041401a811b2006048c6bc91cc82471374281868106a23b8421a41058cbe002c0148063039e053c26e800d0246136a03fc00b00c600a432f85130a1e14440a784dd020a01fc6c58123017a3c2c19a80290c0a14447858d7902364732091cfa90afe093203fc2fb015a197c005802900c6073c28986050a1e14440a7861f13c645b46238577119609a415482ad006a0bcc08f8b8d06d607dc03f8dd71bc20abc4a786bb12990416056800b00c600a432f81cf0a2618142878511029e02f478581050c3e278c8b688cb05520ab401a807f05e6047c5c6836b03ee375c6f090c312b9041600585110a1e00a428980630cbe073c05e8f0b015a18140a784dd1b160dac0fb935309b6140c7be80590d020cd41548ee1023601fc21a8350817b0d541b581f7020902c6861830a815b018c28980290a1e144400584dd0cbe007c00e83350c9e311c03e8317094101f6288817880c700a414188350c0a143c288800b029e137432f80630a9220a41f88c431f524a2c70d849b0cd201f451c406380520a0c302814f00c626d40568939071a192c51540ad8052018c41280250a22143c2898835004e1744005836b029e152c96f829302c602b4325828b1d8e05843a583d31f1e028c47240ad80c6059c014814f0a1e152c96f8605136a137432f833f10ce0c64054928b052d018e0148283106a144c30285110016137432f89cf06d6018c05680b10c9e0cfc9e486df06aa386c0ba815717f22e02058c65f09ba3ea4014864b06661b5c3ba8161102a2ccc28140ad829e002c0148511106a018c03e8ff91f1e28e203ec283243624e41c683330766051a031cd31157900a62898019a186002c26e865f003200a458a88251112169c7d481688053006428785110052459c2f8860b015e432468f83fb08f900a600c850f0a2217c472685011a3d006628785110be2002c1b580190052024428884dd0cbe15243058f1900c601f409480350e3e35a426d8fa91ea6359c514407d9e32152494a850f061607dc26e865f005e044c08f8d690c9e160403e915302da21bc7d985b704e23ad474a407d82ee074413840639e32024428781f70616171c03181131bd9018e32f84dd0c9e133c3f48fa68053143c28885f10a92182c20580ad093d006600c80290a1e14442f8860b016100a600c850f0a22137425085f08033143c005836b029e197c01480190c964d4c287800b06d600ce18590188053)) (q (ReplayFast.packedGroup 6 0x1564c380c9103e01540644087809e032432c808713a6022c05386a90cf63f643a08089011a02ac8ea821d066e0c7436f8987061235c47b78ac5073609a40fe895c81571c5c4e980c90cb21aa43e589eb0ad6245405589ca811b022438b808713a6032432c86a90f9602344f585d1122a02ae28889d8811b25dc06486590d661fcc33d877b0116029c1869067014218b41cd8ec3130d022604389d3010a27ac04685cb0111023602780870116029c064865913a619ec3a0808513d602343548fd91086475466c821d066e4984265831d1342272c36f825d1ecd02362bb8df71f1e47540d48161043a09a47b789868117032404589eb034643e2045c04f13c202344ec808b043a0c8413c408d810e03247ed89d31fde02262658078810f02244ae8087055e013c4f080c9011a0c2c99c408d810e0abc34f804f13c202244ae8e47019102260448f03010e0abc045d0f90191022604382af019202247d190f88113021c157804f0192022487c821d04f20f9408340898ae203247ed8940810f0324421808513d604cc4c3801312ae0282042c0c910c225da02ccfe71da2207a027c04f13b22074064404f80b2029c01c8825001a013c4c340599a96032202ac22112ed013e064865906162b02019c12d006501161838eac806b087419d400f81d61b7a001d0c30006022404381870e0a1bd401a8865001e21f4043808b060e0a8a01ac0350006003c0448087105a07740c087070ef2467442e4035800600d402281dd105501161848003258602240438701030900d60018089010e00d40c287070ef242a201ac0350442000c0ee80c8806b0c14001808701160a7401a81dd1252032201ac6f50eee42a2001c00f000621144268035109e195c09140358006011401a88510a7a1a7415086ef26dd00d6001884d001e00d4422400f808a144c02a804f000602240468087001e227c449884902e2227426c81e111e9003e02a80450d3a013c32d800301120234043808b00b207dc096800f1222027c46d883903c2381c80888f51bbe37a46f888b9118e135c5858283241a0302007c085123a003c46e408581120234043811e80b3013c0018851117e213a02ac5170089013e0278045000600e4424889302e22f540f087070ef23cc2027c04f00aa0224043909b0ea61c1c0c3404f809e011401c805900ce2acc45e4059808a144c022869d009e016446288c7202a20c202cc2a1008a1a7432d8d050a7e493426688b680ab013c022800310961a741c9805505424dba02ac003109a00e442980450d3a213c80a8826809f000c0278055109217943ae803910a6011434e8ea1104d015602a8039020a05c202ac04f008a02240458bd50dfe41b49578378809f14840018089015a213444985e50ec61c1c95988328097195433d4045808a23bc00188590096205c3838bd5007224d2025c659115d00d6043808b006a2402022c925000621640448087030e23bc044808d010e022c38286ff0dea3f74480880d0096223201ac7391fba022404681230c6214aa001c003115e00d44928659008a22347c38089011a2034025c00d123500d600180351182012c42088d08097000c08288ae808b000c4578003125223ba01ac003262222ba001c51701be03cc05e869d0006247444f82a102722444007d0151075000e06f869d0006022404682a1027200d432c800f244622e201ac089011a1edc44e400f81be1a7402c82a10272003c44180b310d9003e32c8089011a488a001c05901be03740808003070a003c2f988a2801f040406f8003070a0a840798059072a196c0468087001e36f46e180351b42063c05c4035811a021c089400f81be000c15083950cb6065c025400380aa02240468de500aa037c19580bd072a196c00181af034e15348b38fac800703f432d80df0656456c28980bd00b203740808289010a00d402280ab00a2013c7c782790212003c00180891a7a395c7378c1b0a321bac467887e81fb015406f81671ed5015602c80df01ba0404144832b0cb6021402a8219024e3c5a02ac05901be03740808289017a01543f7828701e6196c046808701fa241c1c286d91b863684089c3bb062636da07ec089011a06445a490b70dca39ac69f8e59171a098c2b880fc80ab016406f80dd02020a24195865b010a0224043915b0bea2e3401a804d00aa36641c2830280ab016406f80dd02020a24042865b0656456c2fa8b8d006a015494382190e9e037c02c80bd128604267c786770a3220f409a41019d56037a05ec0df072a02f207ec0870116217442f887b10e103ce02c887d0116224c432865904422ba206fc0590cb60214044808b0d3a037c77e810924664adc64c8a510202399c07e8fdf1d5e03cc7298f371b06022404585e910f239842ae88e10612221207ec3b701f904062f98d9e81fb0214072833d0112022c6c18e63053e03f4080834d0696201a084c0df0d3a01640848d9f0be64ada084c0df02260a8477e869d0cb6021c0459233256e32640e883b91e7e36bc1a2864f0bde3c048c681930009037e34e80590cb6037c084808d011239c4044808d0cee3a02089c69d0cb604260ca81970289037e9198087011a022c6d889070e5e0744017810880b3196c0468087011601640a5816901be36c44839233256e32649408257005e048477f829081bf3bf40b4814b00b2) (q (ReplayFast.packedGroup 6 0x25c64d8177058e0bbc67580db069e33b465882e50386000c357817319dd05de0178cf70b6a33c40ba8cc70277197432d813a812f00bc67b8175198e1974344865b0d0a025c167813a82eb00bc32e865b02de447c17b823519de00dc64d829305f905ce9c18cf282df015c88f415b84c624ba0a1c02f0cba1a2432d8685059e0172082ca13046902ce9448a76805f056c05981430d0a1a24867865b06ca041432e86430c8a0bac89187c70b82055c87a8d23005e051a0adc67d0d31050e32d83650cba08d4664813ba1862ada059c6470cb602cc17582e9259502ce7c981050cba196c02e9123227e0a4c059865b0cbe10bc1b693d1193a32fc67e8d81027633ec6598143173e4f520abc65b016719742ed80b2820b197432d85d30209052e32e865b1d09041632d80b386da340a04dcc9100f24dfc89e843f1a1501e6082851700f2144c082407982ae01e40a5809b1686309c8118c308137041404d856f0b92196c34e872d0166062c2e140b38b921cb41a2923280f3026c08281570d3a01e475884e524660d14219407982ae041434e80790abe026c10b814b18722d0c5598a3317d22efc0f0830d23f501e625b8157020a1a7418982d7029601e42a080b30d2a3ac43078be90fee2bc2059c157020a02cc33b87f109ca10cc5a2407980f204b40fb8a1b1bd5026e0a581050d3a026c5a18be9187201e480a8513184d026e082809b02ad052e0a5815b020a2acc5d58d4b1651056e082821702b605bc3b981731ee201e48ce906707360adc50d4173820a085c186831325fe0414674867719e905be08286b30a2612da0adc105042e0c3497f8659096e2ce4266850f02e1052e0828513020a12dc0a5816f16e62b2c77c86b307361fcc451860f02b505be0a581050b46085c5f282d70626090c0bf8ee68297085c0b7814b26222ca20a5c4b7020a05cc957814a82e7055c186858701022c8435386a902ba1c9c434416f896e041434e8b73061a4c7a0b6cfe31d6d056e98382168167055c30380b302da056a059c68d0d1619fc0ab86010e3605bc56b8beb016605cc5d540b382de055c346867f0d161c6c0ba80b316e505d633f924c816702cc56b416f820a1964986816e82e7403410b416f8d1a19fc34581570e3604143038ae7099a145c57640b38166085a0b6c517020905a654d8e4c82b74a7c0b84105a1862d1c0ab815b146a041430483970cba05a460f84cd163230f20b4c15b146a055c115810595ea041440f415f8bb203ba0adcd4b17864c445c5815b15ea0ebc1c992cd15d6312463082690ef9056e9888b8b0cb22fb40458491187903660e280d8829b28542ac414b8cca419c3ab8fe0828b0cc45174139872a023c05180a902da059c0b181b4826b151c8664123a7362b340678122825721cc89884b9033e4322091c69f27363b8443941218a8e0aca08fc9c3042d022675d808913be36d208ecb1d048629c208cc3150e2e079c1218b7f03c2283a089c1130a322f8428b8118821715c4085411989a2027a089d0c317f90446584822f0435042e1c9865d050625440b0813324e23eb2084c61d2666167a083c60725f104161108a98820304245ac810116b2479c33d8755020a1ff437a8eab04d2041a082c10516b104265fe8109013e28ec8f3808a82130adc1cd8bfd23ce3be2083c7dd155104165e590fd155104065cb80b3155103f632e89548007000c25940f3800640a2075c0032171037e0018790802f000c00b40d98006411a017c51102360464088802f14a232ac901402f823a10dc08d8509028610cc08c8031003a00bc7398f491e9a3d3c06c85251b7e12b4372847f083100be0018437023a046c085801d005e114c3cb85ab000233f46448d010e42332407a815e818341b47ee81551b2e3512056d1dd05e9018e0e8923280ab144c2c1805500c62d4a02ac055010a0fb4794405580aa02b402a808509a205c41f687cf226a46dc3538b8516b901565448513165e160c0428055044a0af2056c30d14d502364ee901518b9021686180a7010a02b404680b9155e21846a58c7102ba2f42046c0a7186a02140568c73018231c406f8c03155e0c343fa89611e4a18443eb877b0e561d548ce90670372023206fc0a7015a30d40de80c198e6194c05e871708d209a40608bd107264b349888b9a8183194c7e940bd8c123aa405cc21d103d021605680a70ca602e48618b07186a300c05e80df010a030457d805a810b2c1c18486531a0e09a407585cb1a0e1c5c7b1819d010903ae80d91d481bf2c1c601860f01be194c35940df8fe62bda060cb0718de03740458a42817b029c02e40b9814e02b48618b0717a24c5487c40ad814e02ae8618b5e814f14640558363014d02ae5f18217167a144c61089c101561a7480a82b7185902ae59e839b075e419c7218bb8814f2e0c10b81570d3a3ac40ad8c30811b09947e0820705c20ea43b4824e8117078456040899d761d9c14c8ec0810f4dec5e785d8810b2e6c55789e7160d01ce0f1809e80c72a8c02acc5d044a01549488c5e80ab146462e8c2117ea01cc03889d4809f0f947014035937a00d404289ea806b032432c86a91fb2018c0648055006a08ac4ae881f043a196433d86090cba0e4c3848b5713d100d602a8609010e27bc02780c90cb2274c09586a910223f643ef91210e2e132c4e580351d51) (ReplayFast.packedGroup 6 0x65e0018f34832b000c9aa41938006166a0c8c0030ec1063e0018b70831b000c8ad418b800643920c3c003213906160018b188303000c2f5417f80062d5a0bdc00309d905e6001887682ef000ca0c4175800609ca0b9c003107d05be00193e082db000c9e3415b80061fe2063c003018d055e0018798829b000c938414b80061d0a0a1c0031f1504fe0018e1e8277000c660412f8006383a091c003171904160018f888207000c10840f580063392075c0030d21036e001864e8187207c98880f081570b5488440a780061924789408da736407a007c32b001d0216001905f04661764106885480ab000c9458e248093306c03c403b80aa00ec024851717fd01a6268807880ab00ec0428055018613440b84055807601540618068810b146403c4069811a021401d80a700d21344581406980761a7405380690456204c05584cd139a405462540ab813e313c1f48f28811b31a401d869d010a2c14006808c810b02ac04280c309a22aaa055c309010a0a4c03482210156030c06d808509a2276a06dc22106120a4c0e3807104ce040c392872b00ce1cec3fd81eb01b9030e28b803a81570c4c01d8235029900ee861803a81371b2c075403b807631442658084807703d4287800300d2026c07a869f1f162c1c5af8c5f17a202140618c71180602ac01d8b9a8137021404d869f01b503d604280db89a231ba01dc1230075030e1f687ea81570c241ce93b30d7629fc1de8c7304d231c43bb88e91a0d026e00180690bd64b546384077899601e2034c077218601a428b8034812f0fb403c4077810a025c03b80ab013601dc8618c0318be077483886ed1349026e03b8e5a812f143c03440778a2e01a60248bff00d2019c51e817113b6117c5554069812e01a40248aab00ee0154634407797fe05c403b926125920874581815d04b231b40408c6a80ef2ffc18687510e9a1adc3b98e4520cd01a603b8069162e2de45cc8a730cb205b204bc06921862e6c9888b5e80ef012451e4069875e430c024923318dd01262688084807b000c09f403b98e64034557403799b2122c511402f8ae20ffc2b98575081e0852001c0030d0a1a24017865d046a0124390820b1c7500be0ab90c3000600bc344868508a61b94167814a8007000c017865d0cb600f42d1803b00d2025c6438ce119a203d483090330d7a00dc21b85db19ed00de017865d0cbe0f3c03b8cc7006e47840978ca6812f00ec04b8685005e1a2432e82351426007c8f0865f025e4f52034c03b007a000c017865d0d12196c3428069046a0b2c04d80c3190632246428c910bb610dc2d1865b06d20cf48ab87230f1e18ac64985b10209030e32d826106da000204dc03b005e1974001803d0cb633846688ceb19ee176c04d844d19dd026e2d1802f0cb610bc678837d0f1a404c1b4833d22ad00ee017865d0cb600ec11a820b217a0a4c390803700ae026c6438c9b19de0b04243843f19ee2e8c03c844719e1026e04d803b04161c8402b80370cba08d414990bd0006196c0618261192e335466e82c1090e176c5d1844719ad030e01d90bd04161c8402b80370cba08d4149803d0cb6036a04dc03b217a082c3908057006e197411a8293007a000c32d809b0186036e63f8c8b0c560b042438c9119262e8c2d88c8c8187168c31580c31a163354686875f0b623422061c5a307221af435f87850d960df41608ca3194a16c464f409b805e321c64d8cef01860e4201dc02f012e33dc0178097198e000c6688201190e00ec07a865b00d200f42d1865d0bb610dc1e786bd206609249c585b10e6633c204bc65b000601a401e85a3005e197434486850136036c641862b2712324464987230bb6025c2d8878f086e0b3c082cc8d084e0df464740db807a196c00180690136168c017865d0d121a1407a80db0c56337466f85db012e16c421b82cf19ae0f3c35e878521d60df466d938319a9036e01e865b000601a404d803b0b4619749c490330d7a12d421b80db0bb6050c1c890571a15026e2d18003190233143af862b199633342d88cce80d3026c0348c8104c23312034c26300d1026e0178c87198e097c6684097807a168c32e865b0bb610dc001802f012e321c6638cd101ea092c1e78ab70cc61af45a7903322e5025e2d1862b027632046628ccf0ebe16c4665403d800600bc32e865b0ba6324467b8cdd04c218ac68c809b086e00f439a8d13012e3334101833d279d025e32e8235217a0a4c6518d852162282201ec65b0cba174c34386890cfa197c342803d05e2256a01ec02f0cba1a2432d8685058e0172001c02f0cba1a2432d8685047e000c2e98f63192233dc01e8097199a0b1c1318ab714ba296c3158660812f00bc32e86890d0a0824082403d8cba0a4c11a802f19ee333414a8ce68007000c01e809681b7197432d84370bb64dfa04bc65b0cba0172001c0030b6a16f43158d18807b000c01e8c910b6618ac649403d800600f468785b30c56344201ec0030b4600bc3448685007a16cc9bf807908aa05bc1678ccd270600ec0ad80971a2500f614980030b461974321865b0b7e176c21b80db02e6343401e837d0f0e1e3c36586c70582056c65282f7199d05ce315800281b700bc344868502de0b3c9c1862b199e345401d815b012f443487540038b4600bc344868519ee321c2da85b301ea33c467c843d02ea)))) (q (q (ReplayFast.packedGroup 6 0x63e11586090d321a6c14b8c170ade29bc754818e8197001c065839507020e1c53d8698833b0e540c2828707620b1c0bdc2ed0d3502ce1ca8609030a08ac00c80b3050e4a3c0ce40b3846208bc1ca82cd0c12061400c822b016615bc0ce832b02f5067610e92890496133410440b3845e08740138183003209c412a819d06ca02cc06a82190c2202ea166c60918250b2e12784cd0489035e07080d101ae0dea043d005010d0b2603b824684e701c46a4408b9ae632d46a04045846602040eb8ef9213e02040eb81d302e207843598773008902060e98293003208b411986a90d661f443b9808b01021774408906d0d3e068c9bc815504e20c9415b86950736183c833837706f2237c31e86390b51022e0e9823304e6091c35382c9003208b4408906d1fba05541928def01150b260e982330d661dcc0d18081810205c2139c27303a61acc3b98171046602060f08080857b042c01d42738c1615141394079887201e2159c43d00f10ac621f807880e301c403c42ad8a42153a154c52108f10a8e2908ff6807714cc01d42a18a6e00ea133c5390075097e239803a842714b401d416b82d600ea0ddc541007505fe29d803a8217139401d40d989620362083d39b021503ee2a481068137145c4a140238caa2dd200cc393004605fc0b8800d0466086c00c81d303c24d743b98081a33a074200cc8250076006462a821a8047008c01cc29902e1008e123809b030600e401d84590046162401940238046183c14c827702e1008e304824701021f7c10983930046479c4084081810209c40e88609048e026c0c18393053205c401c80c700461dbc01d8479092208cc12f91e708b23dfc1b2933d04d23c8c1cd90cf01f5020612381d10136060c0dd8225010208ca0ddc3af0d321a7c10940198032026e1c986050136091c0dd91e70046084e26681708377026c5758225106a09c430283930d521c9c099815d043a074412f8f6c8267091c1388033144a1334133802302e1026e12e883504e204cc1f8803323be084a045c21b00160892022d0a903a100fe04d803f008a477c04591e6808b05c40348271007e06ec01985711fd2087402281d083770bfc0e8409b8526026c90e805c813701a40b8408b8ae206ea01fc2a103061854309829304d608b40b8847f04b208cc184829d23ce19ec7bd88870ef600fc77c808b1a4a0e7c0f2809a854305c4119829d053f479c3fb429d8a2201a214cc4cd048d0a562e580088523088410a415982b20912145d311049500961238243047a091401281c082b3090c11e81591e750a0611c81e1041509f6080821082ff182c0bf427b9f1a09120f4c39303d10936126881d048d09ce0a780c68067430c01940c3a186030a059d0c3016504668618118823b430c08e4101a186040201ad0c30069009686180248053430c01440f1a18603c2020d0c3008109c6861871684db430c8cd426ba18642fa133d0c3255909968618dd084c7430c4ab4261a1860dc212fd0c316d1097686188b084b3430c4564257a1862eca127d0c3181509368618c4c8497430c5ca4249a1862bf2123d0c316a109168618bf28487430c62b423fa18627f211ed0c3146d08ee8618a488473430c5014233a1862cda116d0c3164d08968618b1c8437430c5ac4219a1862dfa10bd0c3172d08568618ab48423430c580420da1862c32105d0c315c908268618ba0840f430c5e34203a1862b52100d0c3179507f68618ad083f7430c51341eba18628620f3d0c31501078e8618aa083af430c56441d5a186297a0e9d0c3141907468618a70839f430c54641cda186283a0e3d0c31231071686182c925aa00ca0c1d0c31822430c0e381d1075e0cac0e6917702a2071452781d318f207840c187070ef2073a0e6d0c303a6073463c41d383a212440e341d1a1861a9c32c84f11751073e75b8aba839b430c0e68b12838f430c0e781c718f1073e8618bdd0d4e071452781e11f724ce471c874d007605443b987bd256a0efa0e6d0c3038a293c35386590115071e8618bdd218600e401d869f0d4e07147238a4e838b1a9c0e281c70d3e073c0e481cc839f430c6088b13039e0e6c35386591df1073e15b81c7a186209401d80dd0d4e073460881c717520c7c006908b18cd0736861803321861a9c4308aba838f071c86181cf0456316c0e684cd18f1073e8618bdd0d4e2c4c0b28aba839b430c35386590d3e072444b8b12838f430c1d786a7056e0374005881d18cd07168618d4b17b9070e30383fd01ed06ae04981ab052106fe56c803a837b137c01d409b813602720ddc5110bb22ab20a6c0db12a205841ef839302c20a0c0a6415f8a22057a0dcc829007504f630282c7027a0b320c4c3e900f100ce019803516d606f45258c0d03ba06240dc8b6a80670dac01a8b6b037a292c60681dd037e0e6c15b8c75006607040dd41bf96d606f45258035174a426c3a68773181a07741df41bd80ba06f40df41c1973a4b020dfc03b23be1aa43d6800d211231920c4c6591fca4ac41cd8183031205445ce9179161d06f65b591df104a3f4c5ec41bb801a2c3a0dccd4b17b106d609c8594835b054471e402b815e053c305802b059e3c348f089b682234ea419581110865068e01c803a8007000c2e1412b800604aa090c0030241067e0018e968333000c77d40bf800602fa076c00301d9) (ReplayFast.packedGroup 6 0x73a027c0c100b6150c0bf804f0185034e2b8814d16f60572027d1e70d521eb433d87550ae23f9c19d831d043a053413c804f0401030e060805b0a86479c33d87550d021a641cd8ef90d02080c84d924d03f903062a191e700aa011202dc54323ce0154022854323ce0154347868b018207ec02d88970471016e14d839b00b6183c05d823e818305fc2a191e70d1e05544088c0921f20304134821d00de030a065c68104261a643ba80da814b08ec266823c80df15c409e40558d02152c34c839b23ce06ec33d86a90ef61eb402a803521123fac08940558a96479c2a3868b005e1a3c127806702e23be414d820c809719fc0038603038900c600381d5041600c418681d7213e163a021c601005d00c6003802f02820982017c0cb016a012c8f38395030a00c4021867b0eaa00bc02a800701ba115c32585fd0846024c326816d06620c7413883650fe200042ec811d1d3a4b4a021c007072a061406e803108ae012c061805523ce00bc3fe86b310221adc3b9806f07160e6c021860f0d26041407180f301c21fdc079404384e223f42fb80330aca034c03d80d7004603c476d804303ad01ee10582b9046501be1ca8185000e037403d8289133e437401884571cea1a6c702806f0149038e10687f7049d02961ca80070096479c0c2807b01ba0a2473a869b0c1e1ff435b80a50416038698381ce814b001c1ca81850096479c3fb826080f700c422b80070096030c02a8271072a06148f3802f01ba06a42fe85fb07120e3c01985650d260e6c0a880d303021acc40b88110ee61eec09980e10a5100c601880070096030c02a8395030a479c01780dd0bba149c359867b102e20443b987550f7614ac0a88145071a0e3c1cd825b063a192c03d85f90c421a4c082882f007209c405280330ace034c070cedb01ae0862052c3d325a500c6003804b01860e540c291e701ba205c3dd852b02a202940188021016a03847fd81c300110386144809309c63f2413c40b5800e0172052c04b23ce001c0618395030a205c3dd852b02a2024c06e80a50702171c34c830f0d0228b413c805c814b012c8f3800701860e540c28527102e1eec2958151014a1acc3b9881100aa09c401780dd07160e6c05a81050d2623f42fb80330aca034c06b82190c8208ca06bc03304e2008c06b80f10c82075a06bc55d2669034e10682b902e102d61ca81850096001c06191e7102e1eec29581510716029406e80b50d021a543078261053e0b2a05ac0eb0d2608da052c055000e0e540c280dd05120a1c04987350bea1a6c34a83b307021a0406d818d014a20bc06b80b50dd21ac451682790ba6366a052c46501ca3fcc0528117035d02d67d881230169030e26c827c80ab001c02e8007072a061406e89e305120a1c30f8ddb005e499402a8295274e361a02ac3d901ba15dc704917d02ad012e0178007072a061406e80e30096278c2bb8ddb0c3e015493280d707b20944976882e80ab034c00380c280970e540c28007005e09c4070805503fa0c7c33280f50066012c1a08f8481eb08340af80f3899a092202ac0e1072a06140178055006603cc0af80f5099a092a07ac395030a03840178055006603cc00380dd251208747f7806881e709c410489e7042901562c1822700a9038e1ca8e290a9605ac0de82a1028a34ec12f866880ab152c00384dd0a220dac02a85d11d9103861ca818501a70a740b8404384e2199418482590066477c7c28a250046034c96287f706520c9c1e58043095e07940ed861901e500be0038395030a3aac9d580e101ba0a24968816706560664093839527560cac0038f0b0aca00bc269803307ca23fa070c395030a001c06e922701c2038c00a800881c70e540c28007075e489c06e80e111ce00cc00391e70ffa1f4c12680e307de09f2071c271236e00ca070c39527560cac4cf8e051d5617cc037c0a52191001e0038eab04d203d43079226800f01bc0708007055600ca065c16b03760af2037c00d0032001c065869f033e068c03783b3076200cc07085dd072a04d434a860f004e0dac07181f103de189425d8271051606cc3f187cb1afe0e5445a80a91aee0ad435540e381961a7c89840cb80de0e6c0708007001a00cc32a80cb0caa1aa43e584cd04ca4202037c69b000e00cc070856900de09a430780e281eb001c0198b4b01c1038e32a901c80df001c1ca838900de1a6433f81e880df0c041ca83890c9a001c0bd912311563e4c0a5806f0d3103860038293072a05f40c18605106a06d45758283027202b42e988a106ca00047888dbf05b608143708fc51ac9032e07b827a8167218410a40a388b21964354881710223f643dd87df0bc23dfc31d863d04d23dd419b8151043a0e3485588aa804f12e41544007872a182400c822b004e0b340598007065649347559227133e09a4051827114de1894754811101ea4cec7a240a38c1e19647b08182800f02cc1ca82cd0c1200640138183000e038c06880e11f5e0b1c167826904fe02a406580a304e103de122830d03c5032e115860914de189475492650d2a0f440d58ed881471964234400781660e5430480a3000e0b3a051c609016606741158395059a061405480a301ca058c1d9856301ee0fe40044007872a1824059819d1156009c115818500320bec00380cb045e0e6c0c7422f8cb209ec2c784cd049d)) (q (ReplayFast.packedGroup 6 0x1a017cd290566384a014c11b004f2c7c0a340258a32001a011c0391da601e476b4019803235ac03c8d6c80330ac41598f5c802f00c47a4401587d644a2006c2b31c95002608980730585001e005800700120032007c0970b09001e0038015002e08b4007822b009e00ca007c203045a003c40f40178446479c00b823304361acc40b87730f6200641cb80af030a05c401a92d721120bec0df81371a3e0194336401980fe00fc0194017a3ce3f4a00ac04b005d003e11081e68013003c34f8007001200f401240098012003c01a86591a9607ac12b82b703ba0e6c7f24009801e1a7c003814304fa001c34f81430012196400a8203112e095a00ad3b70345003e40e8035013e003c73f81010422053c6a592b104024acc0a892d12622085a007c03b1a960802004c1790389001e005800723ce003c2ad801700320914004867b0ef6078c4308bfb006600541254019899a003a00bc299001d0026007855b0011003e00c800f0306008c0d1801700661d6c00382471c56078a00bc007002e352c12340178d3e07240038183004e09c401480810c123f6c00b40298cb2479c49582c8804f068c22c80070c2244843f288d90ffa074c3188284804705c400390f9049e006400781830166087412180330c12085403b80bb1d52014a00cc00f000e0dbc02080071a9608cc0d18183048e1164003836f04d6075c34f8d9f0032338c01386948033358c86f8ef8801f008c0b88019001e00640118007049e05c4302868305360e6c10a8c610175008e34f80190242016c34f8019001f0a4c005814f001e064200cc00706de00640b8807f0066008c28a8b850bb1006600c820d052243e400340238c0215c40d1869f23aa33646d18ee10d8900660038019004605940e740238032196444b40198416206c05d81d4800f001c0128007040e08b410181e7003209c411083070cb2208401980a1008e2cea00cc22d0406079c11083070cb2006430f805d1a0e09a47bd4019845a080c0f386590cf61d5496c863d060e1ff411086f5054e1f940c18483099a178440d8066800f010c0c18007040e013411686590346116440887df224209c411681e710c200cc05e8076800f002c0c1800707264b3413483af003231843be40078032001c14581a30051001e00c8659000e060c011805508b20564145405580320154014828a80ab0e4c7e38f3a80a7184413840238032060c24880230c1200cc3ad828a804712441c98183018e008c00c839304ee183c05140238046092a021c2930c0a010c00c83930016014c2ad800f018d014e00c883504e2196457587fd0cf61f4c3aa80d3006649440f18029899a00a2021c04300160804811822c809f21840f3404383461814021804f005e2bac1c98835050602b42e983650002046474f880f14f1013e0d1804e8087068c021804f840e0136266806680874e6c2b8810702c220d49ce833104be021a01dc043000e037201cc06913ed00c61598d64804b009402180dd005e1a2c01d80b50c0e002c0188491048e08cc01c82248077042c0b5803a8063009402180dd005e02d43038031009a002c24881010a2a092c0c48f28809b002c012804301ba00c40808aa7034501162b8939b032500960068045009a1244005810100ba005402e8f2907ca062401280b917bd013611c8045001a082c248820d050206b40228491041a002c108800d25a21a0c80a8034808b0034988800d0432011410481cd03c207040fe4045856e0e6c32c931103fa3be410c400d8016479c022400b8a26002c006805c8017144c288800b0a1e35a4004400b8a2613fc288800b00fa181c204804d15e612541b48f4900f23d0a026c04d009e1b5c289851109ba10cc2ec404f80fa144c02680530a221374006812500dd013628885131ebe01f2023c6110305002e289804f0016143c01a8059008e013409381f70162015407d836d04da01c46a1405980b2013a005c04f001601666b480588017013c26e800b022a10cc0e5800b80aa013c00584dd025201649dc8bb500df021407740598a1e002402ac075009f144c005805c807f075c1b7803f0d3e0974303804f23ce1a5434c82f902560112027c1d706de143c01f40398306116412e91e7102219ec3ef877b224209c401c800706360372021c043016900e61168bfb03a1008e8f38055008a479c27840179d5201da007c039001e477c019867b002e1dec3aa82491f72016410340178d521eb4037804f002e008c138406f9fda084200bc21f0452087402a867b0eaa1ff435b87d30bba1a040278271236e23b464a83e704ca39fc0e3817f2722005c398827513ea080434c92691d9d013e34093788073091402a81fb001e477c019868b0072082c113807b054a3b941384039848a003c019800d05ce044a007c00f0596003c027803880b7020400691e6809f003c02a86811a96016c037804f03d649340e6406f80ce4934104404f83c2013c32c867b0ef6098c1e2405b80aa003c02780a50d021a5434c860f073610741848de30419013e6a5800f0ae24e6c02a800d055a013c9ce815d02c2097c802404f80aa003c00682ad0ae21a3c34081eb00ce032c0f0810b01b61a5434c8267063a0e6c2f981d900dd003e2a1805b009e1a2c2b8805501fa07ec1228257001e02dc04c820a801f15c40078617106a0a3c10c827103e6) (q (ReplayFast.packedGroup 6 0x16000834d00dd000e001800d0a19000e0008005001600940048c451c921db4208907d07ca429402e84d70c921934085828d0a0e3764001801700a201cc30780070286153400c926f0161001e000800b004a00140048e490eda0f9401890a503ee004c6f382dc800b0004006805d000a192434c834d0a1900160378001001e009400680050c3a001c801801d010603449df913713a21b9400d90a500620ebc1a2834b0546000c0d38ed50046054c03e400d8002009402e83dd002205ba004c0070b220024097801b250a0cac1d78099020605ca004c001000e1644097801b001e0a8c0048057001a009430e90a5002a141401040158002001c2c880ae80230d14037400f8002042c057400d812a01d41e980110216056a004c00100120094003861d0036002c852805d067a177466c8087011a15c43008a8f1d7e026c0ba80991186003c0ff9235244219ac6d181b9006607b423f80371c4e039c0c58ed502fa003400a8c2b003e39b46ce8d7b1cd1007e08690690dc61b2c04e8db91b52372c06c8dd2802b000485280a11aa635b46a084a50155003e0008087004a42942b88cd9151e006c0ba805d1d7e18048e68044801b003469c40098002001c012800b214a0c4c81580a504820aec1189235014e003c00a800919b215c42fe820f1c310056805856f02b500267d7807c800f000485291d5000e0c4c0529123029e182491a809f176d001e00090a523aa0174003814f0c1248d4163809f04dd001e0378001214a0094005803107360d2c0038d4d0012274400a8a52800f00c40058dd5000e2a2c97d8f8c803701745234013806207dc09680131be50066000803100ba0ebc1a5834d1a9a0c4c20f804d00d605240ef80b312b10056372868b0d1a2792004c1f7025a00241688df2802700c40ef8dff12b1003e0008195015a003a003cdd50026005440e8007022500566ea8013000e298a007c001069602fc032400980620024096830905260c4c0fb8deb128e07d40ef4009801203240fa80128013044c096800f0012088419d87530f62009403884f30c7e03fa004c03103ee04b44f880090001003e018800103ee077c004d0a51be5001600090a500310006012800100ba001403c8ebf00ce164c2c6804b021200ba002c06f001e000400584111d22017400480b90672448c189801b277a0054013858b000a019c1a980ed148209bc514400f8012000400593bd002a009c2c580b9000a007c00d806700ba30040378353027603b40288a4104de0b140448a5b001e295a013c067001203a41ab8064800b002400a8001001631149de800502e60d4c037401f802a000400580091e1e01bc1eb8196802b017400580011c9210440188a9b002a050c01c8df88037019c5c48072802f018c151808525350016000801b005a00140058416800b00140478093012200040338031275a4ee43038597205615349b5803b011207e46f08846800b00b400d80010016104a000c00b000a000489b803d1c2100060338fc30742454489b844b19520002002c0051a520ac47084005a456012403380a90b6201ca000c00100120cf4705800500c237e2004c009003e002c0128509002e019c0298049188a009a00bc0090a12009400f80170092014c2c68029030d008604582b31eca3da42928e7c803f0204004c025006201640b88021001229d408f831f003e15bc02d80350c0e16641f28040803f00c402c8171001229d418f804315610026010801f0012017403c401fa77e020c30e9003226e033c00f825323f100260188021001200ac189841f007e05a468f403f86260e5c149841f137e01c402a80471bae34d46a1898500be06dc07c80491abe16d42d88001064612a417180df0d920b040278d1c805700c402c8009007e00ac4df80711aae01dc05a40438016010a01fc235007e27dc1394059804201a402c806680ab1a0434180531726011a010c0250062008402a807b000100860188009004201a40368067017201fc03d831325f630046ab859705623c7a036c1710cb201fc051405580ee047c03482d318a50086036805508a6008202ac0310dca00240368fa500a901b601291368013002c004403f846a01b40d08ec0806b15bc02d8aac801300c404b80b7004a04b401f8e170012016c01a850b019201a44ce8aa701aa042c09f40b7806202da05cc5d500cd025e0128096816f04b40fb89471bd9025e0188015825a07dc01f894712b2002404b84f51c221ebc83e87d3018a005406440b5953a0c345f740a3806229640518a8a81670ed415740b194d22a1c87d40af80de0d1406d40ad868e05da054d16f00e500ee098803b1875001e9928006814b0b6400340a3a61a001a031c063000d02860878006813f2acc003409b8336001a04cc0cd000d021e8c98006810b026c00340819972001a03fcf71000d01f66dd800680f72f9400340799d62001a03acefd000d01ce95b800680df48cc00340678e5a001a032c8a3000d017634e800680b7172400340598b9a001a02ac679000d014e3388006809f069415f80ea809b0e5c0a181b101d602a4728404b91862a6c2c68122808f01c46b24043813e025c020c09f20f605c201fc0070a2e406201ac03500434ccc04190031c2203440108079086a384a01ec0791c2500ee2c680fc806b01c46944033854613a490040318a2e) (ReplayFast.packedGroup 0 0x836300020014001834b00dd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35284 : (runProg 6 (evenMask 217) (s35284,get4 s35284 0) p35284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 27] [57] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h10 h28 h30 h40 h46 h52 h54 h56 h61 h64 h76 h84 h90 h96 h107 h108 h111 h120 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35284 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z814 1),Z4930,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,(R Z5626 u96 96),Z1750,Z1750⟩,⟨(R u126 Z2803 126),(R (R Z7097 u10 10) u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4211,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1056,(R Z5113 u84 84),Z1056,Z1056⟩,⟨(R u40 Z1925 40),Z5974,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 Z3202 126),(R Z7386 u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4495,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 Z1189 56),Z5275,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u108 Z2177 108),(R Z6546 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3452,(R Z7620 u111 111),Z3452,Z3452⟩⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R Z4777 u76 76),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1484,Z5443,Z1484,Z1484⟩,⟨Z2556,(R Z6889 u10 10),Z2556,Z2556⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3903 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,(R Z4984 u96 96),Z875,Z875⟩,⟨Z1771,Z5664,Z1771,Z1771⟩,⟨(R u127 Z2865 127),(R (R Z7155 u10 10) u111 111),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z271,(R Z4286 u90 90),Z271,Z271⟩,⟨(R Z1099 u54 54),(R Z5146 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1977,Z6078,Z1977,Z1977⟩,⟨(R u126 Z3302 126),(R Z7452 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4631,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R Z5328 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R Z6731 u10 10),Z2295,Z2295⟩,⟨Z3505,(R Z7690 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z693,(R Z4811 u76 76),Z693,Z693⟩,⟨Z1565,Z5492,Z1565,Z1565⟩,⟨Z2612,Z6940,Z2612,Z2612⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4042 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,Z5032,Z924,Z924⟩,⟨(R u108 Z1846 108),Z5694,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7255 u28 28) u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),Z4363,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1119,(R Z5200 u90 90),Z1119,Z1119⟩,⟨(R u56 (R u40 Z2033 40) 56),Z6325,(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨Z3353,(R Z7512 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z531,Z4703,Z531,Z531⟩,⟨(R Z1363 u28 28),(R Z5357 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2384 126),(R Z6777 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3534,(R Z7742 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z720 7),(R Z4841 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5528,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2661 u123 123),(R Z7000 u28 28),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4131 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R (R Z5074 u84 84) u90 90),Z976,Z976⟩,⟨Z1897,Z5768,Z1897,Z1897⟩,⟨(R u57 Z3020 57),Z7332,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4443 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z5241 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z6450,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3422,Z7572,Z3422,Z3422⟩⟩,⟨⟨Z625,(R (R (R Z4752 u76 76) u84 84) u90 90),Z625,Z625⟩,⟨(R Z1393 u123 123),(R Z5397 u90 90),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u108 Z2499 108),(R Z6841 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3594,(R (R Z7815 u52 52) u111 111),Z3594,Z3594⟩⟩,⟨⟨Z774,(R Z4881 u76 76),Z774,Z774⟩,⟨(R u65 Z1704 65),(R Z5588 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7058 u10 10) u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R Z4944 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,(R Z5634 u96 96),Z1755,Z1755⟩,⟨(R u126 Z2816 126),(R Z7112 u10 10),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4235,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1067,(R (R Z5119 u84 84) u96 96),Z1067,Z1067⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5990 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z3206 126),Z7417,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z386 u104 104),Z4531,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u56 Z1197 56),Z5292,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6602,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3458,(R Z7633 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R (R Z4785 u76 76) u90 90),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R Z1495 u125 125),Z5450,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2585 u54 54),(R Z6893 u10 10),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3978 u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z884,Z4991,Z884,Z884⟩,⟨(R Z1790 u43 43),Z5668,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2874 u120 120),(R Z7162 u10 10),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z290,(R Z4295 u90 90),Z290,Z290⟩,⟨Z1103,(R Z5155 u84 84),Z1103,Z1103⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z6129 u10 10) u28 28),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z3321,Z7468,Z3321,Z3321⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4651,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u57 Z1251 57),(R (R Z5340 u90 90) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6738 u10 10) u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3512,(R Z7696 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z700,(R Z4819 u76 76),Z700,Z700⟩,⟨(R Z1579 u63 63),Z5504,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2635 u52 52),Z6959,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4059 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z940,Z5040,Z940,Z940⟩,⟨(R u108 Z1853 108),Z5703,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2961 121),Z7266,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4391,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1125,(R Z5206 u90 90),Z1125,Z1125⟩,⟨(R u40 Z2041 40),(R Z6362 u28 28),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3372,(R (R Z7529 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨Z551,(R Z4734 u76 76),Z551,Z551⟩,⟨Z1370,(R Z5363 u90 90),Z1370,Z1370⟩,⟨(R u126 Z2391 126),(R Z6796 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3550,(R (R Z7752 u28 28) u52 52),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z733 71),(R Z4845 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z5544,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2694,Z7016,Z2694,Z2694⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4143 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R (R Z5078 u84 84) u90 90),Z1023,Z1023⟩,⟨Z1903,Z5817,Z1903,Z1903⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7341 u52 52),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4455 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),Z5248,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6493 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3428,Z7587,Z3428,Z3428⟩⟩,⟨⟨Z632,(R (R Z4757 u76 76) u84 84),Z632,Z632⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5404 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2512 57),Z6850,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3609,(R (R Z7830 u52 52) u111 111),Z3609,Z3609⟩⟩,⟨⟨Z780,(R Z4887 u76 76),Z780,Z780⟩,⟨Z1723,(R Z5593 u96 96),Z1723,Z1723⟩,⟨Z2748,(R Z7070 u10 10),Z2748,Z2748⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z4966 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1759,(R Z5648 u96 96),Z1759,Z1759⟩,⟨(R u56 Z2826 56),(R (R Z7129 u10 10) u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4262 u90 90) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1075,(R Z5128 u84 84),Z1075,Z1075⟩,⟨Z1960,(R Z6022 u52 52),Z1960,Z1960⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7437,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4559,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5305,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6650,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3472,(R (R Z7650 u28 28) u52 52),Z3472,Z3472⟩⟩,⟨⟨Z683,(R (R Z4789 u76 76) u90 90),Z683,Z683⟩,⟨(R Z1499 u125 125),Z5458,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2596,(R (R Z6899 u10 10) u52 52),Z2596,Z2596⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3995 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,Z4996,Z909,Z909⟩,⟨(R u107 Z1805 107),Z5682,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2936 57),Z7209,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z294,(R Z4308 u90 90),Z294,Z294⟩,⟨Z1108,(R Z5172 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z6190,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3328,(R Z7488 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R Z491 u90 90),Z4659,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1279 121),(R (R Z5345 u90 90) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2342 u111 111) u125 125),(R (R Z6745 u10 10) u111 111),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3521,(R Z7716 u52 52),Z3521,Z3521⟩⟩,⟨⟨Z704,(R (R Z4828 u76 76) u96 96),Z704,Z704⟩,⟨(R u127 Z1594 127),(R Z5514 u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2645,Z6976,Z2645,Z2645⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4091,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,(R Z5059 u84 84),Z958,Z958⟩,⟨Z1860,Z5730,Z1860,Z1860⟩,⟨Z2965,Z7282,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z322 71),Z4415,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,Z5220,Z1129,Z1129⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6406,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3378,Z7540,Z3378,Z3378⟩⟩,⟨⟨Z599,(R Z4739 u76 76),Z599,Z599⟩,⟨Z1378,(R Z5371 u90 90),Z1378,Z1378⟩,⟨Z2403,Z6812,Z2403,Z2403⟩,⟨Z3568,(R (R Z7768 u28 28) u52 52),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z745 71),(R Z4853 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),Z5564,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2713 u120 120),Z7026,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3778⟩⟩,⟨⟨⟨Z161,(R Z4167 u84 84),Z161,Z161⟩,⟨Z1041,(R (R Z5086 u84 84) u90 90),Z1041,Z1041⟩,⟨Z1911,Z5826,Z1911,Z1911⟩,⟨(R u108 Z3114 108),(R Z7356 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4464 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),Z5253,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6506,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3439,(R Z7591 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z644,(R (R Z4762 u76 76) u84 84),Z644,Z644⟩,⟨Z1461,Z5429,Z1461,Z1461⟩,⟨(R u121 Z2538 121),(R Z6872 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3614⟩,⟨⟨Z799,(R (R Z4908 u84 84) u96 96),Z799,Z799⟩,⟨Z1731,(R Z5603 u96 96),Z1731,Z1731⟩,⟨Z2758,(R Z7076 u10 10),Z2758,Z2758⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z4977,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,Z5657,Z1763,Z1763⟩,⟨(R u56 Z2832 56),(R Z7139 u10 10),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z267,(R Z4267 u90 90),Z267,Z267⟩,⟨Z1082,(R Z5136 u84 84),Z1082,Z1082⟩,⟨(R Z1973 u104 104),Z6053,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127),(R Z7446 u28 28),(R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127),(R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4581,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5320 u90 90),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6710 u52 52),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3498,Z7667,Z3498,Z3498⟩⟩,⟨⟨Z689,(R Z4801 u76 76),Z689,Z689⟩,⟨(R (R Z1547 u90 90) u96 96),Z5481,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2607,(R Z6922 u28 28),Z2607,Z2607⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4011 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5014,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 Z1819 40),Z5688,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u57 Z2941 57),Z7241,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4331,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R Z5185 u84 84),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z6270,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3337,Z7501,Z3337,Z3337⟩⟩,⟨⟨Z514,Z4675,Z514,Z514⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),(R Z5352 u90 90),(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6762 u52 52),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3527,(R Z7732 u52 52),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4833 u76 76) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1600 u96 96),Z5524,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2652,(R Z6990 u52 52),Z2652,Z2652⟩,Z3738⟩⟩,⟨⟨⟨Z87,Z4115,Z87,Z87⟩,⟨(R Z968 u84 84),(R Z5066 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1879,Z5745,Z1879,Z1879⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7314,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4427 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R Z5236 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z6425,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3385,(R Z7554 u111 111),Z3385,Z3385⟩⟩,⟨⟨Z618,(R Z4745 u76 76),Z618,Z618⟩,⟨(R Z1389 u123 123),(R Z5380 u90 90),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6832,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3575,(R Z7785 u52 52),Z3575,Z3575⟩⟩,⟨⟨Z761,(R Z4866 u76 76),Z761,Z761⟩,⟨(R u65 Z1698 65),Z5575,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7046 u10 10),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3784⟩⟩,⟨⟨⟨Z166,(R Z4182 u84 84),Z166,Z166⟩,⟨Z1049,(R Z5103 u84 84),Z1049,Z1049⟩,⟨Z1921,Z5848,Z1921,Z1921⟩,⟨(R Z3119 u123 123),(R Z7375 u52 52),(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4475,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u71 Z1175 71),Z5262,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2166 108),Z6530,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3446,Z7599,Z3446,Z3446⟩⟩,⟨⟨Z650,(R (R Z4768 u76 76) u90 90),Z650,Z650⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5435 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R Z6885 u10 10),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3618⟩,⟨⟨(R Z808 u96 96),(R Z4915 u84 84),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1741,(R Z5611 u96 96),Z1741,Z1741⟩,⟨(R Z2767 u125 125),(R (R Z7085 u10 10) u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),Z4935,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,(R Z5630 u96 96),Z1752,Z1752⟩,⟨(R u126 Z2806 126),(R Z7100 u10 10),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4215,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1058,(R (R Z5115 u84 84) u96 96),Z1058,Z1058⟩,⟨(R u40 Z1928 40),Z5978,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z3203 126),Z7405,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4499,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u56 Z1191 56),Z5285,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2187,(R (R Z6562 u28 28) u52 52),Z2187,Z2187⟩,⟨Z3454,(R Z7621 u52 52),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z4778 u76 76),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1485,Z5446,Z1485,Z1485⟩,⟨Z2560,(R Z6890 u10 10),Z2560,Z2560⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3947,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z877,(R Z4985 u96 96),Z877,Z877⟩,⟨Z1777,Z5665,Z1777,Z1777⟩,⟨(R u127 Z2866 127),(R (R Z7156 u10 10) u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z287,(R Z4287 u90 90),Z287,Z287⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5149 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6094 u52 52),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3317,Z7455,Z3317,Z3317⟩⟩,⟨⟨Z436,Z4635,Z436,Z436⟩,⟨(R u57 Z1245 57),(R Z5332 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2308,(R Z6733 u10 10),Z2308,Z2308⟩,⟨Z3506,(R Z7691 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z695,(R Z4814 u76 76),Z695,Z695⟩,⟨Z1574,Z5495,Z1574,Z1574⟩,⟨Z2613,(R Z6949 u28 28),Z2613,Z2613⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4044 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,Z5034,Z926,Z926⟩,⟨Z1847,Z5696,Z1847,Z1847⟩,⟨(R u121 Z2951 121),(R Z7256 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4370 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1121,(R Z5201 u90 90),Z1121,Z1121⟩,⟨(R u40 Z2035 40),Z6326,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3355,Z7516,Z3355,Z3355⟩⟩,⟨⟨(R u107 Z535 107),Z4704,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1364 u28 28),(R Z5358 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2386 126),(R Z6783 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3545,(R (R Z7746 u28 28) u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),(R Z4842 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5530,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2663 u123 123),Z7003,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4138 u84 84) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,(R (R (R Z5075 u84 84) u90 90) u96 96),Z982,Z982⟩,⟨Z1899,Z5772,Z1899,Z1899⟩,⟨(R u57 Z3022 57),(R Z7333 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4447 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R Z5243 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z6469,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3424,(R Z7578 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z628,(R (R Z4754 u76 76) u84 84),Z628,Z628⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R Z5398 u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R (R Z2504 u104 104) u111 111),(R Z6842 u28 28),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨Z3595,(R Z7820 u111 111),Z3595,Z3595⟩⟩,⟨⟨Z777,(R Z4883 u76 76),Z777,Z777⟩,⟨Z1706,(R Z5590 u96 96),Z1706,Z1706⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7061 u10 10),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z4945 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,(R Z5636 u96 96),Z1756,Z1756⟩,⟨(R u126 Z2818 126),(R (R Z7118 u10 10) u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4239,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,(R (R Z5120 u84 84) u96 96),Z1070,Z1070⟩,⟨Z1955,Z5998,Z1955,Z1955⟩,⟨(R u126 Z3207 126),(R Z7421 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z387,Z4535,Z387,Z387⟩,⟨Z1199,Z5294,Z1199,Z1199⟩,⟨(R u107 Z2230 107),(R Z6622 u52 52),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3469,Z7637,Z3469,Z3469⟩⟩,⟨⟨Z679,(R (R (R Z4786 u76 76) u90 90) u96 96),Z679,Z679⟩,⟨(R Z1496 u125 125),Z5452,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6894 u10 10),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3979 u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z885,Z4992,Z885,Z885⟩,⟨(R Z1791 u43 43),Z5670,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 (R u40 Z2888 40) 56),Z7176,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨Z291,(R Z4299 u90 90),Z291,Z291⟩,⟨Z1104,(R Z5165 u84 84),Z1104,Z1104⟩,⟨(R u7 Z1990 7),(R (R Z6130 u10 10) u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3322,(R Z7472 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R Z488 u76 76),Z4654,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1274 121),(R (R Z5341 u90 90) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6740 u10 10),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3515,Z7699,Z3515,Z3515⟩⟩,⟨⟨Z701,(R Z4822 u76 76),Z701,Z701⟩,⟨Z1590,(R Z5509 u96 96),Z1590,Z1590⟩,⟨Z2640,(R Z6961 u28 28),Z2640,Z2640⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4067,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,Z5045,Z941,Z941⟩,⟨Z1854,Z5709,Z1854,Z1854⟩,⟨(R u121 Z2962 121),(R Z7276 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4394,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1126,Z5210,Z1126,Z1126⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6374,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3373,(R Z7530 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R (R Z4735 u76 76) u90 90),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z1372,(R Z5365 u90 90),Z1372,Z1372⟩,⟨(R u126 Z2393 126),Z6800,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3563,(R (R Z7756 u28 28) u111 111),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z736 71),(R Z4847 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),Z5549,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2695,(R Z7020 u52 52),Z2695,Z2695⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4147 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1025,(R (R Z5080 u84 84) u90 90),Z1025,Z1025⟩,⟨Z1905,Z5818,Z1905,Z1905⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7347,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4456 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),Z5250,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R Z6494 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3430,(R Z7588 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z635,(R (R Z4758 u76 76) u84 84),Z635,Z635⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5406 u90 90),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u57 Z2515 57),(R Z6861 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3610⟩,⟨⟨Z782,(R Z4892 u76 76),Z782,Z782⟩,⟨Z1724,(R Z5594 u96 96),Z1724,Z1724⟩,⟨Z2749,(R Z7071 u10 10),Z2749,Z2749⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),Z4967,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1760,Z5653,Z1760,Z1760⟩,⟨(R u56 Z2828 56),(R (R Z7130 u10 10) u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4263 u90 90) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5131 u84 84),Z1076,Z1076⟩,⟨Z1969,Z6026,Z1969,Z1969⟩,⟨(R u127 Z3246 127),Z7438,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4567,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5308,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6666 u52 52),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3475,Z7654,Z3475,Z3475⟩⟩,⟨⟨Z684,(R (R Z4792 u76 76) u90 90),Z684,Z684⟩,⟨(R u126 Z1535 126),Z5460,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2598,(R Z6900 u10 10),Z2598,Z2598⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3999 u76 76) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4997,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),Z5683,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z2937 57),(R Z7217 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z295,(R Z4318 u96 96),Z295,Z295⟩,⟨Z1109,(R Z5174 u84 84),Z1109,Z1109⟩,⟨(R u7 Z1996 7),(R Z6194 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3331,(R Z7491 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4666,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u121 Z1280 121),(R (R Z5346 u90 90) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2344 u111 111) u125 125),(R (R Z6746 u10 10) u52 52),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3522,Z7717,Z3522,Z3522⟩⟩,⟨⟨Z705,(R (R Z4830 u76 76) u96 96),Z705,Z705⟩,⟨(R u127 Z1595 127),(R Z5519 u96 96),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2646,(R Z6980 u52 52),Z2646,Z2646⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4095,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R Z5061 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z1864 108),Z5733,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7295,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4416,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z5228,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z6410 u28 28),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3380,(R Z7544 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z606,(R Z4741 u76 76),Z606,Z606⟩,⟨Z1379,(R Z5374 u90 90),Z1379,Z1379⟩,⟨(R Z2423 u43 43),(R Z6816 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3569,Z7770,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z748 71),(R Z4857 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z5566,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7034 u52 52) u111 111),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3780⟩⟩,⟨⟨⟨Z162,(R Z4171 u84 84),Z162,Z162⟩,⟨Z1044,(R Z5094 u84 84),Z1044,Z1044⟩,⟨Z1914,Z5833,Z1914,Z1914⟩,⟨Z3115,(R (R Z7360 u28 28) u52 52),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z340 7),Z4472,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),Z5254,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2159 u10 10) u44 44) u46 46),Z6510,(R (R (R Z2159 u10 10) u44 44) u46 46),(R (R (R Z2159 u10 10) u44 44) u46 46)⟩,⟨Z3441,(R (R Z7594 u28 28) u111 111),Z3441,Z3441⟩⟩,⟨⟨Z646,(R (R Z4763 u76 76) u84 84),Z646,Z646⟩,⟨Z1464,(R Z5431 u96 96),Z1464,Z1464⟩,⟨(R u121 Z2541 121),(R (R Z6881 u52 52) u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3615⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4909 u84 84),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1735,(R Z5606 u96 96),Z1735,Z1735⟩,⟨Z2761,(R (R Z7080 u10 10) u52 52),Z2761,Z2761⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R Z4979 u96 96),Z859,Z859⟩,⟨Z1764,Z5658,Z1764,Z1764⟩,⟨Z2838,(R Z7145 u10 10),Z2838,Z2838⟩⟩,⟨⟨Z268,(R Z4271 u90 90),Z268,Z268⟩,⟨Z1088,(R Z5138 u84 84),Z1088,Z1088⟩,⟨(R Z1974 u104 104),Z6058,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127),(R Z7447 u28 28),(R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127),(R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4583,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5321 u90 90),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u108 Z2279 108),(R Z6713 u10 10),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3500,(R Z7675 u111 111),Z3500,Z3500⟩⟩,⟨⟨Z690,(R Z4802 u76 76),Z690,Z690⟩,⟨Z1553,Z5486,Z1553,Z1553⟩,⟨Z2608,Z6926,Z2608,Z2608⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4019 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z915 u90 90),Z5019,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1822,Z5689,Z1822,Z1822⟩,⟨(R u57 Z2945 57),Z7242,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4342,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1115,(R Z5188 u84 84),Z1115,Z1115⟩,⟨(R u71 Z2022 71),(R Z6286 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3341,(R Z7502 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z515 u43 43),Z4679,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),(R Z5353 u90 90),(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨(R u126 Z2377 126),Z6767,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3528,(R Z7735 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4834 u76 76) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,Z5525,Z1614,Z1614⟩,⟨Z2655,(R Z6993 u28 28),Z2655,Z2655⟩,Z3739⟩⟩,⟨⟨⟨Z88,Z4116,Z88,Z88⟩,⟨Z969,(R Z5067 u84 84),Z969,Z969⟩,⟨Z1893,Z5748,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7320,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4431 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R Z5237 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),Z6426,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3386,(R Z7555 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z620,(R Z4746 u76 76),Z620,Z620⟩,⟨(R Z1390 u123 123),(R Z5390 u90 90),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2454,Z6833,Z2454,Z2454⟩,⟨Z3589,Z7786,Z3589,Z3589⟩⟩,⟨⟨Z768,(R Z4876 u76 76),Z768,Z768⟩,⟨(R u65 Z1700 65),Z5579,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7047 u10 10),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3787⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4191 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1051,(R Z5107 u84 84),Z1051,Z1051⟩,⟨Z1922,Z5855,Z1922,Z1922⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7377,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4486,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1182,Z5264,Z1182,Z1182⟩,⟨Z2171,(R Z6538 u28 28),Z2171,Z2171⟩,⟨Z3447,Z7605,Z3447,Z3447⟩⟩,⟨⟨Z651,(R (R Z4771 u76 76) u96 96),Z651,Z651⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5436 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z6886 u10 10),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3619⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4916 u84 84),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1743,(R Z5612 u96 96),Z1743,Z1743⟩,⟨(R Z2769 u125 125),(R Z7088 u10 10),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R (R Z4939 u90 90) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,(R Z5632 u96 96),Z1753,Z1753⟩,⟨(R u126 Z2807 126),(R Z7101 u10 10),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z194,Z4227,Z194,Z194⟩,⟨Z1060,(R (R Z5116 u84 84) u96 96),Z1060,Z1060⟩,⟨Z1931,Z5982,Z1931,Z1931⟩,⟨(R u126 Z3204 126),(R Z7409 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4506,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1193,Z5286,Z1193,Z1193⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6577,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3455,Z7622,Z3455,Z3455⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4780 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1487,Z5448,Z1487,Z1487⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R Z6891 u10 10) u28 28),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z879,(R Z4986 u96 96),Z879,Z879⟩,⟨(R Z1787 u43 43),Z5666,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u127 Z2868 127),(R (R Z7160 u10 10) u111 111),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z288,(R Z4288 u90 90),Z288,Z288⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5150 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6098,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3318,Z7461,Z3318,Z3318⟩⟩,⟨⟨Z473,Z4643,Z473,Z473⟩,⟨(R u57 Z1248 57),(R Z5333 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,(R Z6735 u10 10),Z2310,Z2310⟩,⟨Z3509,(R (R Z7694 u28 28) u111 111),Z3509,Z3509⟩⟩,⟨⟨Z696,(R Z4816 u76 76),Z696,Z696⟩,⟨(R Z1577 u63 63),Z5497,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2632,Z6953,Z2632,Z2632⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4055,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,Z5036,Z935,Z935⟩,⟨Z1848,Z5698,Z1848,Z1848⟩,⟨(R u121 Z2952 121),Z7259,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4371 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1123,(R Z5202 u90 90),Z1123,Z1123⟩,⟨(R u56 (R u40 Z2036 40) 56),Z6350,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z3357,(R Z7520 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u107 Z538 107),Z4716,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1368,(R Z5359 u90 90),Z1368,Z1368⟩,⟨(R u126 Z2388 126),Z6787,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3546,(R Z7747 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),(R Z4843 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5535,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u123 123),Z7009,(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4139 u84 84) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5076 u84 84) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1900,Z5777,Z1900,Z1900⟩,⟨(R u57 Z3033 57),Z7337,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4450 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),(R Z5245 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6470,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3425,Z7582,Z3425,Z3425⟩⟩,⟨⟨Z629,(R (R (R Z4755 u76 76) u84 84) u96 96),Z629,Z629⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5399 u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2507,(R (R Z6846 u28 28) u52 52),Z2507,Z2507⟩,⟨Z3596,(R Z7821 u52 52),Z3596,Z3596⟩⟩,⟨⟨Z778,(R Z4884 u76 76),Z778,Z778⟩,⟨Z1712,(R Z5591 u96 96),Z1712,Z1712⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7062 u10 10),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z4950 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R Z5641 u96 96),Z1757,Z1757⟩,⟨(R Z2821 u120 120),(R Z7121 u10 10),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4247,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,(R (R Z5125 u84 84) u96 96),Z1072,Z1072⟩,⟨Z1956,Z6002,Z1956,Z1956⟩,⟨(R u126 Z3208 126),Z7428,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4539,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u56 Z1200 56),Z5296,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R (R u107 Z2241 107) u111 111) u123 123),Z6626,(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R (R u107 Z2241 107) u111 111) u123 123)⟩,⟨Z3470,(R Z7641 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z680,(R (R Z4787 u76 76) u90 90),Z680,Z680⟩,⟨(R Z1497 u125 125),Z5456,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2589,(R Z6895 u10 10),Z2589,Z2589⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3983 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z887,Z4994,Z887,Z887⟩,⟨(R u107 Z1793 107),Z5680,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7182,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z292,(R Z4305 u90 90),Z292,Z292⟩,⟨Z1105,(R Z5168 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z6146 u10 10),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3325,(R Z7476 u111 111),Z3325,Z3325⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4655,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u121 Z1276 121),(R (R Z5342 u90 90) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2328,(R Z6741 u10 10),Z2328,Z2328⟩,⟨Z3517,Z7705,Z3517,Z3517⟩⟩,⟨⟨Z702,(R Z4824 u76 76),Z702,Z702⟩,⟨Z1591,(R Z5511 u96 96),Z1591,Z1591⟩,⟨Z2642,Z6965,Z2642,Z2642⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4071 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z942,Z5049,Z942,Z942⟩,⟨(R u108 Z1858 108),Z5715,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u121 Z2963 121),(R Z7280 u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4399,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1127,Z5215,Z1127,Z1127⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z6394 u52 52),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3375,Z7533,Z3375,Z3375⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4736 u76 76),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1373,(R Z5366 u90 90),Z1373,Z1373⟩,⟨(R u126 Z2394 126),(R Z6804 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3564,(R (R Z7757 u28 28) u52 52),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z739 71),(R Z4851 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),Z5559,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2700,(R Z7024 u111 111),Z2700,Z2700⟩,Z3775⟩⟩,⟨⟨⟨Z141,(R Z4151 u84 84),Z141,Z141⟩,⟨Z1032,(R (R Z5081 u84 84) u90 90),Z1032,Z1032⟩,⟨Z1908,Z5819,Z1908,Z1908⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7351 u52 52),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4462 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5251,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z6498,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3433,(R Z7589 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z638,(R (R Z4760 u76 76) u84 84),Z638,Z638⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R Z5410 u90 90),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2518 57),(R Z6867 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3611⟩,⟨⟨Z783,(R Z4896 u76 76),Z783,Z783⟩,⟨Z1726,(R Z5596 u96 96),Z1726,Z1726⟩,⟨Z2755,(R (R Z7072 u10 10) u28 28),Z2755,Z2755⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z4971,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1761,Z5655,Z1761,Z1761⟩,⟨(R u56 Z2829 56),(R (R Z7131 u10 10) u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4265 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z5132 u84 84),Z1077,Z1077⟩,⟨(R Z1971 u104 104),(R Z6030 u10 10),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127),(R Z7442 u52 52),(R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127),(R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4571,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5316 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6670,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3489,Z7660,Z3489,Z3489⟩⟩,⟨⟨Z686,(R (R Z4793 u76 76) u90 90),Z686,Z686⟩,⟨(R u126 Z1536 126),Z5462,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2599,Z6911,Z2599,Z2599⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4002 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5000,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1814,Z5685,Z1814,Z1814⟩,⟨(R u57 Z2939 57),Z7221,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z296,Z4322,Z296,Z296⟩,⟨Z1112,(R Z5176 u84 84),Z1112,Z1112⟩,⟨(R u7 Z1997 7),Z6210,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3333,Z7495,Z3333,Z3333⟩⟩,⟨⟨Z493,Z4667,Z493,Z493⟩,⟨(R Z1282 u90 90),(R (R Z5348 u90 90) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6754 u28 28),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3524,(R Z7720 u111 111),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4831 u76 76) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1597 127),Z5521,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2649,(R Z6982 u28 28),Z2649,Z2649⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4103,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R Z5062 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1867 u104 104),Z5734,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7301,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4422 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z5233,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u40 Z2052 40),Z6418,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3382,Z7546,Z3382,Z3382⟩⟩,⟨⟨Z609,(R Z4743 u76 76),Z609,Z609⟩,⟨Z1381,(R Z5375 u90 90),Z1381,Z1381⟩,⟨(R Z2425 u63 63),Z6823,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3570,Z7776,Z3570,Z3570⟩⟩,⟨⟨(R Z754 u111 111),(R Z4860 u76 76),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1694 65),Z5568,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7042 u10 10),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3782⟩⟩,⟨⟨⟨Z163,(R Z4172 u84 84),Z163,Z163⟩,⟨Z1046,(R Z5095 u84 84),Z1046,Z1046⟩,⟨Z1919,Z5841,Z1919,Z1919⟩,⟨(R u108 Z3116 108),Z7364,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4473,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u71 Z1172 71),Z5256,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2162 u10 10) u44 44) u46 46),(R Z6525 u52 52),(R (R (R Z2162 u10 10) u44 44) u46 46),(R (R (R Z2162 u10 10) u44 44) u46 46)⟩,⟨Z3443,(R (R Z7595 u28 28) u52 52),Z3443,Z3443⟩⟩,⟨⟨Z647,(R (R Z4764 u76 76) u84 84),Z647,Z647⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5432 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R Z6883 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3616⟩,⟨⟨(R Z806 u76 76),(R Z4913 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1738,(R Z5609 u96 96),Z1738,Z1738⟩,⟨Z2764,(R Z7083 u10 10),Z2764,Z2764⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R Z4981 u96 96),Z864,Z864⟩,⟨Z1765,Z5659,Z1765,Z1765⟩,⟨(R Z2851 u63 63),(R Z7146 u10 10),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z269,(R Z4275 u90 90),Z269,Z269⟩,⟨(R Z1097 u30 30),(R Z5141 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1975,(R Z6062 u28 28),Z1975,Z1975⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7450 u28 28) u111 111),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4623,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z5325 u90 90),Z1235,Z1235⟩,⟨(R u108 Z2282 108),(R Z6721 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3501,(R Z7676 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z691,(R Z4806 u76 76),Z691,Z691⟩,⟨Z1554,Z5488,Z1554,Z1554⟩,⟨Z2610,(R Z6930 u52 52),Z2610,Z2610⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4022 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5029,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 Z1825 40),Z5691,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u57 Z2946 57),(R Z7250 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4343,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1116,(R Z5196 u90 90),Z1116,Z1116⟩,⟨(R u40 Z2031 40),(R Z6309 u28 28),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z3351,Z7506,Z3351,Z3351⟩⟩,⟨⟨(R Z518 u43 43),Z4695,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1341,(R Z5355 u90 90),Z1341,Z1341⟩,⟨(R u126 Z2380 126),(R Z6769 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3530,(R (R Z7739 u28 28) u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4836 u76 76) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5526,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2658,(R Z6995 u28 28),Z2658,Z2658⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4123 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,(R Z5068 u84 84),Z971,Z971⟩,⟨Z1894,Z5762,Z1894,Z1894⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4439 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R Z5239 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6442 u52 52),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3388,(R Z7566 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z621,(R Z4749 u76 76),Z621,Z621⟩,⟨(R Z1391 u123 123),(R Z5392 u90 90),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u40 Z2463 40),(R Z6837 u52 52),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3591,(R Z7801 u52 52),Z3591,Z3591⟩⟩,⟨⟨Z770,(R Z4877 u76 76),Z770,Z770⟩,⟨(R u65 Z1701 65),Z5582,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2719,(R (R Z7051 u10 10) u52 52),Z2719,Z2719⟩,Z3789⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4203 u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1053,(R Z5108 u84 84),Z1053,Z1053⟩,⟨Z1923,Z5858,Z1923,Z1923⟩,⟨(R u126 Z3200 126),(R Z7381 u52 52),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4491,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1183,Z5266,Z1183,Z1183⟩,⟨(R u108 Z2173 108),(R Z6542 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3449,Z7606,Z3449,Z3449⟩⟩,⟨⟨Z652,(R Z4772 u76 76),Z652,Z652⟩,⟨Z1475,(R Z5437 u96 96),Z1475,Z1475⟩,⟨(R u121 Z2550 121),(R Z6887 u10 10),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3620⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4919 u84 84),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1744,(R Z5615 u96 96),Z1744,Z1744⟩,⟨(R Z2770 u125 125),(R Z7089 u10 10),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R Z4940 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1754,(R Z5633 u96 96),Z1754,Z1754⟩,⟨(R u126 Z2815 126),(R Z7107 u10 10),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4231,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1064,(R (R Z5117 u84 84) u96 96),Z1064,Z1064⟩,⟨(R u40 Z1937 40),Z5986,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 Z3205 126),(R Z7413 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4526,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1195 56),Z5290,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6578,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3456,(R Z7632 u52 52),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z4782 u76 76),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1490,Z5449,Z1490,Z1490⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6892 u10 10),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3975 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,(R Z4989 u96 96),Z882,Z882⟩,⟨Z1788,Z5667,Z1788,Z1788⟩,⟨(R u127 Z2869 127),(R (R Z7161 u10 10) u52 52),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z289,(R Z4291 u90 90),Z289,Z289⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5151 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6126 u10 10),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3319,Z7462,Z3319,Z3319⟩⟩,⟨⟨Z484,Z4650,Z484,Z484⟩,⟨(R u57 Z1250 57),(R Z5338 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6737 u10 10),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3510,(R (R Z7695 u28 28) u52 52),Z3510,Z3510⟩⟩,⟨⟨Z699,(R Z4818 u76 76),Z699,Z699⟩,⟨(R Z1578 u63 63),Z5501,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2633,(R Z6957 u52 52),Z2633,Z2633⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4056,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z938,Z5037,Z938,Z938⟩,⟨(R u108 Z1852 108),Z5700,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u121 Z2953 121),Z7265,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4383,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1124,(R Z5204 u90 90),Z1124,Z1124⟩,⟨(R u56 (R u40 Z2038 40) 56),Z6358,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨Z3359,(R Z7525 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4733 u76 76) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1369,(R Z5361 u90 90),Z1369,Z1369⟩,⟨(R u126 Z2390 126),(R Z6791 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3548,(R Z7748 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z725 7),(R Z4844 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,Z5540,Z1659,Z1659⟩,⟨(R Z2665 u123 123),Z7010,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4142 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5077 u84 84) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1902,Z5784,Z1902,Z1902⟩,⟨Z3071,(R Z7340 u111 111),Z3071,Z3071⟩⟩,⟨⟨Z334,(R Z4451 u96 96),Z334,Z334⟩,⟨(R u71 Z1158 71),Z5247,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6486 u52 52),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3427,(R Z7586 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z631,(R (R Z4756 u76 76) u84 84),Z631,Z631⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5401 u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u57 Z2509 57),(R Z6847 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3608,Z7822,Z3608,Z3608⟩⟩,⟨⟨Z779,(R Z4885 u76 76),Z779,Z779⟩,⟨Z1718,(R Z5592 u96 96),Z1718,Z1718⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7066 u10 10) u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),Z4964,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,(R Z5645 u96 96),Z1758,Z1758⟩,⟨Z2825,(R Z7122 u10 10),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1073,(R Z5127 u84 84),Z1073,Z1073⟩,⟨Z1957,Z6006,Z1957,Z1957⟩,⟨(R u126 Z3209 126),(R Z7434 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4548,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1203,Z5301,Z1203,Z1203⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6646 u52 52),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3471,(R Z7646 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z682,(R (R Z4788 u76 76) u90 90),Z682,Z682⟩,⟨(R Z1498 u125 125),Z5457,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2590,(R (R Z6898 u10 10) u111 111),Z2590,Z2590⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3990 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z4995,Z897,Z897⟩,⟨(R u107 Z1799 107),Z5681,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u57 Z2935 57),Z7196,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z293,(R Z4307 u90 90),Z293,Z293⟩,⟨Z1106,(R Z5170 u84 84),Z1106,Z1106⟩,⟨(R u7 Z1993 7),(R (R Z6162 u10 10) u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3326,(R Z7477 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4658,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u121 Z1277 121),(R (R Z5344 u90 90) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2339,(R Z6742 u10 10),Z2339,Z2339⟩,⟨Z3519,Z7712,Z3519,Z3519⟩⟩,⟨⟨Z703,(R (R Z4826 u76 76) u96 96),Z703,Z703⟩,⟨(R u127 Z1592 127),(R Z5513 u96 96),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2643,(R Z6972 u28 28),Z2643,Z2643⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4083,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,Z5052,Z943,Z943⟩,⟨(R u108 Z1859 108),Z5725,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7281 u52 52),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4403,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1128,Z5216,Z1128,Z1128⟩,⟨(R u56 (R u40 Z2046 40) 56),Z6398,(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨Z3376,Z7539,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R (R Z4738 u76 76) u96 96),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨Z1375,(R Z5369 u90 90),Z1375,Z1375⟩,⟨Z2396,(R Z6808 u28 28),Z2396,Z2396⟩,⟨Z3566,(R (R (R Z7766 u28 28) u52 52) u111 111),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z742 71),(R Z4852 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1674 1),Z5560,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2706,(R Z7025 u52 52),Z2706,Z2706⟩,Z3776⟩⟩,⟨⟨⟨Z160,(R Z4162 u84 84),Z160,Z160⟩,⟨Z1038,(R (R Z5084 u84 84) u90 90),Z1038,Z1038⟩,⟨Z1909,Z5821,Z1909,Z1909⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7355 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4463 u96 96),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z1167 71),Z5252,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z6502,Z2136,Z2136⟩,⟨Z3437,(R Z7590 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z641,(R (R Z4761 u76 76) u84 84),Z641,Z641⟩,⟨Z1447,(R Z5413 u90 90),Z1447,Z1447⟩,⟨(R u121 Z2535 121),(R Z6871 u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3613⟩,⟨⟨Z788,(R Z4899 u76 76),Z788,Z788⟩,⟨Z1729,(R Z5601 u96 96),Z1729,Z1729⟩,⟨Z2757,(R Z7075 u10 10),Z2757,Z2757⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z4972,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1762,Z5656,Z1762,Z1762⟩,⟨(R u56 Z2831 56),(R (R (R Z7135 u10 10) u28 28) u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z247,(R Z4266 u90 90),Z247,Z247⟩,⟨Z1079,(R Z5133 u84 84),Z1079,Z1079⟩,⟨(R Z1972 u104 104),Z6050,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z7445 u28 28),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4575,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5319 u90 90),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R (R Z6702 u52 52) u111 111),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3495,Z7661,Z3495,Z3495⟩⟩,⟨⟨Z687,(R (R Z4797 u76 76) u90 90),Z687,Z687⟩,⟨(R u126 Z1546 126),Z5471,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2602,Z6920,Z2602,Z2602⟩,Z3670⟩⟩,⟨⟨⟨Z35,(R Z4010 u76 76),Z35,Z35⟩,⟨(R Z913 u84 84),Z5010,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1818,Z5687,Z1818,Z1818⟩,⟨(R u57 Z2940 57),Z7232,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z298,Z4327,Z298,Z298⟩,⟨Z1113,(R Z5181 u84 84),Z1113,Z1113⟩,⟨(R u71 Z2016 71),Z6269,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3335,(R Z7499 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z499,Z4668,Z499,Z499⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5350 u90 90) u96 96),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2346 u125 125),Z6758,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3525,(R Z7721 u52 52),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4832 u76 76) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1598 127),Z5522,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2651,Z6986,Z2651,Z2651⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R Z5063 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,Z5736,Z1871,Z1871⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7310 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4423 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R Z5235 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨Z3384,(R Z7550 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z615,(R Z4744 u76 76),Z615,Z615⟩,⟨Z1384,(R Z5376 u90 90),Z1384,Z1384⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6829 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3572,(R Z7784 u111 111),Z3572,Z3572⟩⟩,⟨⟨Z758,(R Z4861 u76 76),Z758,Z758⟩,⟨(R u65 Z1695 65),Z5570,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2716 u84 84),(R (R Z7043 u10 10) u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3783⟩⟩,⟨⟨⟨Z164,(R Z4176 u84 84),Z164,Z164⟩,⟨Z1047,(R Z5100 u84 84),Z1047,Z1047⟩,⟨Z1920,Z5845,Z1920,Z1920⟩,⟨(R u108 Z3117 108),Z7371,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u7 Z342 7),Z4474,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),Z5261,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2164 108),(R Z6526 u52 52),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3445,(R Z7596 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z649,(R (R Z4766 u76 76) u84 84),Z649,Z649⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5433 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),(R Z6884 u10 10),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3617⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4914 u84 84),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1740,(R Z5610 u96 96),Z1740,Z1740⟩,⟨(R Z2766 u125 125),(R Z7084 u10 10),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,(R Z4983 u96 96),Z873,Z873⟩,⟨Z1766,Z5661,Z1766,Z1766⟩,⟨(R u127 Z2862 127),(R Z7152 u10 10),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z270,(R Z4283 u90 90),Z270,Z270⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5142 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1976 u104 104),Z6074,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7451 u28 28) u52 52),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4627,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R (R Z5327 u90 90) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6725,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3503,(R Z7689 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z692,(R Z4807 u76 76),Z692,Z692⟩,⟨Z1556,Z5490,Z1556,Z1556⟩,⟨Z2611,(R Z6936 u28 28),Z2611,Z2611⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4024 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,Z5030,Z917,Z917⟩,⟨(R u40 Z1831 40),Z5693,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u57 Z2947 57),(R Z7251 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4351,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1118,(R Z5197 u90 90),Z1118,Z1118⟩,⟨(R u40 Z2032 40),(R Z6310 u28 28),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z3352,(R Z7510 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R Z519 u43 43),Z4696,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1358,(R Z5356 u90 90),Z1358,Z1358⟩,⟨(R u126 Z2382 126),Z6773,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3531,(R Z7741 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z719 7),(R Z4838 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5527,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u123 123),(R (R Z6999 u28 28) u52 52),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4127 u84 84) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R Z5071 u84 84),Z973,Z973⟩,⟨Z1895,Z5766,Z1895,Z1895⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7326,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4442 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z5240 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z6446,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3390,(R Z7568 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z623,(R (R Z4751 u76 76) u84 84),Z623,Z623⟩,⟨(R Z1392 u123 123),(R Z5395 u90 90),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u108 Z2493 108),(R Z6840 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3593,(R Z7806 u52 52),Z3593,Z3593⟩⟩,⟨⟨Z771,(R Z4879 u76 76),Z771,Z771⟩,⟨(R u65 Z1703 65),(R Z5587 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,(R Z7053 u10 10),Z2735,Z2735⟩,Z3801⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4207,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1054,(R Z5111 u84 84),Z1054,Z1054⟩,⟨Z1924,Z5954,Z1924,Z1924⟩,⟨(R u126 Z3201 126),(R Z7385 u111 111),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4492,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1184,Z5270,Z1184,Z1184⟩,⟨(R u108 Z2175 108),(R Z6545 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3451,Z7612,Z3451,Z3451⟩⟩,⟨⟨Z654,(R Z4773 u76 76),Z654,Z654⟩,⟨Z1476,(R Z5441 u96 96),Z1476,Z1476⟩,⟨(R u121 Z2551 121),(R Z6888 u10 10),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3633⟩,⟨⟨Z811,(R Z4924 u96 96),Z811,Z811⟩,⟨Z1746,(R Z5625 u96 96),Z1746,Z1746⟩,⟨(R Z2771 u125 125),(R (R Z7093 u10 10) u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35284 ok35284)
