import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s31342 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117009263874179083) (lf 57349) (lf 57349)) (node (lf 14966841503) (lf 109964048269376) (lf 14966841503) (lf 14966841503)) (node (lf 46734412128261) (lf 134703731245130) (lf 46734412128261) (lf 46734412128261)) (node (lf 66527500755017) (lf 855785095410728998) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 221195) (lf 864774698452910104) (lf 221195) (lf 221195)) (node (lf 1368103) (lf 13422641224) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 882780300735184904) (lf 44535388921925) (lf 44535388921925)) (node (lf 2039929) (lf 999910174259544138) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 9150485866255372320796) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 125359358771296) (lf 7449468967) (lf 7449468967)) (node (lf 5704925204) (lf 909804097522712588) (lf 5704925204) (lf 5704925204)) (lf 3277089)) (node (node (lf 88520954912905) (lf 9150620983040286703660) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526453) (lf 1103473178237517846) (lf 12953526453) (lf 12953526453)) (node (lf 12913153249393756454942) (lf 8781397861293667696666) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 954846692946640920))) (node (node (node (lf 1204359) (lf 15033491552) (lf 1204359) (lf 1204359)) (node (lf 88521223381137) (lf 8412724209487914467392) (lf 88521223381137) (lf 88521223381137)) (node (lf 125908377182341) (lf 7305577260705321746440) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676909) (lf 891806190077001770) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479093893) (lf 8043735262827291246616) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416589989) (lf 1026932872340865100) (lf 12416589989) (lf 12416589989)) (node (lf 990904631520952460) (lf 6272559594774731063308) (lf 990904631520952460) (lf 990904631520952460)) (lf 17249018049)) (node (node (lf 29139004465157) (lf 1008892085552283676) (lf 29139004465157) (lf 29139004465157)) (node (lf 11215908654132681342992) (lf 131956697071716) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966907031) (lf 7453250299084138692628) (lf 14966907031) (lf 14966907031)) (lf 3211569)) (node (node (lf 120407194837147) (lf 8265042163909842763828) (lf 120407194837147) (lf 120407194837147)) (node (lf 174826577051678) (lf 134700912476192) (lf 174826577051678) (lf 174826577051678)) (node (lf 15101321437) (lf 6125057710773940551712) (lf 15101321437) (lf 15101321437)) (lf 1116978477548142603))) (node (node (node (lf 4630683653) (lf 16107044875) (lf 4630683653) (lf 4630683653)) (node (lf 2886000675) (lf 8043699260418551283784) (lf 2886000675) (lf 2886000675)) (node (lf 15503843527) (lf 693629116385280008) (lf 15503843527) (lf 15503843527)) (node (lf 1080995317645164718) (lf 107764488208452) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 647215) (lf 8855464059666025971736) (lf 647215) (lf 647215)) (node (lf 95669055742114) (lf 9150593983432754987092) (lf 95669055742114) (lf 95669055742114)) (node (lf 13893198023) (lf 7305604284502109274124) (lf 13893198023) (lf 13893198023)) (lf 3227913)) (node (node (lf 117110136348821) (lf 7527082324569524437036) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686353) (lf 1103473177297993736) (lf 16174686353) (lf 16174686353)) (node (lf 16711950537) (lf 720658409120333846) (lf 16711950537) (lf 16711950537)) (lf 3342663)) (node (node (lf 88521223397525) (lf 9150539922645040398388) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691323553) (lf 1103490771497566246) (lf 106115691323553) (lf 106115691323553)) (node (lf 1035953273856082082) (lf 891813892027105312) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1026919680147488820))) (node (node (node (lf 581639) (lf 8412490000317058220056) (lf 581639) (lf 581639)) (node (lf 12148056227) (lf 8412724213885960978504) (lf 12148056227) (lf 12148056227)) (node (lf 13490495625) (lf 7305676339897124077576) (lf 13490495625) (lf 13490495625)) (node (lf 140753663525040) (lf 891820483728162884) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 3288473613) (lf 7379508363183486566428) (lf 3288473613) (lf 3288473613)) (node (lf 130304007577741) (lf 136353669906516) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298487312) (lf 765688909446594572) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3178773)) (node (node (lf 1237139) (lf 112161729380396) (lf 1237139) (lf 1237139)) (node (lf 12416508055) (lf 1103478675124649996) (lf 12416508055) (lf 12416508055)) (node (lf 999920078253801626) (lf 882787995705966614) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211631)) (node (node (lf 6375612447) (lf 8855464075059188760628) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 134703329247300) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 1071944679627227168) (lf 61029942616103) (lf 61029942616103)) (lf 109960223342664)))) (node (node (node (node (lf 548869) (lf 1117012563415990362) (lf 548869) (lf 548869)) (node (lf 53330676293663) (lf 8855355995265201438784) (lf 53330676293663) (lf 53330676293663)) (node (lf 97926681115943860034904068) (lf 134706147213416) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642313) (lf 101166210482214) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42333143965709) (lf 7527172385566955733016) (lf 42333143965709) (lf 42333143965709)) (node (lf 1324114368627269638) (lf 954875278302806092) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 43985633099844) (lf 891787499989942280) (lf 43985633099844) (lf 43985633099844)) (node (lf 991336) (lf 1071978764487688286) (lf 991336) (lf 991336))) (node (node (lf 10403094675) (lf 918820093004709916) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 1117015860944126048) (lf 12819243183) (lf 12819243183)) (node (lf 14295916741) (lf 5903633724897170210836) (lf 14295916741) (lf 14295916741)) (lf 3227941)) (node (node (lf 10268876937) (lf 11543593004) (lf 10268876937) (lf 10268876937)) (node (lf 136901614280857) (lf 1103490770423824406) (lf 136901614280857) (lf 136901614280857)) (node (lf 123710025195727) (lf 765696604417376282) (lf 123710025195727) (lf 123710025195727)) (lf 1080947482513244184))) (node (node (node (lf 1597587) (lf 1117018060974129252) (lf 1597587) (lf 1597587)) (node (lf 123708011454621) (lf 9150593972437638709312) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670170696942895236) (lf 5682272789415183171592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856929895) (lf 909820590197129258) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 918820095555379332) (lf 8855392002071987912728) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 828759099600830600) (lf 126457528238156) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1062970472097415308) (lf 7231790286609372577804) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1157561459784024256)) (node (node (lf 86321931657363) (lf 1026906484061798428) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702701) (lf 131956831289446) (lf 11879702701) (lf 11879702701)) (node (lf 2040021) (lf 891794097059708948) (lf 2040021) (lf 2040021)) (lf 3277119)) (node (node (lf 14698143899) (lf 7822338320538517733428) (lf 14698143899) (lf 14698143899)) (node (lf 12953575583) (lf 1103475378200330276) (lf 12953575583) (lf 12953575583)) (node (lf 15101304993) (lf 738678305187987488) (lf 15101304993) (lf 15101304993)) (lf 900814488306286603))) (node (node (node (lf 11074084997) (lf 7084252369413516525592) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 918844282260521032) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 7305631303900850290696) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856913457) (lf 108864000032838) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1433745) (lf 126454038577176) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 8855464092651374805076) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 828750301761896460) (lf 16040714439) (lf 16040714439)) (lf 3178765)) (node (node (lf 7822230220957885309074) (lf 9150395803058917769260) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482805) (lf 1103486371437723656) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 828752501456273430) (lf 1794139) (lf 1794139)) (lf 3244369)) (node (node (lf 121506840682645) (lf 8486484157588052852788) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197695665) (lf 1103512761730449446) (lf 141300197695665) (lf 141300197695665)) (node (lf 57181383442468) (lf 101165808025632) (lf 57181383442468) (lf 57181383442468)) (lf 12080021515))) (node (node (node (lf 1630343) (lf 7379508360984463310872) (lf 1630343) (lf 1630343)) (node (lf 125906229436579) (lf 123158724870216) (lf 125906229436579) (lf 125906229436579)) (node (lf 99739700883462732043010058) (lf 7305703361494888349704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 999906875724660804) (lf 811091) (lf 811091))) (node (node (lf 5435957257) (lf 810733701947621404) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907596) (lf 125358956118106) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 882806691430170636) (lf 6107603027) (lf 6107603027)) (lf 3227927)) (node (node (lf 13745439023113) (lf 9150539918246993887276) (lf 13745439023113) (lf 13745439023113)) (node (lf 12349390998) (lf 134699570495500) (lf 12349390998) (lf 12349390998)) (node (lf 14832853205) (lf 891795196571336726) (lf 14832853205) (lf 14832853205)) (lf 3342703)) (node (node (lf 4228112407) (lf 9150620987438333214772) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 16443179112) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 8191120070829955956772) (lf 127008828350631) (lf 127008828350631)) (lf 112157300195339)))) (node (node (node (node (lf 286739) (lf 1026943869403299936) (lf 286739) (lf 286739)) (node (lf 53330676293657) (lf 8412670166292385923136) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182403) (lf 6272523563778688778248) (lf 125908377182403) (lf 125908377182403)) (node (lf 60480320979018) (lf 7305793449980110340134) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 81000833945388945089052676) (lf 8855337958876459368472) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15503581351) (lf 8412697194487219961932) (lf 15503581351) (lf 15503581351)) (node (lf 121509793849541) (lf 74773770665992) (lf 121509793849541) (lf 121509793849541)) (lf 2105581)) (node (node (lf 945840594210685075) (lf 8486457122796149047324) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16040452267) (lf 136354475212896) (lf 16040452267) (lf 16040452267)) (node (lf 9003002017000365523092) (lf 828747003763834900) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260711)) (node (node (lf 12416458905) (lf 7527136372163099492404) (lf 12416458905) (lf 12416458905)) (node (lf 12819194011) (lf 1103478676064174106) (lf 12819194011) (lf 12819194011)) (node (lf 14967070927) (lf 891813891624452122) (lf 14967070927) (lf 14967070927)) (lf 810733703893778460))) (node (node (node (lf 872488965) (lf 1080990363466727526) (lf 872488965) (lf 872488965)) (node (lf 8264866511433774596240) (lf 9150611986836148224064) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12027628456416746422278) (lf 7305586267904576503816) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13503521126143666798638) (lf 882802289357127728) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 139275) (lf 9150566928849641881624) (lf 139275) (lf 139275)) (node (lf 101166882275464) (lf 9150666036628746534988) (lf 101166882275464) (lf 101166882275464)) (node (lf 6376005711) (lf 8191020978444014092300) (lf 6376005711) (lf 6376005711)) (lf 3227907)) (node (node (lf 117108525670547) (lf 1035913683316555804) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607919) (lf 16643981418) (lf 132504104607919) (lf 132504104607919)) (node (lf 1843353) (lf 6125012669280108625942) (lf 1843353) (lf 1843353)) (lf 3195205)) (node (node (lf 18143888236565) (lf 918833287144243252) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 1103490771363348516) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 7305658338692754096160) (lf 6913040483) (lf 6913040483)) (lf 94565113888779))) (node (node (node (lf 13221601413) (lf 8412417942723020161048) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 8043735289215570313288) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 828752500516749320) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129789599792) (lf 122058139484240) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1695879) (lf 9150666008041444212760) (lf 1695879) (lf 1695879)) (node (lf 24741830492172) (lf 8855473099850629562452) (lf 24741830492172) (lf 24741830492172)) (node (lf 62128917192783) (lf 7453223273088327909388) (lf 62128917192783) (lf 62128917192783)) (lf 3293453)) (node (node (lf 10256524826167014998022) (lf 8412580083304722071596) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557064724) (lf 134699301863432) (lf 3557064724) (lf 3557064724)) (node (lf 50033282596890) (lf 828759098526138390) (lf 50033282596890) (lf 50033282596890)) (lf 3211615)) (node (node (lf 990879889489084564) (lf 8412724202890844700724) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1153027620231119024) (lf 1103486374122078256) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307497435301) (lf 891800692518862880) (lf 130307497435301) (lf 130307497435301)) (lf 12886007872))) (node (node (node (lf 9740205138888510980100) (lf 8486313005409049673752) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148056197) (lf 9150611991234194735176) (lf 12148056197) (lf 12148056197)) (node (lf 120410282221763) (lf 891813890416492552) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007251) (lf 8191264204709729747014) (lf 2007251) (lf 2007251))) (node (node (lf 9731940489) (lf 7379562406379015110684) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 14630600794) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 7453340366678639755276) (lf 14295916691) (lf 14295916691)) (lf 3162395)) (node (node (lf 17593863929864) (lf 8412724198492798189612) (lf 17593863929864) (lf 17593863929864)) (node (lf 1515701) (lf 1103478675661520916) (lf 1515701) (lf 1515701)) (node (lf 15101305037) (lf 6051252716781923729434) (lf 15101305037) (lf 15101305037)) (lf 83571943604235)) (node (node (lf 10805829783) (lf 9150666023434607001652) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 134702925938750) (lf 15235375299) (lf 15235375299)) (node (lf 127008761233574) (lf 882795692287361060) (lf 127008761233574) (lf 127008761233574)) (lf 1008922873824018516)))) (node (node (node (node (lf 1106053) (lf 1080987064931844192) (lf 1106053) (lf 1106053)) (node (lf 87046201075363972919787536) (lf 116561118134336) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907571875973) (lf 630578719991365640) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175177957) (lf 1071947978162110502) (lf 16175177957) (lf 16175177957))) (node (node (lf 95118293082253) (lf 8412634115505134338072) (lf 95118293082253) (lf 95118293082253)) (node (lf 11208532105) (lf 8412724216084984234060) (lf 11208532105) (lf 11208532105)) (node (lf 130305886871693) (lf 5682263784414951669772) (lf 130305886871693) (lf 130305886871693)) (lf 1941725)) (node (node (lf 29139004465171) (lf 116558702215196) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450033) (lf 1080989262411546724) (lf 1450033) (lf 1450033)) (node (lf 1827015) (lf 7305631310497920057364) (lf 1827015) (lf 1827015)) (lf 3244331)) (node (node (lf 10404098780955983101962) (lf 9150449850652492824628) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1392794) (lf 1103478676466827296) (lf 1392794) (lf 1392794)) (node (lf 53332689952801) (lf 7453376403172240179226) (lf 53332689952801) (lf 53332689952801)) (lf 1026906486007955484))) (node (node (node (lf 1409392645) (lf 131948912394251) (lf 1409392645) (lf 1409392645)) (node (lf 8265006124671490523280) (lf 1116998268758081600) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 127007083520195) (lf 6272586614173472079880) (lf 127007083520195) (lf 127007083520195)) (node (lf 131957436235982) (lf 1071953475720249392) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 385035) (lf 8855446045267516456984) (lf 385035) (lf 385035)) (node (lf 10994466657705893576714) (lf 119860995244116) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731147) (lf 828744804203675660) (lf 7449731147) (lf 7449731147)) (lf 3326211)) (node (node (lf 117108257235077) (lf 10469851164) (lf 117108257235077) (lf 117108257235077)) (node (lf 132504104607917) (lf 1103464381204840456) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101239497) (lf 8781343815899115896854) (lf 15101239497) (lf 15101239497)) (lf 3211591)) (node (node (lf 17594132414484) (lf 8412670159695316156468) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362469408) (lf 1103478676869480486) (lf 4362469408) (lf 4362469408)) (node (lf 15369789635) (lf 792721500716531744) (lf 15369789635) (lf 15369789635)) (lf 864790088797028363))) (node (node (node (lf 1105927) (lf 9150287705672744402968) (lf 1105927) (lf 1105927)) (node (lf 10773132750418740527108) (lf 116561655005256) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874249) (lf 828753600028393480) (lf 57729796874249) (lf 57729796874249)) (node (lf 1153054011731837104) (lf 130854232637544) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 927837191354318982) (lf 774704904928591900) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 130304007577771) (lf 1117009263874359380) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192777) (lf 7231889365801174908940) (lf 62128917192777) (lf 62128917192777)) (lf 3244303)) (node (node (lf 1252017190627065862) (lf 8265042159511796252716) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 134152566636692) (lf 1103463281961631756) (lf 134152566636692) (lf 134152566636692)) (node (lf 122610245001371) (lf 101165136740374) (lf 122610245001371) (lf 122610245001371)) (lf 3342687)) (node (node (lf 1302559) (lf 9150593965840568942644) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 134701986218032) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 909815092638990368) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1008916276754251848))) (node (node (node (lf 13490069641) (lf 7379562404179991855128) (lf 13490069641) (lf 13490069641)) (node (lf 125906229502117) (lf 9150620998433449492552) (lf 125906229502117) (lf 125906229502117)) (node (lf 119860593524939) (lf 7305766411889671651336) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007269) (lf 1071965570347958342) (lf 2007269) (lf 2007269))) (node (node (lf 11879456905) (lf 8855301932278463594524) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 8486529217773582450784) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 7453376395475658784780) (lf 14698569923) (lf 14698569923)) (lf 3293467)) (node (node (lf 88520954929289) (lf 123156845821996) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526425) (lf 134700107169812) (lf 12953526425) (lf 12953526425)) (node (lf 14832738461) (lf 8781370839695903424538) (lf 14832738461) (lf 14832738461)) (lf 810731504870522904)) (node (node (lf 12819095707) (lf 8043681241621995257920) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 134703462613062) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 90166933454884) (lf 66527500755045) (lf 66527500755045)) (lf 1035944471588290644))))) (node (node (node (node (node (lf 90117) (lf 14227767303) (lf 90117) (lf 90117)) (node (lf 1318945) (lf 8043699256020504772672) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 16442523728) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642341) (lf 882806693175001126) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 352267) (lf 8855301930079440338968) (lf 352267) (lf 352267)) (node (lf 1324083581831888902) (lf 9150666034429723279432) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 44535388921869) (lf 7453376393276635529224) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121139304) (lf 1071967769371410506) (lf 8121139304) (lf 8121139304))) (node (node (lf 1812111379) (lf 109961632350236) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 8855473106447699329120) (lf 7449600047) (lf 7449600047)) (node (lf 46734747664404) (lf 8781559983183671934988) (lf 46734747664404) (lf 46734747664404)) (lf 3326241)) (node (node (lf 101715631349909) (lf 126455380754476) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288703129) (lf 1103478675795738646) (lf 106115288703129) (lf 106115288703129)) (node (lf 1576312652513787934) (lf 7231889373497756303386) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 1008889888475185176))) (node (node (node (lf 1335431) (lf 15033171979) (lf 1335431) (lf 1335431)) (node (lf 106113677893785) (lf 8486511185782886891584) (lf 106113677893785) (lf 106113677893785)) (node (lf 8412670172896167502018) (lf 7453151213295266594824) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906480301) (lf 891806191687614506) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835717) (lf 8412670144302153367576) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879620745) (lf 8855464088253328293964) (lf 11879620745) (lf 11879620745)) (node (lf 1062962225558880396) (lf 6493920523659648335884) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17248952545)) (node (node (lf 46732801187861) (lf 8855446047466539712540) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124826914795126800) (lf 136354743648356) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122059885166742) (lf 101165002522644) (lf 122059885166742) (lf 122059885166742)) (lf 3244337)) (node (node (lf 10537361555) (lf 8412616116499787612212) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 134700912672800) (lf 1581247) (lf 1581247)) (node (lf 17248821471) (lf 6272631663363885400096) (lf 17248821471) (lf 17248821471)) (lf 10470088732))) (node (node (node (lf 4630814725) (lf 16644104312) (lf 4630814725) (lf 4630814725)) (node (lf 11208532131) (lf 8265060189303468556360) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 6125039683181291503624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407076245678) (lf 107764488405060) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81605370723245044590002182) (lf 9150611964845915668504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 123159530176596) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 7453178237092054122508) (lf 14966972619) (lf 14966972619)) (lf 3260681)) (node (node (lf 117110136283269) (lf 8264952087519248678956) (lf 117110136283269) (lf 117110136283269)) (node (lf 132504104607889) (lf 1103475376321282056) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711950489) (lf 720658410730946582) (lf 16711950489) (lf 16711950489)) (lf 3195211)) (node (node (lf 88521223397517) (lf 116560312827956) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744817) (lf 1103492970520854566) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 909828290536620064) (lf 1876069) (lf 1876069)) (lf 1035926879402246196))) (node (node (node (lf 1122439) (lf 774702705905336344) (lf 1122439) (lf 1122439)) (node (lf 15369281699) (lf 1008916274808094792) (lf 15369281699) (lf 15369281699)) (node (lf 110514207752328) (lf 7453250292487068925960) (lf 110514207752328) (lf 110514207752328)) (node (lf 974947) (lf 8191246189211708604484) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 8264952078723155656732) (lf 5435957261) (lf 5435957261)) (node (lf 130303739076749) (lf 1008926170412744794) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901350691461298454544) (lf 8781415867995595816972) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3195157)) (node (node (lf 1302679) (lf 8265096202707324796972) (lf 1302679) (lf 1302679)) (node (lf 12819161239) (lf 134702523580428) (lf 12819161239) (lf 12819161239)) (node (lf 990912328639266970) (lf 882787997316579350) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260783)) (node (node (lf 2080595991) (lf 9150611980239078457396) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 134703463465030) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 828753601907441700) (lf 57731273252903) (lf 57731273252903)) (lf 109958276907019)))) (node (node (node (node (lf 155659) (lf 14630469639) (lf 155659) (lf 155659)) (node (lf 35736342732825) (lf 9150503900445091135552) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907571876035) (lf 5460866824533992112136) (lf 125907571876035) (lf 125907571876035)) (node (lf 13282160193960349040712) (lf 999900283486847014) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42333143932933) (lf 7822320290746845429784) (lf 42333143932933) (lf 42333143932933)) (node (lf 1368227) (lf 8855392030659290234956) (lf 1368227) (lf 1368227)) (node (lf 43985633099788) (lf 909801896888844296) (lf 43985633099788) (lf 43985633099788)) (lf 17249018041)) (node (node (lf 14161191059) (lf 9150503880653881835548) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 15033253984) (lf 16040468655) (lf 16040468655)) (node (lf 14832804037) (lf 828744804740546580) (lf 14832804037) (lf 14832804037)) (lf 3162407)) (node (node (lf 12416393365) (lf 9150666019036560490540) (lf 12416393365) (lf 12416393365)) (node (lf 12953526425) (lf 134700241387542) (lf 12953526425) (lf 12953526425)) (node (lf 123710025195679) (lf 7305703371390492999706) (lf 123710025195679) (lf 123710025195679)) (lf 1116976279532273688))) (node (node (node (lf 1597603) (lf 15301640199) (lf 1597603) (lf 1597603)) (node (lf 123708011454617) (lf 123158187999296) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172895966150788) (lf 5903633718300100444168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856897071) (lf 101166881570864) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 918828891648401540) (lf 9150539907251877609496) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101166882275492) (lf 1080976068272013388) (lf 101166882275492) (lf 101166882275492)) (node (lf 1695823) (lf 7305577262904345001996) (lf 1695823) (lf 1695823)) (lf 3162371)) (node (node (lf 99516071190675) (lf 8855464061865049227292) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030849709) (lf 136354877866086) (lf 132503030849709) (lf 132503030849709)) (node (lf 1745049) (lf 909808493958610964) (lf 1745049) (lf 1745049)) (lf 3309887)) (node (node (lf 14698111123) (lf 8043699249423435006004) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 1103478676735262756) (lf 1564847) (lf 1564847)) (node (lf 17248821409) (lf 738678306798600224) (lf 17248821409) (lf 17248821409)) (lf 954857684640038923))) (node (node (node (lf 13221568645) (lf 7379400274593406222360) (lf 13221568645) (lf 13221568645)) (node (lf 15235080355) (lf 8855355999663247949896) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 720650712538939400) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856716849) (lf 1071965575314260038) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695889) (lf 1080947480969691160) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 9150611997831264501844) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 7453205258689818394636) (lf 16040845519) (lf 16040845519)) (lf 3195149)) (node (node (lf 7822230218758660702340) (lf 98967589650476) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557179428) (lf 1103489669972656136) (lf 3557179428) (lf 3557179428)) (node (lf 52232909840411) (lf 6494001593950499291158) (lf 52232909840411) (lf 52232909840411)) (lf 3260753)) (node (node (lf 121506840682637) (lf 981883681927544884) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197695649) (lf 1103478677137915946) (lf 141300197695649) (lf 141300197695649)) (node (lf 55531914428452) (lf 7305793446681575456800) (lf 55531914428452) (lf 55531914428452)) (lf 954868679756480523))) (node (node (node (lf 1122313) (lf 7527082313574408159256) (lf 1122313) (lf 1122313)) (node (lf 12148121765) (lf 8486529204579442917448) (lf 12148121765) (lf 12148121765)) (node (lf 99740291179273090748661770) (lf 792708306576998408) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 107759119499332) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 8855247889082935050268) (lf 3288604689) (lf 3288604689)) (node (lf 1062944631225090188) (lf 126458467762266) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1745107) (lf 909828289194442764) (lf 1745107) (lf 1745107)) (lf 3277079)) (node (node (lf 18143619768329) (lf 116559775957036) (lf 18143619768329) (lf 18143619768329)) (node (lf 104465954029718) (lf 1103469879568367636) (lf 104465954029718) (lf 104465954029718)) (node (lf 14832853197) (lf 999881586957221910) (lf 14832853197) (lf 14832853197)) (lf 3252619)) (node (node (lf 6375596055) (lf 126455917625396) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 134706147819630) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 101166076264484) (lf 131407143297191) (lf 131407143297191)) (lf 1080976069815566412)))) (node (node (node (node (lf 548883) (lf 1026943867054456843) (lf 548883) (lf 548883)) (node (lf 53330676293649) (lf 954868681233039424) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111747322053) (lf 828739306377019400) (lf 117111747322053) (lf 117111747322053)) (node (lf 60480320978986) (lf 891803991053746214) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 81000834017446539126980612) (lf 109961363914776) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1892519) (lf 8855419052257054507084) (lf 1892519) (lf 1892519)) (node (lf 130305886871749) (lf 999873891047030792) (lf 130305886871749) (lf 130305886871749)) (lf 2105565)) (node (node (lf 1220629) (lf 954848890023739420) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 8855473108646722584676) (lf 12819226791) (lf 12819226791)) (node (lf 1827027) (lf 6125039689778361270292) (lf 1827027) (lf 1827027)) (lf 3309863)) (node (node (lf 12416393353) (lf 8043645206227906461748) (lf 12416393353) (lf 12416393353)) (node (lf 1556650) (lf 134700510019610) (lf 1556650) (lf 1556650)) (node (lf 14967070879) (lf 909828290133966874) (lf 14967070879) (lf 14967070879)) (lf 864776894657298443))) (node (node (node (lf 1409359877) (lf 1117019160485757030) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671624773784) (lf 125357211287616) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 98531217785703672605851654) (lf 675614716265152520) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503521126143398363182) (lf 891809488611885104) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 253969) (lf 119856968712216) (lf 253969) (lf 253969)) (node (lf 101166882259080) (lf 131955086458956) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449747535) (lf 666609717644263436) (lf 7449747535) (lf 7449747535)) (lf 3252619)) (node (node (lf 117110136283283) (lf 126454307012636) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 136355548954736) (lf 12953460909) (lf 12953460909)) (node (lf 2040009) (lf 828747003898052630) (lf 2040009) (lf 2040009)) (lf 3227973)) (node (node (lf 18143888236557) (lf 9150503893848021368884) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362584112) (lf 134701180911652) (lf 4362584112) (lf 4362584112)) (node (lf 7181475939) (lf 747685504442744864) (lf 7181475939) (lf 7181475939)) (lf 1080958476085461003))) (node (node (node (lf 11074183301) (lf 8486204919017992585240) (lf 11074183301) (lf 11074183301)) (node (lf 55528894275619) (lf 954873079279550536) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874309) (lf 7453223270889304653832) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129386946608) (lf 12348883024) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 1433759) (lf 136349643374616) (lf 1433759) (lf 1433759)) (node (lf 26391299260428) (lf 9150621005030519259220) (lf 26391299260428) (lf 26391299260428)) (node (lf 53331750395977) (lf 828753600296828940) (lf 53331750395977) (lf 53331750395977)) (lf 3326221)) (node (node (lf 10256524826167014998022) (lf 9150449846254446313516) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101716973625493) (lf 1103503963624030216) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350219) (lf 7231916392896497319958) (lf 122610379350219) (lf 122610379350219)) (lf 3244383)) (node (node (lf 990879889489084556) (lf 8486511179185817124916) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1153027620231119008) (lf 1103489672657010736) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1099008066820260036) (lf 8191246169420499304480) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 12885426187))) (node (node (node (lf 9740205143287027277830) (lf 8855247886883911794712) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15369412773) (lf 125357748158536) (lf 15369412773) (lf 15369412773)) (node (lf 120410416439491) (lf 101164197216264) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859795) (lf 909835983359918150) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 7822284264148849655836) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 9150666044325327929434) (lf 3288719399) (lf 3288719399)) (node (lf 1794259) (lf 7453367388276404027404) (lf 1794259) (lf 1794259)) (lf 3195163)) (node (node (lf 88520954929301) (lf 1008900881645305900) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416622745) (lf 134702523645972) (lf 12416622745) (lf 12416622745)) (node (lf 15101304989) (lf 6125039693076896153626) (lf 15101304989) (lf 15101304989)) (lf 116557292929035)) (node (node (lf 12819112095) (lf 131953475846196) (lf 12819112095) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 1103490773510832196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130857387475110) (lf 891802891542118436) (lf 130857387475110) (lf 130857387475110)) (lf 1008922871206674443)))) (node (node (node (node (lf 1204357) (lf 1080987063388209163) (lf 1204357) (lf 1204357)) (node (lf 88521357631641) (lf 981890278997311552) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377247941) (lf 630578721601978376) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177933) (lf 7305703380186586021930) (lf 16175177933) (lf 16175177933))) (node (node (lf 112710479126669) (lf 918817893981454360) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589991) (lf 1008918473831350348) (lf 12416589991) (lf 12416589991)) (node (lf 121509793800333) (lf 5903624713299868942348) (lf 121509793800333) (lf 121509793800333)) (lf 140753864851676)) (node (node (lf 29139004497941) (lf 9150566931048665137180) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622125) (lf 1117018059967381604) (lf 35737416622125) (lf 35737416622125)) (node (lf 1826967) (lf 720657309608706068) (lf 1826967) (lf 1826967)) (lf 3309867)) (node (node (lf 85232590831888008332066826) (lf 105565196386356) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12752076954) (lf 134702523744288) (lf 12752076954) (lf 12752076954)) (node (lf 6510329936) (lf 891797393983979546) (lf 6510329936) (lf 6510329936)) (lf 1035913685262712860))) (node (node (node (lf 2483134469) (lf 1106026) (lf 2483134469) (lf 2483134469)) (node (lf 1335331) (lf 12885770304) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 828747002958528520) (lf 127007486189767) (lf 127007486189767)) (node (lf 131957436235950) (lf 104465953325118) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 647179) (lf 9150593950447406153752) (lf 647179) (lf 647179)) (node (lf 90068884478223274941366282) (lf 8412724220483030745172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 6125012663782550487052) (lf 6375989319) (lf 6375989319)) (lf 3350935)) (node (node (lf 117110136316053) (lf 9150666010240467468316) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030833297) (lf 1103466580228128776) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101239449) (lf 6125039690877872898070) (lf 15101239449) (lf 15101239449)) (lf 3227975)) (node (node (lf 17594132414476) (lf 8486457135990288580660) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115691389105) (lf 134702523793446) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 792721502327144480) (lf 15369789603) (lf 15369789603)) (lf 900818890580885556))) (node (node (node (lf 73735) (lf 85772107743256) (lf 73735) (lf 73735)) (node (lf 10773348923200854310916) (lf 8412697192288196706376) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490512069) (lf 7305658325498614562824) (lf 13490512069) (lf 13490512069)) (node (lf 132507124990128) (lf 7305793463174249873470) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1187857) (lf 9150359765465805717532) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 14227947604) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 7305676342096147333132) (lf 53331750363153) (lf 53331750363153)) (lf 3260687)) (node (node (lf 10268893331) (lf 9150485875051465343020) (lf 10268893331) (lf 10268893331)) (node (lf 1098979476296204436) (lf 1103472078054785036) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 120410684874907) (lf 101165136936982) (lf 120410684874907) (lf 120410684874907)) (lf 3309929)) (node (node (lf 2214846491) (lf 123157382692916) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 1103503966308384816) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820014244) (lf 999887084515360800) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1026930675263766600))) (node (node (node (lf 13490135177) (lf 7822284261949826400280) (lf 13490135177) (lf 13490135177)) (node (lf 125905692565637) (lf 126457259802696) (lf 125905692565637) (lf 125905692565637)) (node (lf 119860459299010) (lf 855758701360300040) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007253) (lf 999907975907491910) (lf 2007253) (lf 2007253))) (node (node (lf 11879587985) (lf 9150449837458353291292) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 1026943867457142880) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 891789697402585100) (lf 14698569875) (lf 14698569875)) (lf 3178785)) (node (node (lf 10805780631) (lf 1026915280154820652) (lf 10805780631) (lf 10805780631)) (node (lf 16711688377) (lf 134700107366420) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 6272631660065350516762) (lf 1826911) (lf 1826911)) (lf 864774700399067160)) (node (node (lf 14966579355) (lf 8265042170506912530496) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 1103503967784779846) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 1071946878650482724) (lf 57731273498697) (lf 57731273498697)) (lf 116557293109332))))) (node (node (node (node (node (lf 155653) (lf 14228185172) (lf 155653) (lf 155653)) (node (lf 53328528793629) (lf 8412634137495366893632) (lf 53328528793629) (lf 53328528793629)) (node (lf 97926681079912863791333380) (lf 134706147213392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227529) (lf 891813892429758502) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 614411) (lf 9150449835259330035736) (lf 614411) (lf 614411)) (node (lf 10847144907794593103878) (lf 131954818023496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 891787498379329544) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121139304) (lf 122052770775120) (lf 8121139304) (lf 8121139304))) (node (node (lf 1812127763) (lf 8412634117704157593628) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 126458870415456) (lf 11879702699) (lf 11879702699)) (node (lf 46734747664404) (lf 76972793921548) (lf 46734747664404) (lf 46734747664404)) (lf 3178789)) (node (node (lf 10805780629) (lf 1080958476085968940) (lf 10805780629) (lf 10805780629)) (node (lf 136902151184565) (lf 134702523662358) (lf 136902151184565) (lf 136902151184565)) (node (lf 1576312102422429726) (lf 7305676349792728727578) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 1026904286984699928))) (node (node (node (lf 1597575) (lf 125351439925259) (lf 1597575) (lf 1597575)) (node (lf 123705863938201) (lf 1008911876761583680) (lf 123705863938201) (lf 123705863938201)) (node (lf 7822338331541218279556) (lf 666607517010395144) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1080994217999302828) (lf 909820588586516522) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 112711552966797) (lf 8486457120597125791768) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416491657) (lf 9150611993433217990732) (lf 12416491657) (lf 12416491657)) (node (lf 1062970472097464460) (lf 828743704692031500) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 17248952513)) (node (node (lf 83417800140907063963435012) (lf 9150593952646429409308) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333678096) (lf 15435907174) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1843413) (lf 101165002719252) (lf 1843413) (lf 1843413)) (lf 3309873)) (node (node (lf 120407060603027) (lf 9150485879449511854132) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575599) (lf 1103512761327796256) (lf 12953575599) (lf 12953575599)) (node (lf 15101321377) (lf 828752502127362080) (lf 15101321377) (lf 15101321377)) (lf 10469212171))) (node (node (node (lf 9463472261) (lf 16643981323) (lf 9463472261) (lf 9463472261)) (node (lf 11476967587) (lf 8412634141893413404744) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 6272613635771236352008) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 108863999836230) (lf 1974385) (lf 1974385))) (node (node (lf 1187975) (lf 125354526933016) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 8486529211176512684116) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 8781343810401557757964) (lf 16040714443) (lf 16040714443)) (lf 3293449)) (node (node (lf 6641530511650192507012) (lf 8412526040109193527340) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855301943827497320592) (lf 1103478674856214536) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711753881) (lf 8781370837496880168982) (lf 16711753881) (lf 16711753881)) (lf 3178833)) (node (node (lf 86322065875085) (lf 8265123228703135580212) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744801) (lf 134701315129382) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731139018789) (lf 101165807829024) (lf 57731139018789) (lf 57731139018789)) (lf 1116991671687872523))) (node (node (node (lf 1237127) (lf 9150359763266782461976) (lf 1237127) (lf 1237127)) (node (lf 99517413499043) (lf 8855446071655795523656) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663051) (lf 765686710423339016) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 891820485338775620) (lf 974931) (lf 974931))) (node (node (lf 2214731785) (lf 8412526031313100505116) (lf 2214731785) (lf 2214731785)) (node (lf 792728653582860428) (lf 9150593986731289870426) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461164236816) (lf 828759097855049740) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3162391)) (node (node (lf 1253401) (lf 954857686116761644) (lf 1253401) (lf 1253401)) (node (lf 12752191654) (lf 1103490769752735756) (lf 12752191654) (lf 12752191654)) (node (lf 999919527894007962) (lf 891795194960723990) (lf 999919527894007962) (lf 999919527894007962)) (lf 3285391)) (node (node (lf 4228112411) (lf 125356405981236) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 134703731900490) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 7453250307880231714852) (lf 61029808136231) (lf 61029808136231)) (lf 1117002667811340360)))) (node (node (node (node (lf 286731) (lf 14630838362) (lf 286731) (lf 286731)) (node (lf 53328528777241) (lf 112163071557696) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289283) (lf 5682227753418909384712) (lf 117111747289283) (lf 117111747289283)) (node (lf 13282196226605860044872) (lf 101166210678822) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 42334217805837) (lf 8265042148516679974936) (lf 42334217805837) (lf 42334217805837)) (node (lf 15503515811) (lf 9150539935839179931724) (lf 15503515811) (lf 15503515811)) (node (lf 42336164282380) (lf 909801898499457032) (lf 42336164282380) (lf 42336164282380)) (lf 140754200461496)) (node (node (lf 10403111059) (lf 112160655638556) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 9150666047623862812768) (lf 11745452199) (lf 11745452199)) (node (lf 14832803989) (lf 675621313334919188) (lf 14832803989) (lf 14832803989)) (lf 3211559)) (node (node (lf 101715631349897) (lf 131952938975276) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711688377) (lf 134700241584150) (lf 16711688377) (lf 16711688377)) (node (lf 15101321423) (lf 8781442897289941483546) (lf 15101321423) (lf 15101321423)) (lf 1116976278524854283))) (node (node (node (lf 873787397950718084) (lf 15301927012) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123708011454609) (lf 1026926275271098432) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172896167501956) (lf 828744803935240200) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030076833839) (lf 7305766433879904206896) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 918828892453732493) (lf 116558433779736) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 96768164659336) (lf 1117004865827848268) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465227) (lf 7453151215494289850380) (lf 5436465227) (lf 5436465227)) (lf 3187075)) (node (node (lf 117108257235091) (lf 9150611967044938924060) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460911) (lf 1117024657037197418) (lf 12953460911) (lf 12953460911)) (node (lf 1843401) (lf 909808495569223700) (lf 1843401) (lf 1843401)) (lf 3350935)) (node (node (lf 981871590655615122) (lf 8265060178308352278580) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564831) (lf 134702523777060) (lf 1564831) (lf 1564831)) (node (lf 1153045214564941984) (lf 828753601639006240) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1008900880973791243))) (node (node (node (lf 10000375941) (lf 7526974227183351070744) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 9150503904843137646664) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874311) (lf 720650714149552136) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454063665) (lf 111063023091786) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302663) (lf 1116976278525526040) (lf 1302663) (lf 1302663)) (node (lf 26391299309604) (lf 125358553464916) (lf 26391299309604) (lf 26391299309604)) (node (lf 53331750412361) (lf 720652911562194956) (lf 53331750412361) (lf 53331750412361)) (lf 3244301)) (node (node (lf 7822230220957683957892) (lf 7822284272944942678060) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557179412) (lf 1103490769484300296) (lf 3557179412) (lf 3557179412)) (node (lf 51683154083914) (lf 828753600967917590) (lf 51683154083914) (lf 51683154083914)) (lf 3342673)) (node (node (lf 121506572181645) (lf 9150566944242804670516) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197630113) (lf 134701583761450) (lf 141300197630113) (lf 141300197630113)) (node (lf 57181383196708) (lf 882793493264105504) (lf 57181383196708) (lf 57181383196708)) (lf 1026926274868150283))) (node (node (node (lf 9739988966106397196292) (lf 8043591147639215128600) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611185285) (lf 1026930673317609544) (lf 11611185285) (lf 11611185285)) (node (lf 113813212455107) (lf 792708308187611144) (lf 113813212455107) (lf 113813212455107)) (node (lf 679987) (lf 1071964470836527172) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 9150395794262824747036) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693858444) (lf 1080983764853407834) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698586323) (lf 101164465651724) (lf 14698586323) (lf 14698586323)) (lf 3293463)) (node (node (lf 18143619751945) (lf 9150566939844758159404) (lf 18143619751945) (lf 18143619751945)) (node (lf 12752044182) (lf 1103472078591655956) (lf 12752044182) (lf 12752044182)) (node (lf 14832853149) (lf 82470352060438) (lf 14832853149) (lf 14832853149)) (lf 3187075)) (node (node (lf 6375858207) (lf 1116991671688314932) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 1103490773108179006) (lf 15235342531) (lf 15235342531)) (node (lf 130857387704518) (lf 101166076461092) (lf 130857387704518) (lf 130857387704518)) (lf 13691314252)))) (node (node (node (node (lf 548899) (lf 1035951068658057312) (lf 548899) (lf 548899)) (node (lf 87045020344130017658339344) (lf 8855392024062220468288) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840344261) (lf 7305541231908302716936) (lf 125907840344261) (lf 125907840344261)) (node (lf 60480320782378) (lf 891803992664358950) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 81000834017453136398098442) (lf 7822338305145354944536) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879637157) (lf 9150566957436944203852) (lf 11879637157) (lf 11879637157)) (node (lf 112713566560397) (lf 1071931485487693832) (lf 112713566560397) (lf 112713566560397)) (lf 2007277)) (node (node (lf 29138736029715) (lf 8855392004271011168284) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 9150621013826612281444) (lf 16040452263) (lf 16040452263)) (node (lf 1728711) (lf 828750302298767380) (lf 1728711) (lf 1728711)) (lf 3326247)) (node (node (lf 6789122479188201341064) (lf 8265006135112823734324) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1556634) (lf 1103472079396962336) (lf 1556634) (lf 1556634)) (node (lf 1008928926708908190) (lf 101165405175834) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 900805696441352220))) (node (node (node (lf 2483101701) (lf 15435874311) (lf 2483101701) (lf 2483101701)) (node (lf 8265006124671624773776) (lf 9150620994035402981440) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027736546106405347334) (lf 675614717875765256) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 132507192058063) (lf 891809490222497840) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647185) (lf 8412724187497681911832) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 136353133035596) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 8781316788803793485836) (lf 5302214727) (lf 5302214727)) (lf 3260675)) (node (node (lf 86321931657349) (lf 1080949679992946716) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879686289) (lf 1103458883646619656) (lf 11879686289) (lf 11879686289)) (node (lf 1646745) (lf 7305604289999667413014) (lf 1646745) (lf 1646745)) (lf 3342661)) (node (node (lf 15944730714125) (lf 112162266251316) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362584096) (lf 134701181108260) (lf 4362584096) (lf 4362584096)) (node (lf 7181492323) (lf 747685506053357600) (lf 7181492323) (lf 7181492323)) (lf 11543085063))) (node (node (node (lf 13221666949) (lf 702645111867277336) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 8855392028460266979400) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 738665112659066888) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192107185) (lf 130854232637520) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695903) (lf 6641602571436743295004) (lf 1695903) (lf 1695903)) (node (lf 97318390292645) (lf 126458065109076) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418185) (lf 7453232280287582666764) (lf 62127843418185) (lf 62127843418185)) (lf 3162383)) (node (node (lf 1252013892092182534) (lf 105564659515436) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 134152768102564) (lf 134699302060040) (lf 134152768102564) (lf 134152768102564)) (node (lf 121510733373595) (lf 7305703369191469744150) (lf 121510733373595) (lf 121510733373595)) (lf 3277151)) (node (node (lf 990878240020267148) (lf 1008905279691817012) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231053472) (lf 1103490772168654896) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1099008066820260004) (lf 891800694129475616) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 954873081225707592))) (node (node (node (lf 9731907717) (lf 9150395792063801491480) (lf 9731907717) (lf 9731907717)) (node (lf 15369281669) (lf 1035937872572366920) (lf 15369281669) (lf 15369281669)) (node (lf 981897982156300482) (lf 999900281473581064) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16376414418) (lf 999907975236288582) (lf 16376414418) (lf 16376414418))) (node (node (lf 11879456909) (lf 8412580074508629049372) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 131956025983066) (lf 4228259887) (lf 4228259887)) (node (lf 1728707) (lf 882782498147827724) (lf 1728707) (lf 1728707)) (lf 3244315)) (node (node (lf 84122774184073) (lf 8855446056262632734764) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622837) (lf 1103489670777962516) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 828750302701420570) (lf 14832804045) (lf 14832804045)) (lf 123154362793995)) (node (node (lf 14966595743) (lf 136351522422836) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 134703328395332) (lf 1613893) (lf 1613893)) (node (lf 1071983720075411622) (lf 8191246171619522560036) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1026937272333533268)))) (node (node (node (node (lf 1335429) (lf 1117015861950873696) (lf 1335429) (lf 1335429)) (node (lf 123705863954589) (lf 9150566950839874437184) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289221) (lf 5903624711100845686792) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177901) (lf 101166478917674) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552868493) (lf 8855355973274968883224) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879637129) (lf 9150593979034708475980) (lf 11879637129) (lf 11879637129)) (node (lf 130305886822541) (lf 6051198665889813790732) (lf 130305886822541) (lf 130305886822541)) (lf 17249018097)) (node (node (lf 46731190542357) (lf 8412724189696705167388) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446959) (lf 15301689444) (lf 62126769446959) (lf 62126769446959)) (node (lf 1630359) (lf 720657311219318804) (lf 1630359) (lf 1630359)) (lf 3326251)) (node (node (lf 10404368998033136959498) (lf 7527172400960118521908) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1564735) (lf 1103489671583268896) (lf 1564735) (lf 1564735)) (node (lf 6510329888) (lf 891797395594592282) (lf 6510329888) (lf 6510329888)) (lf 85770967531548))) (node (node (node (lf 4630618117) (lf 1117024657037197319) (lf 4630618117) (lf 4630618117)) (node (lf 2617548835) (lf 9150666030031676768320) (lf 2617548835) (lf 2617548835)) (node (lf 15503794375) (lf 7305604282303086018568) (lf 15503794375) (lf 15503794375)) (node (lf 1080995317645164718) (lf 891820490707484740) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 385055) (lf 123155503644696) (lf 385055) (lf 385055)) (node (lf 11745468587) (lf 1008922871877861460) (lf 11745468587) (lf 11745468587)) (node (lf 7449731143) (lf 6272586616372495335436) (lf 7449731143) (lf 7449731143)) (lf 3178761)) (node (node (lf 99516339626117) (lf 136349911810076) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460881) (lf 1103469878763061256) (lf 12953460881) (lf 12953460881)) (node (lf 14295834777) (lf 828750302432985110) (lf 14295834777) (lf 14295834777)) (lf 3260743)) (node (node (lf 15944663597068) (lf 954862084163272756) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115691389089) (lf 1103486373450989606) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007363) (lf 8781442900588476366880) (lf 15504007363) (lf 15504007363)) (lf 954862086109429812))) (node (node (node (lf 188423) (lf 6641602569237720039448) (lf 188423) (lf 188423)) (node (lf 10773348927598900822020) (lf 9150566955237920948296) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 110514274869385) (lf 747672310303211528) (lf 110514274869385) (lf 110514274869385)) (node (lf 1153054011731837104) (lf 891817185193279550) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1140957193) (lf 94568469331996) (lf 1140957193) (lf 1140957193)) (node (lf 130303739125901) (lf 9150666041026793046100) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553310987325458780586000) (lf 7453250294686092181516) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3293455)) (node (node (lf 10671562903) (lf 109962706092076) (lf 10671562903) (lf 10671562903)) (node (lf 12819308711) (lf 1103473177566429196) (lf 12819308711) (lf 12819308711)) (node (lf 999920078253867210) (lf 1071957876451164182) (lf 999920078253867210) (lf 999920078253867210)) (lf 3342697)) (node (node (lf 2214846487) (lf 8486529193584326639668) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 134701986414640) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 87967910199328) (lf 1892455) (lf 1892455)) (lf 1026930672914726923))) (node (node (node (lf 7379382255801213173892) (lf 8412580072309605793816) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125906229436549) (lf 1080973869248757832) (lf 125906229436549) (lf 125906229436549)) (node (lf 119860593516738) (lf 7305793433487435923464) (lf 119860593516738) (lf 119860593516738)) (node (lf 2007221) (lf 8781650087062056714310) (lf 2007221) (lf 2007221))) (node (node (lf 792721505079361672) (lf 105563585773596) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 7449468971) (lf 8855464099248444571744) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 891789699013197836) (lf 1744981) (lf 1744981)) (lf 3211553)) (node (node (lf 10268893321) (lf 9150611975841031946284) (lf 10268893321) (lf 10268893321)) (node (lf 1515673) (lf 1103512760522489876) (lf 1515673) (lf 1515673)) (node (lf 53332690034767) (lf 6494001596149522546714) (lf 53332690034767) (lf 53332690034767)) (lf 900803497418096664)) (node (node (lf 12819095703) (lf 900825485704495168) (lf 12819095703) (lf 12819095703)) (node (lf 55531042054213) (lf 134703462809670) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642343) (lf 828755801064947750) (lf 66528037642343) (lf 66528037642343)) (lf 1080980466318344199))))) (node (node (node (node (node (lf 286725) (lf 14227767307) (lf 286725) (lf 286725)) (node (lf 53328528793625) (lf 918839884214009920) (lf 53328528793625) (lf 53328528793625)) (node (lf 97926681115941660810297348) (lf 134705073422430) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738633) (lf 909828290939273254) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 105563317338136) (lf 1155085) (lf 1155085)) (node (lf 1324114368157466630) (lf 136352864600136) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 44535388872717) (lf 8191246156226359771144) (lf 44535388872717) (lf 44535388872717)) (node (lf 991350) (lf 130849266532432) (lf 991350) (lf 991350))) (node (node (lf 10134659219) (lf 8486421093999130017820) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 1080987063388291168) (lf 11879702695) (lf 11879702695)) (node (lf 5704810516) (lf 1071933684510949388) (lf 5704810516) (lf 5704810516)) (lf 3195173)) (node (node (lf 101715094446217) (lf 1116987273641803820) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622837) (lf 1103489670912180246) (lf 16711622837) (lf 16711622837)) (node (lf 15101321435) (lf 7453250302382673575962) (lf 15101321435) (lf 15101321435)) (lf 1035911486239457304))) (node (node (node (lf 1335443) (lf 1080989262411497483) (lf 1335443) (lf 1335443)) (node (lf 123705863938193) (lf 8855446067257749012544) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412634141899923931268) (lf 666607518621007880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 8191264189316566958122) (lf 1957999) (lf 1957999))) (node (node (lf 774704907479523460) (lf 954846691000483864) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416589961) (lf 125358016593996) (lf 12416589961) (lf 12416589961)) (node (lf 8707854107422429315212) (lf 7010429357724455305228) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17248821441)) (node (node (lf 83418980732527781374738436) (lf 123155772080156) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124835161333661712) (lf 9150666050922397696102) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1745097) (lf 891794095449096212) (lf 1745097) (lf 1745097)) (lf 3326257)) (node (node (lf 14698127515) (lf 109963242962996) (lf 14698127515) (lf 14698127515)) (node (lf 12953575599) (lf 1103473179177041956) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490593) (lf 7305649331493499338784) (lf 141302345490593) (lf 141302345490593)) (lf 864785690750451723))) (node (node (node (lf 10000343173) (lf 6641530511643681980440) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 8486421118188385828936) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 828750301493461000) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856913489) (lf 999907981276201030) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302673) (lf 8855473066865280729112) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 1026937270387376212) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 6051252709085342334988) (lf 14966972615) (lf 14966972615)) (lf 3326217)) (node (node (lf 7822122132367603810436) (lf 810742498040643628) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187603) (lf 134702523547656) (lf 3557187603) (lf 3557187603)) (node (lf 1117015867118911640) (lf 6493992586751244533782) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3211601)) (node (node (lf 88521223348365) (lf 8412697181293080428596) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288670369) (lf 134701315325990) (lf 106115288670369) (lf 106115288670369)) (node (lf 57181383442500) (lf 999900283084193824) (lf 57181383442500) (lf 57181383442500)) (lf 12080701492))) (node (node (node (lf 1368199) (lf 94568200896536) (lf 1368199) (lf 1368199)) (node (lf 125905692565667) (lf 9150593976835685220424) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 7231916385199915925512) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 909834882237677636) (lf 974899) (lf 974899))) (node (node (lf 3288473609) (lf 8486313007608072929308) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907620) (lf 123159932829786) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 7453277316283856453644) (lf 1728595) (lf 1728595)) (lf 3211543)) (node (node (lf 18143619768341) (lf 8855392013067104190508) (lf 18143619768341) (lf 18143619768341)) (node (lf 12752191638) (lf 134699570298892) (lf 12752191638) (lf 12752191638)) (node (lf 15101305051) (lf 8191246163922941165590) (lf 15101305051) (lf 15101305051)) (lf 3309935)) (node (node (lf 6375596059) (lf 8855473082258443518004) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 16443179088) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 765702101975515172) (lf 131407143526599) (lf 131407143526599)) (lf 13422878792)))) (node (node (node (node (lf 548875) (lf 14630469643) (lf 548875) (lf 548875)) (node (lf 53330676293661) (lf 8043735284817523802176) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311491) (lf 5903588682303826657288) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076604459) (lf 1071957877524906022) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 8412616101106624823320) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433767) (lf 116561923440716) (lf 1433767) (lf 1433767)) (node (lf 43985633050636) (lf 999873890375827464) (lf 43985633050636) (lf 43985633050636)) (lf 2105589)) (node (node (lf 14161207443) (lf 8412670146501176623132) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 131956428636256) (lf 12819226795) (lf 12819226795)) (node (lf 14295802005) (lf 675621314945531924) (lf 14295802005) (lf 14295802005)) (lf 3227943)) (node (node (lf 10805780617) (lf 136350985551916) (lf 10805780617) (lf 10805780617)) (node (lf 16711622809) (lf 1103512760656707606) (lf 16711622809) (lf 16711622809)) (node (lf 15101321375) (lf 882806692369694746) (lf 15101321375) (lf 15101321375)) (lf 10201653272))) (node (node (node (lf 1089541) (lf 15301640203) (lf 1089541) (lf 1089541)) (node (lf 7084274890716363292816) (lf 8855464081656258527296) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1630279) (lf 7231799291609604079624) (lf 1630279) (lf 1630279)) (node (lf 13503521126143666995246) (lf 7305793455477668479024) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 918828892453707908) (lf 8412697165899917639704) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101166211170440) (lf 13691076684) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465223) (lf 666609716033650700) (lf 5436465223) (lf 5436465223)) (lf 3195139)) (node (node (lf 99516339626131) (lf 125354795368476) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686383) (lf 16107044970) (lf 16174686383) (lf 16174686383)) (node (lf 2040033) (lf 81370840432660) (lf 2040033) (lf 2040033)) (lf 3178821)) (node (node (lf 1286173) (lf 8412634130898297126964) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1103486373316771876) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 7231871362397781671968) (lf 1859683) (lf 1859683)) (lf 1026915279751708683))) (node (node (node (lf 11074117765) (lf 8264843990133075312664) (lf 11074117765) (lf 11074117765)) (node (lf 1017906985415508131) (lf 112163608428616) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 44535120453641) (lf 6272631650169745866760) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129789796400) (lf 111063023288394) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1433735) (lf 10201415704) (lf 1433735) (lf 1433735)) (node (lf 26391299309580) (lf 1035944469642133588) (lf 26391299309580) (lf 26391299309580)) (node (lf 62127843434569) (lf 6272631652368769122316) (lf 62127843434569) (lf 62127843434569)) (lf 3260685)) (node (node (lf 7822230220957885309060) (lf 8043645201829859950636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 29140413874196) (lf 1103492968507588616) (lf 29140413874196) (lf 29140413874196)) (node (lf 51683154083866) (lf 8781397859094644441110) (lf 51683154083866) (lf 51683154083866)) (lf 3162463)) (node (node (lf 720662262378037388) (lf 119858847760436) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 869299194036617376) (lf 134702523875376) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 125909316706469) (lf 882793494874718240) (lf 125909316706469) (lf 125909316706469)) (lf 1116998268757737483))) (node (node (node (lf 79791760533807327459983364) (lf 8412526029114077249560) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15369347237) (lf 8855464086054305038408) (lf 15369347237) (lf 15369347237)) (node (lf 120410416455883) (lf 882806691161735176) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007267) (lf 909835981749305414) (lf 2007267) (lf 2007267))) (node (node (lf 5436219409) (lf 98966515908636) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 1117012562409242714) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 101164465848332) (lf 14295916739) (lf 14295916739)) (lf 3326231)) (node (node (lf 17593863946260) (lf 119858310889516) (lf 17593863946260) (lf 17593863946260)) (node (lf 12953526453) (lf 1103473178103300116) (lf 12953526453) (lf 12953526453)) (node (lf 15101305045) (lf 1071939182069088278) (lf 15101305045) (lf 15101305045)) (lf 3219847)) (node (node (lf 10805829787) (lf 12080463924) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 134702925742142) (lf 14161633475) (lf 14161633475)) (node (lf 130857387704486) (lf 7305793448880598712356) (lf 130857387704486) (lf 130857387704486)) (lf 13690830859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123152416636939) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046200935750735069642768) (lf 9150539929242110165056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377215173) (lf 7453115184498247565320) (lf 125908377215173) (lf 125908377215173)) (node (lf 58830449360938) (lf 91266445082662) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 81000834017453136196747268) (lf 8265060162915189489688) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416508069) (lf 119860458373196) (lf 12416508069) (lf 12416508069)) (node (lf 121509793849485) (lf 5534689831825006821388) (lf 121509793849485) (lf 121509793849485)) (lf 2007261)) (node (node (lf 46730922074131) (lf 9150539909450900865052) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040583343) (lf 126459138850916) (lf 16040583343) (lf 16040583343)) (node (lf 1728663) (lf 7231844334202947633172) (lf 1728663) (lf 1728663)) (lf 3195179)) (node (node (lf 1269787) (lf 8412580087702768582708) (lf 1269787) (lf 1269787)) (node (lf 12752076954) (lf 1103473178908606496) (lf 12752076954) (lf 12752076954)) (node (lf 1843297) (lf 7305793443383040573466) (lf 1843297) (lf 1843297)) (lf 954848891969896476))) (node (node (node (lf 4630585349) (lf 15435874315) (lf 4630585349) (lf 4630585349)) (node (lf 8265006124671624741008) (lf 126456722931776) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12027736546106338197510) (lf 5903651732698609958920) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507192058031) (lf 96764003221552) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253963) (lf 8486511163792654336024) (lf 253963) (lf 253963)) (node (lf 58826892337187) (lf 9150566961834990714964) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989323) (lf 5903633720499123699724) (lf 6375989323) (lf 6375989323)) (lf 3318163)) (node (node (lf 99516339658901) (lf 1116978477548781596) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686381) (lf 1103463281693196296) (lf 16174686381) (lf 16174686381)) (node (lf 2039961) (lf 7453178242589612261398) (lf 2039961) (lf 2039961)) (lf 3162439)) (node (node (lf 18143888187405) (lf 8265096207105371308084) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738289045536) (lf 1103512761596231716) (lf 35738289045536) (lf 35738289045536)) (node (lf 15504023779) (lf 7453250305681208459296) (lf 15504023779) (lf 15504023779)) (lf 11543085067))) (node (node (node (lf 13221798021) (lf 8855139800492854706200) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275589) (lf 9150539933640156676168) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259970569) (lf 8781388844198808289288) (lf 57729259970569) (lf 57729259970569)) (node (lf 140753663541484) (lf 122058139566174) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1695919) (lf 8412490002516081475612) (lf 1695919) (lf 1695919)) (node (lf 97318390292621) (lf 1080980466318524500) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 828755799320117260) (lf 62128917192781) (lf 62128917192781)) (lf 3211535)) (node (node (lf 1252017190694215686) (lf 8043681230626878980140) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 134152768102548) (lf 1103512759717183496) (lf 134152768102548) (lf 134152768102548)) (node (lf 122610245066955) (lf 8781442895090918227990) (lf 122610245066955) (lf 122610245066955)) (lf 3318163)) (node (node (lf 990879889489035404) (lf 8855446060660679245876) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1153027619828400288) (lf 1103492971191943216) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1099004218327990436) (lf 909815091028377632) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 981894678989979720))) (node (node (node (lf 13490004101) (lf 98966247473176) (lf 13490004101) (lf 13490004101)) (node (lf 99517413499013) (lf 8855473093253559795784) (lf 99517413499013) (lf 99517413499013)) (node (lf 113263389532354) (lf 101164197412872) (lf 113263389532354) (lf 113263389532354)) (node (lf 2040053) (lf 108858631127110) (lf 2040053) (lf 2040053))) (node (node (lf 10805715081) (lf 8486367050803601473564) (lf 10805715081) (lf 10805715081)) (node (lf 7449485359) (lf 136354072559706) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 882782499758440460) (lf 1728659) (lf 1728659)) (lf 3277083)) (node (node (lf 10268893333) (lf 9150593961442522431532) (lf 10268893333) (lf 10268893333)) (node (lf 1581241) (lf 1103490770289606676) (lf 1581241) (lf 1581241)) (node (lf 14832803997) (lf 720660608143589402) (lf 14832803997) (lf 14832803997)) (lf 702645113813434392)) (node (node (lf 10671579287) (lf 7822320312737077985344) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 134703328591940) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129454243941) (lf 891802893152731172) (lf 62129454243941) (lf 62129454243941)) (lf 1026937269984591883)))) (node (node (node (node (lf 1597573) (lf 1117015860944044043) (lf 1597573) (lf 1597573)) (node (lf 123708011454623) (lf 119859653066816) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840311429) (lf 828743704423596040) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676941) (lf 7453367404769078444074) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293049477) (lf 112160387203096) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416508041) (lf 123158993305676) (lf 12416508041) (lf 12416508041)) (node (lf 1062970472097464516) (lf 6124985642184786214924) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 17249018081)) (node (node (lf 46732801155093) (lf 8486511165991677591580) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446957) (lf 9150666049822886068324) (lf 62126769446957) (lf 62126769446957)) (node (lf 14161600663) (lf 828753600833699860) (lf 14161600663) (lf 14161600663)) (lf 3178801)) (node (node (lf 10671595675) (lf 8043681235024925491252) (lf 10671595675) (lf 10671595675)) (node (lf 1432179870104141854) (lf 1103490771094913056) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 6510215200) (lf 909811792493494298) (lf 6510215200) (lf 6510215200)) (lf 1116978478555529244))) (node (node (node (lf 2483200005) (lf 1117024658043895920) (lf 2483200005) (lf 2483200005)) (node (lf 2885984291) (lf 136352327729216) (lf 2885984291) (lf 2885984291)) (node (lf 15503777987) (lf 7453178234893030866952) (lf 15503777987) (lf 15503777987)) (node (lf 131957436039342) (lf 909834889216999492) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 647199) (lf 8486529178191163850776) (lf 647199) (lf 647199)) (node (lf 11611234467) (lf 8855446078252865290324) (lf 11611234467) (lf 11611234467)) (node (lf 7449862223) (lf 828747003226963980) (lf 7449862223) (lf 7449862223)) (lf 3211529)) (node (node (lf 117108525670533) (lf 7084360466799689891884) (lf 117108525670533) (lf 117108525670533)) (node (lf 16174817457) (lf 1103472077786349576) (lf 16174817457) (lf 16174817457)) (node (lf 16711852185) (lf 7305631311597431685142) (lf 16711852185) (lf 16711852185)) (lf 3293511)) (node (node (lf 17594132365324) (lf 8855392017465150701620) (lf 17594132365324) (lf 17594132365324)) (node (lf 141300197744825) (lf 1103489671985922086) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007331) (lf 882806692772347936) (lf 15504007331) (lf 15504007331)) (lf 1008905281637974068))) (node (node (node (lf 319495) (lf 8043555118842196099096) (lf 319495) (lf 319495)) (node (lf 11611185315) (lf 119860189937736) (lf 11611185315) (lf 11611185315)) (node (lf 13490512009) (lf 747672311913824264) (lf 13490512009) (lf 13490512009)) (node (lf 140753663541424) (lf 891817186803892286) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 2214731789) (lf 7084360458003596869660) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 131955623329876) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901283135817486237712) (lf 765688907835981836) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3326223)) (node (node (lf 1253527) (lf 918828889097732140) (lf 1253527) (lf 1253527)) (node (lf 12819308695) (lf 1103475376589717516) (lf 12819308695) (lf 12819308695)) (node (lf 999920078253867162) (lf 7305793441184017317910) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162479)) (node (node (lf 4228128799) (lf 1026919678201331764) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 1103512762401538096) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 1071944679627030560) (lf 61029942616135) (lf 61029942616135)) (lf 1035937874518523976))) (node (node (node (lf 106507) (lf 8486367048604578218008) (lf 106507) (lf 106507)) (node (lf 8412526040113556504708) (lf 1117002666804592712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 882780299124572168) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 1071965570348154950) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 900805694495195164) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 9150612004428334268512) (lf 4228243495) (lf 4228243495)) (node (lf 5704925252) (lf 909804095912099852) (lf 5704925252) (lf 5704925252)) (lf 3244321)) (node (node (lf 12416393367) (lf 125355869110316) (lf 12416393367) (lf 12416393367)) (node (lf 2039993) (lf 1103472078725873686) (lf 2039993) (lf 2039993)) (node (lf 12913153249393756454942) (lf 828753601236353050) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 918817895927611416)) (node (node (lf 14966579351) (lf 9150485886046581620800) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 1103512763877933126) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243913) (lf 828759099599880230) (lf 62129454243913) (lf 62129454243913)) (lf 1080980466318344203))))))
set_option maxRecDepth 524288 in
private def p31342 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1740aa415780ba055a0a8c05d02a111a60428468812301fc048409580fe02523b2c4d709111ac63b586b08e131dac384475f8eda3dca355c76d0d551d763b6875e8e5b1cb43b4475b8e5a1d723acc72d0eb11d36396874c8e6b1cb439a47578eae1d9a3aac7570eb51cc63b287548e031d9438046af8ede1aba383c76f0e611ae63b78706802f1ae400b46b58d6a005a358c6b1002d1abe35780168d571aac00b4f0780be3c1a792c10500ba3c927eac1db1fa9175633c85d486b319f41ac444380d2110a03ec06300f9174e33c85d28bb719e42ed45d78cf2175a2ecc6790bb1144633d851086b719f41ad468d8cee1a321aac67d06a93ab60258eac9fab020408181b103313f4e354869a9e5f039c7974fd187961a6c30f838104fd3f3e31182e69f9b0bd407583b106413f2e311849e9f9316a47e3c5ab0d353f160fa85a504613f0e2ca8fc189e6158a395c7570e551bc63b686f09f7f01fc07082cb0076023a7dec29f06d93eee080816702a13ee6014842a9f6f07c406c4fb5805610aa7d9c15b02213ec62ee80d30c753ebe18886429f5b131c2fa4fab8b8a2c4a142c05f05093ea60ff836c8db7018c7d440c38db6030a7d4c5310a5a01f27a2c05f1e893cfe79f80929f4f132406c4fa5865a03627d1c32f01b13e8607c80d89f3f192c26f4f9d8a360db27cdc7370d793e661be83649e0f0be478347438ede1d0a7cbc30501b13e5607a80d88dab016c06186d50eda1af403880071e110cee19d80d89f2703ec1184f8d80a202a239dc51b06d11b6606186d50db21db43b586bd0e763e342184f9180ce0c1c06c4f8f88aa13727a5c1e501023d2a7c6c00900e13e2e02780ae9f1314642f84f878062024a7c2c6c10e313e06256805b07be3e027c1c05b1f03113c2194f7f8e8a137a7bec0f50cc11b7e36f80c29ef7030c36a876d0d7a01c27bcc051014d054e02d816b02a53dde1f1847c9d4316647504f758d821d227b9c6d501853c2678482849ee30e741b64f6980b63da27b7c2ff0e253db636087228dcb016c03786bd0eda1b940a94f6b81ca01ce02d80729ed300d40364f6782d6039417987129ecb016c01b845700dd3d8e1d883249e2f1664271471380b63ccc3ab8713050600440038f169e67016c36286ed1e653d8602d816b02ad1ca63b287289ebf3cb437a4f1f802e030c78f86ae8e371d5c38d4f5d8616190a399c76b0e651d0639687409e7f3cfc06146d78dae030a750c0c309c63a8436a4f5b8616195a7acc40b04d13d5e36086cc8573020c15c4f478e9a1cb436946d18e361d5c36848a781ea0b7c7a346b78d6e1d3242ac8550236047c4894855914e048c42a4f5589d2140236ec6dd01853d4e1bb83d09ea30a6c1b64f4f852e0db27a6c3d71dff03cc77f4f4b820a1aca794c0f11e511c3e3b5870e9e931bfc360c76b0d813cbe02f8f488d67017435946e981aa11f2359c0c30db21acc37481588e2f1c5c79783228303011c0c04f49806601b2365c76f0d953c0e78183229e8f013c0534f4581861b64359870f05113d0e3868f418ede1c5a79ac05f1e693cfe36a876d0d913cf602880aa9e530114053470b808a011c0ea46bb8e821ade06186bb0dbd1ab638587130d5a1adc35e873f1e513cee36c80c29e533ca40384f398ed61cea79bc7130eae1cfa79ac24105093cce036800502a13cc63658f2f8ede1c82795cf2b01853cb63b586e89e571ba43b586d88e4b1adc3924f29801210ca77fc1c71dfd3c9e3b686e49e37017478d4f0180ba00d4072816b00da030c78086bc8def1d9437b4f1180be3c440614f139e261c2a792c1e302a13c8e3b6870a8de71dbc37947378eda1cda790c19b01861bcc78fc76f0dad3c7637d82169e233c4436e4f1b820a3c6606186d90d661ba40a94f1782a201b478ac6e51e271db435e46e38ede1b8a788c2831e1f1adc3894f0d8b661842785cec70a453c2638980c30d6e1b72783c24105053c161908f0381861c7c780c76d0da93bfe02680a69dfb0a4c2f74efb84e63b1277cc33f0cc13bde30486829deb092c33a4ef3867a0f5a778c07908c53bbe106859c9ddb057c1b44eeb813612a2774c67f0c021a0a1abc67d06ad3b9e18c83b29dcb19dc34e868c9dc7091c016454f89d2153a1c4c13707113b8610883b4871319dc1c483568687083c1da413b8cf604ec1ab433186860cc406c4edf804e00a42e04edd8af2026c11381d29db7093476cc31105813b5e18682c09dab100c00b872f0eda1aaa769c01b00521092768c24507313b3e1ca83991d9b0914765c30f05813b263498571046608c40f983d09d3f0fa474f4ec789820fa423e4ec58cfa0e041aa417382e63b0e08381448003001c00082f3050a3b06191870b0eda1c7a75fc0cb01aa08c20c0c06301ee060403e4ebd8e7a1bae3b286ea9d7703440164247848e19d275cc4c308f93ade32b866106163ad626580d89d6715c42524eb1895a1382757c0f703e205e41184ead81ee018c0c7846100f93aae0c285468e9f1db43a74ea982e6041c0a342398ae212a2119c239018e08ca753c0fb06893a9626e8ea38e6e3a863b687449d3f130423a4e9d8cfa09cc2ed426984fa09a40164e9b8af21a6a74cc5710d353a5e14983689d2b119c2a84e9389de13c40164e918d0e199c1a54e8f863e194a746c31f05993a2e26a84d91539) (ReplayFast.packedGroup 6 0x48c3bc47bd8f7a1e4408f87968f7b047408d87bca30702340df51818cfe1a0a8bfc4eb0ce945f6353869a8a070ff428186690b9545ee335834ea2f30ff48bbc5b30b8d45c60af853522e145d62b985aca2e70dcc1ab517189e615748748522a2df0fec30385c68d0b17243318684a2db07cc885516b871a455a8b4c69903a6074402680aaa2cf16dc2e950db8baa174c02b90daa2cb023424751638c5216d430844198c460294174440b881610640164fb980363ee28b0cc591c06112c702515f887a17c28aed04f00e1456e0898500a2b319cc29151578d421a328aac31905a508ae11583d6a2a7186434d51518af21292688cd151a2206cc652514f8d320ba28a6c4b90c661d5c36e514b8b6617228a4c4670c21451e2338616a28b13a408f8500a28713b42b1507d896a41f28a0c5b70ce944fe33e869aa27b19d41268398a277020c17886dca27311dc23e856b067544de04284b70ebd44d617f81ed1e7544ce07a82d7015544c607d9106a25f15c4249869aa25b03ec895c1f501b144a6024807c94ef181c3018a7694df17f430085f914dd449e30185cca24b16cc2e55123890612046545121863e0eca838d0710861447e0798caea23b12bc22790790869446e32587178c1e1c5a88cc0310906024288ac2c722291c76396871ca22f014c0a55115811e1b4415c51138dee1b3c048511183c604140cc4ff99ff21b32887c4c701b144367ab808e8c63183c318510b861e0362884c6af0d7d441e0f980d89e33017478c4f859f0a0ae2882c0570059440e11f82c90571440607b818f00f943fe2de8674a1fb027417450fb897a177c2194f319e620c8a874c4c121d13cae0ee8f2b02ad43e6292852d084943de17090f581ea02aa879c3a3072543c62bc80a503ad43be2d885c8a1db0e1c1ab50eb84d60d520a7c6a10d3505260a7801b029143a61f48442a1cf1a7434d50e580fe020c871c25505a1438633585caa1bf1864330442d810a01fc24644238846007c21650dd80a2125486dc3e3084943662768510a1af029425450d58ad60294869c1a703a9434620d8510a19f057c29150cd8d4a0cfc32c50cb84e60d6a864c6a30d35431e33985d50ba6015c1f28424a18b057c1b350c3834e0e52860c6a704520f4a85fc39d072942f62dc85d2a177069c2af50b9849a19d285bc5bb005942d635290b3867e0f5a858c6a50d3542be28090ad8cca1a1a855c2110b3d42a609f85109fbf16ec7ef50a787ea12a2852c1a7067713cc2af432b86560cea10ec227043a0362851c53b01f608ba850c31f059d427e09181bca13b09cc1aa509b87160f5a84cc39d0769425e12282c0a12b021403f9090a12702140419088a123135c245508f84060f52846c08100fe422e10781baa11316cc30b508789d21542842c05f0e7e3ce47878f3b001a0a12841c0f301b1420623c847d07c608e283fc6cb0e7141f61ef845120f710cc83ccf9b00e141de79386c8873f0bd41d8839ea0eb00dc073845700e141ce2b981d6a0e33e6c037506f9a06179467c506d8ace15c40d6801b015141ae02280a8a0d31644279855ca0cf188c25350658196032431f50638a2e15727f0c675048e3f82830c1e902a1417e27985670b0e157238bc2c5047e1c5a740c1f1078208da738c03500e139be73884b1097639ba738ce81095e39c282ec5e70ce9416e02982aea0b3170433a5057878e03ec77f81c7009a0b8416f80a9206a15d433d904aa0ab15dc34d505387da0fac33a50518e8210c2827cf13050941367f78424a0970f3434d504989d2153279bcf37050d411e22f807ca08b1af4821c4b10ebd41060188455090e01bc81fcf5701213c4617c824101063c4281ec3331e513ede0328fb6a0770374018806ca07315d434d503784023ad281ac355029d40ce1ed8430a063015c21246fd842e024436586fca05f3fbc214502d850a0054219501b8996406a75ac3171d693cde79b8434a0573d2410b5029890e0242813c5e31a0140967f38f68a0470b8c34d43bf877e1a6a810c3e10849407e0158426a03b00242184f1d8ebe3c727bfc75f1efd406e18b8640a033009c13f5017825e0984016501582a23d7c0cd5013848e09fa808c6c100e1403e264900d87c2110a805c6bd20133c8c14150078bc63dcc79a50058bc6400e1ed8432a0030c5c7d3471785e21c5c15d4fff8e8a13727fec02706ae09fa7f9cff30d993fee36080729ff31b040364ff787c210a27fac06d0d7a3c9c0a94ff39e5a05427f8c1af1e513fbe1f383e50ce93fb602782e3093a02aa7f5c1e70ebd3fa60368f151e493f9e35e8fe59e4e054212cc2590e121c627f1c4d509113f8613f8fdf8b7200b27eec4e91fb70fe427f4fd99e5a05627ebc7111f771bac0ac4f8f82d63c927c3c70f05053e0e1448f739e6e10ca7b3c10502b13cfe03f8f3e9e13017c78446ad80c21ab2780c1dd1e013d8e0748f8e9e2f12c478b4f4b85ea3d8a764c2ff1e951dbe2bc8ec88edb07747dd415383ba054a3b5c1dd1ecd1da62578f828ecf01fc7c3407180b601c2036c05b00d901be02d806e833302040cc428380be0a0a049c07f0125025e03f80968577020c15d419b8102066a0cec081033910ce0308432811f01fc047446b810a11aa218c061086110de0308436886b018421a428780be0a1a144c05f0511056602e815882ab)) (q (ReplayFast.packedGroup 6 0x16843f5852501ca11140348065004200640a581470cfa0d4c0d7869b1ace37042278d5f1ad637ba6e0c0e500ca35846f88d6b83ba20526b3c025003210a430f8424907f11140348025003220fc6b5850f085210940c58d669ad737142278dc0907f372c2278dcc902311140348025003220fc6b5844f102239a46e38dd38a1e10a46b384249b8f062c0c28dc6902316ac4084d6b80d2009400c8e631c8e374c2878429084a062c2d58d678c3e47da41fc7eb00d20194010801901ca20fc7318e471ace143c0c581dd0296051c1a981af102a37d241fc44f08a23a1240ad02b1ed11fae222806900ca0094010801902ca1fac2878429084a051c33c861f1d3616ac2d1881102d6359c2278d6a9023376c2278dd28fd701a403287eb089e398c6af85a5107d1fae7348d610b4a05ac6e64789a3f646ec40e87891dd220523c4c78923f6349c3f591bb103a018c72d88111902111c6484e5b903a111403191e5102231da3f5c44500d2009400c844f23da396c28791b108511e263c48d2700d21fac8ea845923da396a8eac7eb0f1201a473284551ced1fae8fd91bb103a01a4031881119111e26693878923761114034806323ca1faa3c4d1bb1a4e11148f287889a53199c1a64d2780d2018c8ea8c219842349c22c8d28a40315d427585109023180440851d5a3aa113c697c4511a5d20463038815236220428eac06323aa30928ffc73d1e721bac79d800b02a147ee2cb91faa3fb112463f51fb89b6166a3dec78b1dd21a243c386070f7947e62db85d4a3ef008400c814b028e47d633e8e9aa3db47b422291bb23ca47c48f9c44b1cd547c60348e76a3df077438951ed888a115c22891bb00d2479473051e9a162471a8f1d0af0ff1471e06680c523c535ce0ee8d729cb738f422b844b1c9138f671e84511c8538467228d97889639023c4c0691c89136e03480630f12136c3f5cc710eff116472444db8efe115422c8789099a134c26d84d9088a46ec0348065238e05948f487eb23ca357c41fc16b1b951fae8dd80cd018a01a40338065004a00641188237038207241e583bd0fd6151c33d869b107e109c6af8e111cb63b246cb47eb8cf21a6c30f86190fd547a68e3877f08b21e24034806523d205a46b451e98f121dfc22c80691a5120fe30d883ea38f1dfc3c484db23d2471c22c806900ca35a46948191006604047fa8dd4a3d704047fa51c788b246ec8e350d189d615d486851e98efe11648dd818b238f1a243c5501585fe3caa3bfc78900c601a464391c7099a136c3bf8165031606446108c4900c601a40328c3103ba04040338c5b01a2033478c82f905fe318463c85950a920e4480a8c3ca38f018c03480d1019a02140408c83187a1e162ac85948eff01a43c4806300ce316c0328c31099a136c06680c50efe31241188237077a31e40f482ff1d9230f40e181c1182a308403f81010d651dfe22291bb00d21e24031854700ca30c42698c8908a631f48f28c2102ce1e2c3bf860708361e1286bc62321ad1e2626c8789089a46ec41fc689107d1e26227844d099a134c22291bb01a2033403191c718ee47a42a381650f1216528f4c44d089e018c8dd8445088e32048f28c27238e474c06880cd018a14ac8f486a5046e16548e881670f1147a6031844d089e111c640850b088a31048f3cb550d35310601280190c3618642134789889a113c03191bb088a111c64091e5184e474c5aa91c7019a031462091d1032208c42a382370f1215dc1e5869aa3cb062c2878546988307742a48101202a054462086e70ab21d0c8f08c8ca3c7064411b51db81a200948ed51e187be11a278dc1e31e35477e27484fe981b303460781b5186d30360db81b11819477612a85cca3b7186c23b51d9a39631c28ebc06900c631c42268c76a3ab01a40318c27089a308283dc015000e41ea8e9c06900ca018c61a844d186147460348063189a113462451cf8c32174a8e6c4050e0e1afa3c4c7830f12134c30d877e983f01940318c1ea397113c22a8e3ca3931af439b8430a0ff41fc04851c780d2018c8e38e7b08b2321a8e3c44f089a324a8e2c6210d35470e08f85068f131e0c26c8788a3830dd48d94d0b9eda0c8a60fcd0b2382307c032806302ce30b28e0c0651a16018c6234d0ba38205ac0b68d0aa38334540b48d3ca37f3f5c142479b9d361e6a8decc3302ce30928ddc37f236546e60808f189a1b05ac0b68d0ca36f373422b8ddca36b11446b647bda3621e123bbc7bd0eed46ce033806506d146c60348067235f16dc2f851ad8d861cf42278431001201ba8d5c249066e0b021cfc1df073d46a61798f088d5b1ab414251a78ce6093a8d2c23d23470c04142501189ba40443a451a1808a03c403e519f9d76110a8cec4c90885466e06a80cb02f608da88ac4950e370f8c23a46f9820606d40cd46cf858e1b3c0cc800500224452367c6f90dee1c6c36782b9000e023a8ccc54b03390e860f6830386060e8288ac2f122293d9e0f18f66a32f01740f586dca32b03cc0e180a6a32713d41f88674a3230154287842aa31f0c1c16b82490581196e32d86910cbd46360f48158a31715ac2379068a02b078c08281b102ce40528c4c2030769461e10583b4a30b13141f8847690df08748ba47818f0221bc428811f121d21be08d812311451e0643788e5023a26e23bbc7770f02) (ReplayFast.packedGroup 6 0x30542928c18990b08f41798c851be930662228789089e359c012808718320064212849119aa47442d5912e99ab11142a3868b0d3530662228d67004a006421280cd018a306475985790462474260cc025003210946b384a4982b14c426785a1107e305460c8cd5089a064429b91d109b61a2440e4cd583220594080806700c6322c62e8c4b096a0f7c0ee81510dde1d0421b85e3192130960808cfc9833335422280250032306429584249833335460a883f032205942d0810100c611fc24a8c191a5e312c0ee8c249a5f168401c8c15107e06440b280e323a2077426d86fc9833305426780631832113460d4cfd85e61ef2612c1b71fe6309267dc6710a451ef60ee87bc99ab30547424c8780fe021466a4c15899e168441f819102ca305422784511bb930560808c148f7b03ac78c477f8a7608ba3acc10102a1154e8dd87bc899f133c034877f0b42133c2a98758902b08f41798815190b3e1c3664c79819a031400c822f046202a42d4849d22f92056165808e8eeb07ac0a845538322154c03480670eea05a40808771102a0ef48e385a518f211647098e331cea3cbc0f58fe698f305a4034806700b2385473b8e351cf60bcc0748f2f03d6411240ac77500d2019c63c8e151cee38d472f82f301d2205263cc06900ce11647098e331cba0bcc07388148eeb01a4032877498c30c7c1dc455398f2154c6304c79878e11140348c791907372c22a84571ced31e606780c5004a006462083450c4618842134c61878e471c2d483c71f8e471a61ecfc9238d154e22280690f12154a3acc4cf0eb201a46e8806908b237523bacd6508b235a23accc3d09b6133c22c87750b420394019875918c1136e2cb84da98c301a40328d68987b133c2d0806500d23594080816d182b03940198ff48eeb133c2d0816d01ca0314034806700ca00640d781b703621dd47098d6519f6366c0ee80a70586305445382d71be638847b4823d05f23e1260ac06500d235940338c3d1c251dd6267806900ca11646b484cf08b201a40338e150b4206bc2678459182a06dc034877519f9316e2b584a48eeb033401081ad099e168406280190152029c62d88a705ae116422a806918f2320c24a8c611bee388c04287749907116422a8d2e98f301a425884ad18c212542ac8e6298c301a47394c5b83ba05b40728c3d8e2601a417982ff05f238b41c88e1a982b06c40348d9c8eeb0be4780475983ba38422d1c1dd01ca38422a9cbf308ae2ff2267c06900c6168463885531892133c642859700c601a40328c3103ba04040b381511e5a1bfc3778759169a03340628021003203b410b81af036e06c460a8c3d0152029c0d6906d0c46152434d85a3190e12c42bf44cf80c601a40328c310b4231c42a98c4903ba04040b381511e5a1bfc64280ed09b6085c0d781b7099e305226dc59909b5133e076806300d2019461881dd0202059c0a886ed0e4a1bac0338c5b018a016400c80a70586320c6308c7905ae13642678c690eea0bcc0614c8380c601a40328c3103ba04040b381510dce3d040338c5b05f2090415c4c79818a006405382c300ce01a40318c5b05ae31a417980eb064520660db8818984b00e440cc0df0121154e034806300ca30c40808c25190a471c031806900ca30c41de8c7903d2019c62d83c718d20bcc79a80ef0aa61acc764807f187a070c60a455380c601a45a680d1019a12c426684ad099e321c64188190b2a154c8ed8df0984b16ac79a8573088a1494742806300d22d346124f358322019c03280cd018a08bc1de836c9023009400c856f102130966b3869a8dfb06dc37e45a1984a1684742c06900c63a1463e8c8508a63222742c0631d0a391c6404e858892111c734c063192139962298c849cc301a403385f09cb7111c6194e47889a47f271ec447190138460b5902b00d937c686491e8984b37c422b8455184a47c26fac2cb012537c661285a100d2372e73084591cc935ae30c91669a5f01a47324c2588a2113c22585a11cd530860b58d628b43111441f8c210316143c010801902960d4c01284291ad616842bd8dc69843372c6108d2f18490f261e4869a984b018c6124dcb9842018c227844d184d1ade35b84e0984301a40318dcb184137be36f87590afd374e11e82829b9720fc2d0857b088a009401080190a1e35ac0c5842902960d4c6e3c5d51b8301a40329158907f018c6e08dc7107e31ca6e3cdc1089e475a6e0c06300d231c43bfc77f1c89349e107859e9927039c179875f1e321af4002806c991f09541a84c7f85f23cd240ac1e90e2520462b884248fd7187434d4789804a006433d8679085116863f587891a4e018c40888151926349c3c487eb1022205422285a10b4631fc2238063191e32046b5c50f1acd323e03191e698ff20443f580631a4e1e246488815888a018c0128019089a112463f8c8f18e6143c2128d670b46062c8fb48118fd61e24693844500d2018c0128019190a31c4643818b0b4620442298dd318f920463f5806300d232223f5c7891a4e47ec3f58525089611541fa806900ca008400c8e111cea35940c585a50296051c6e88353035e03940b581dd102a37ca3f5cd2700d21fac0c588111c8a20fe2288e52902301a4227877e8fd71e248fd8d271022168c2228069004a00643f58dd31c791fae693878923f620442d285a3107e))) (q (q (ReplayFast.packedGroup 6 0x11fc40b80d7062211dc1f48812902f1e143f4847f058200ac23b84c50982204e04280830be6331441b47f78bca1ab2216c7c9059e1ebc3d887e908fe10b440b87b30fee1a6434880f30b5a03d43d88817010a020c30c8cc11c4e38946db85992126204a660c0c90f0a0b041228cca98c719a42a847f78f62205c3f4847f0156013402280ad035e02c400180b70102021403f80830fee389c6c38c631a42070c6db816d00da1b0c38082170b32122a3fbc47f015600743c282c1060a11fc0558045009e0ab23f9c1a70ac110b63e482cf0f5e1ec43f4847f0d321fcc06580f108f211dc015801f07c60fbc1f4855f102e209405781c50a221ecc3e487e908fe02bc30c827f08591fce3d887e908fe1a6461c8f3d015a02ac00e801f008a013c413847701ae1304160842d0f651eae0d38398885b1fa434c86910102020c30c842d0f5635ec6f48de7038616b46d1859910260ffc3f947ab88c61eac3ee83f90fed1eae12a87aa9873205c3d8c07f01061ec241cc827015602bc0658d9d08f1209e00f804d21b211ea412c0c901960b0401584768f5f0b3c3e4807f01061ebc3d8c8390f62186487188248f5f1f24167807f0106209c61c8cc11b06094416887ae9b07020404280831b0e07ec03f8cdd0c321fa440b847f1bca360c07a90f71c52389479e8019008a387c63184550b8a1f74231832f221d360e04180850d2233ce32f86270c29330661c87c9059e209c40b87851982032416082450682332e30c86910102021403f8ccb198633441c88ce78f4e03dc1564ccb81e20ab2660c7c9059e205c3c28c39104e186400680b9010a01fc6608c871b06339c665824504fe0b04680804900ae0c4460b8cf31a0641d42f0904e9b07020403f8085198607ec3c28c870caa0c146808d0305821784011824d106e3eb47cb4ccb80fe02140408cc303f60ab4031865b0f9b132c18880d88f4f021403f8cf119ce332c1ea83b10f9a1e9a660c7850fd211fc055801d008a013c1608305055930e63e482cf0fd2205c23f80b1001e000c05d8081010a01fc04184c308ee11e4015801f07c60fc41f48559198232f46c18d85015603c46c48c39088e01c435e8737086633162da86169983020403f87850582032418880ab197733146608cbb0bca17d441b48278fd2205c23f87b38f661894042807f01060b44246861704a20fd42d785d68f5f205c3d9861921261eba40bc6210c3a1f8e84988268f6320e430e87b08f570ffc3d547cd84aa1f32167c7c9059e1fa43f19095102d1f8e3e482cf0fd2366c29687e29b3b069c3f542cf8fd20b3c84987b70c4220ba167c08501061854042807f01060b3c325848a8fd31fa430f87ee8fd320bc8728d9d0c461fa26ced0930f611fa684987e89b37021403f84d5091535a630186889acf0dfc3464d2fa0f60a1a67ec16b1edd335607386ac99173c540374c85898a31ee188863c8d5b41ec3564c79899608042ca4c6d80a6053262ec3ff22493156460889d07fe22a2620c6050bfe182458a4c3d81ea0b7c1a24c33889e320a612ca7b0c522a0260dc5b70bd930561cc82d51d9d29be2fb86050c0629e2535ca7114de29aa3bdc0310ef520fe03180f11d6920c611e82ff05052046078906a8fd713b42af479b8cea3fbc3c4c5bf005911a61ee848108d11e161248ed68ef70374886806c8ee3010c22985c508091bf626187848c771a8c3f546398c72035c31d46b585ae3de22e8c081020a078c78f45a1846245f411745538bca468a267c57903ad00fe032803f00c6133c8e98c32899f133c01f8065089e46d201fc4cf0aa6112c2278451007e39aa2a9c03f1d090f2e0e180a8807f00fc2228c15107e133c2d080630ba2154c0b48e690d6a14a41e58c4b0a1611143c4806700c631742f188330c1220c4620852523d10f2e0b484450d6a040403185dd07961dc467e8c4b191612d41ef852500c6471c1de843718f61cf40f48fba8797018c37e83cb18951dc60b484450d6a142c3c4869a8d6b1e240318025003210a42128d670ee246c435a47718d16151c37ec5ab18951ad603380631cd21ad42f18c5c8d6b1fe408e879a8ba316840b38553982a154a26dc4e709fd00fe60a85a1004a00642e8816709b61e0c87c84450b4217440b38c1509b61e0c408877101da0774267844d089e1e2441f806700c611fc37e8c1b18be125424e8c8d0ef631b435a803f054231523bdc167095e309235ac4cf07be018c227844d00ce317c2d08167182a1dc4080883f00b231b41e482a10ef6315411e86b50dd641841d946fd80721bf22e8c4cf089a113c2228c15107e174461e91d10f1203340628063004a006411883cb18f21094213850b0d3618840558c1a98f31e2403185790d36127460d4c3d8ba2133c226844f088a1e2460a883f00c634bc6428c1b18f212741148c3c990b20fc22284cf089a113c3c48c1500c6009400c84271836031400c8c79015608a43108c3c98331c3414145d1899e30542d0883f0072306466a85250a1611143c480250032008c69791c707960f1c34d85d1084e11fc3118fd101c61134227806700c6317c6368c8518a91746071844d089e019c03185d118be32346368c5509063212697c44f23a133562228cfd19aa133c41f8c151832142c22787890d3647441e5c3cb238d33f60688025092611da66ac4cf107e) (ReplayFast.packedGroup 6 0x119415a8e251fce37946f49089125d3cbe262863e9cbf24e40918f5515e1389672f89ee9bef422430b892d1b97198c3434d7b832e348211ace850f323b1c15a8fc701a2032c06a846d098a35ec350869f046a37dc60d8e2508ca3cbc6e58f869c4b27bc7128ada9edf10546f34e259d8e0afc34f86a10d2624e458581231c4a12a420a841f1ede00b427b81070a45389616d8e249bef1a4c15f8ec7056a37dc25480a31fa33b5c0164fc9841e06fa6fbc46507ea37dc72f8de5211224bc7f98ae89bef27bc56d83f51bed38a62d885f70b8d37de5788ff3127135ee3cc86771d0a119434d857109223f246f38d7a9b973f4430b84e90b6a38a44994d7b856a3fd46fb85332112372c590892f1af629ca7facfe713dd3fce09184e90a093f9e578893915b613a47144fc99f8e03540658fc89fa333145754d9b8666366a7e4c6770d3615c4199838d07ae14dc1184fc78f323cd423e4fbb8cee19d27d6c93502462b5a7c3ce6915bd3dbe7238a3b1272083c68d4f4b8246047c42d4f358cee464a797ccc513d53a1678a8e849e5700b478bc4f70ce93c562628f0b866e196a76bc4f702c2148a424c123023e2122742c3370f323b5c16d847d07c63a1276bc79908fa009476b82ed057a027406c83ad07293bc60778f7e9daf1e6423e8029035a07dc1f78f0a9d6b19dc8734e8589523a0634986609cf71a8c2d64e738d4a0ce433047998ece1e62437c30f10dd053e33b814e9cd7034c11b47998ad61e6419d4e698c2a18a456a4e63848a176272fd08913c9397619982ec9c8f2cbc26c8a809c6b42245914e2d80ae12a2714c1230a01389e13d85d89c4b12542ed4e23882a118a710c66b0699387e33484fe9c3724ec0918adc9c2b07bc06c4e13883e12a2708c05705d937de8448b009beb0174795484f823e048c4274df382460d426f8d16313d537a60918d9d9b3a14023ddc03f0f75379e13785da9bcb42245664dcba11228ca6dbc3fd2249368e13785d49b3b19a430b4d9b84de0bb26c4c20d10f9220610688809b0f0c4432d4795807e1e526c2c1230a0d1f5601f87d49b0718148bc4d7b841e13642cf4d21841e06e2423c211108d340e18886589a0304240a64cff83de08d2670c3370cc11e663cc855b0ad611bc23881ab057e339c3fa802d0952015c19a82ec8f3311bc2388495014602743cc47f5857a06a406c479985b61e643fa49b9937242244de47f5856a11940d582bf005a1fec84487f51b8217623ccc2db0bb6021c3cc8ce099f31404678c66d06991e660cb82b508ca0af40d480d919e2427c844879899e70bd40778f0299e3427c3ce4ce780ca01a42914ce3862218fa670c1ab0f8e0afc0164cdf81d24042367c2f50d9d336e138901699b3041c7fe4cd1898a44e2667c5f92301332e07491ac9977017c89a4c8781d2447261cc0fb1d01305e01d8df498230c348d54a7788a2391a417c1e72331209e33d917e903317e453b481381c640a23f9c30922611fa635186608fc7186c33047dd81c641023dbc0ed1e2d1ece0758f4a8f6315b43f947af8ad23672234c4ad08d11bf60fd86fc8d6b03d435a47a7807220623b6c57921ad1da62fb90ee8ecf15b4852465f8702432a216c05d0ed90c0e06e8766826f04dc8b942cf8152014441341a18c3a186c05d81a1019602b405587ab003e11ea0d0c61d0c3602ec23c84770f56007c05740bb904a330405540b1859e1f243f4847f0f6202c43d986210fc502c6216807f010a06840418cdd0f92187430c80b101ae0b041228cd1105e09543db40b1885a0684058807f085a020c04281a119ba18743c286190102330c3e4869101920b04122839119a20d0467340b180fe021467f80b119f218740418cdd0f921a4405d8cd1048a0b0418883050cbd02ee034807f0106021466e861d0f0a321c0408cc30d2202dc3d38d031a02197c2f08f97234a07e43888cf10e520c0a058c07f0106021466e861d0f0a321c30c87c90162003c05d80b7017210bc3d78cd1048a0b0413f8311009241bc60b90850ed11ebe2178c87010a01fc3d78c1700c61e9c83785f3106d1e9e30c861d010201fc0428cc301063374348865506220e4406c81ef0f4d1ebe05880bb0172021403f844f204e1ab20d0c7c9059e1ec43f4847f187206843d947a988f211dc276832f87c614420d0c7c9059e30e421687e908fe01fc04186190342032c41284770056007c1f183e904fe336466d8ccf19be111c77887a883431f2416787af187210b43f4847f0d3201fc04187dd1026068426284c119b601fc0418ce319be3044058800f000601fc041844f00e21af439b90fb19c10686216808300fe020434c87c90fd211fc3d782cf18721f744098cbd23b61ec43488479034203641978085010633ca409c08100fe1e1440980d7098a1304160802b049a11ec0d38cba902711e423b83ef21751f7640987c9085a01fc04187e908fe337c3ee801f199611da3eec42d00fe020c66f87c9059e30e43f4847f0fba332e26284c119b6332c608cc1119ae0a9c32d4ccb8162000c2278ccb00e11f7603f808319be020465e86190f921a6423c84770ab600ac01483e307d209fc66c8cdb199e111c3d4846300f633840a285c5194214443c047a98fba09543d44ccb801e02ec8e44cc1803a007c40bc2c101ae11da409c7c9059e30e43c287b10fd2)) (q (ReplayFast.packedGroup 6 0x17c2670cce1124d27b64f68ce18d4633824f6c9ed1bca39cc4ca91d7145127b63c089ed22ff159c1c9839d0d46481410185ac93db1e0473989ec9bcb1e04739859713db27b46d1c33722fd2bee10783990726065c1ce908b076e021c18c82e890d7348408e90cf10d527b63c08ce7234611944f68da315f6248454d920713a9368e6d18aff1bca2a726d1cda323e2238a6d1cda302460d4412882eb0732021c0cb909e9b4727446f289ac93db339c8d18da323fa2c6c4f68aad126e481e0918d16a3fb47f48f888e8a3fb475c4f74da38f02339c8d184651b4647f44968de5121547f68fe8a311bca282a8fec20f240e048c69081bf032e021c1cb82e9073a47f2903c9e3136637961ff848d1bca44926d1cda319c1481633091fd86320eda6d1c78119ce468c34783990ab6368c8eb91f18d0e19943448e9109fe17144974de584a2021c1754da39bca368a86dc33704a20b9a6f2d1ad072619d48c2852306c617ca6d1c9e5199e27aa567c3f10b81294e90290da8f031e0467047fb898a195a3c0cce7057e1e048fe8da3056a1a4c8f391f11bca2b643fd8acf240a3ba45294de588ca37946628ad2a3fb1a746704da399c2339c3c08da313de468c8fe8938a40b102c2e985db07e209ec016520384a20d2a8fec6930d4a19e48f6833b032e28ec0918d21161547ee69091f7832e0cea8f8c5b70baa174c13d83e31d7611da8f6c6a30ace1a6a6d1cda30f0147a6262865c9b470ad423286170b5e368a8f3c4fb0356157a3c0c7811ea70ce435283a31ea5475603d82ac9493277c66289dc8f030ad467391ad08ca1e04524908915b5471e1fd91d494932b1c6628ac50c2e18542d786270bd91e068e382b519ce468c2328a490f0133c667885049493422451685330a5e108c29b8149046621545248d1787fe141a524c909140e292454d83fd1a2d28b68448a2d07fe141c0918938945b2ab48eb89088f03471c15a8ce7235a468c23291e70a6614bc2118537029208cc3c091e91b3a28b44948a6d15f60fe468bc20f1a2d47a61198905140a291454c820f1a2e34642248d1ca3cf479c58d91d71251479e30b86690a02048c6fb51d7824642ba8eac4d30911474e10791d189a6167a8e3c46519ce0ad48d689ef236b185430b90890c4e16bc2da85ed13b946b61f484c108ed46ae4f1908913d9468e2b681a70abe0e6433884fb07de0afc858869b08ee1a8c06580d51d76027c0ea81d3026a08da8ccc4c50c8545fe13782e6a2fb06b41cc5179875a0e4a8adcce722b6035423e83ef046a3b1c8bc81fd0a4545e606a847d07de3b1c1cb81f70a45456e11a839919ce3b1c76b81aca2b30e641c9913183f206b23ecc03f0fb144be195912f04ce0b9a673c2350732156c6739130a26b0cdc1745131846a11bc1cc81a9035611c488e512f865600b405182e8a23b0cac17382e90146097c01650fd865643f406c510f841e082c45a50e78fb642ec2ba8ef7214a0afc05290e30ed94396098802ca1c70f8c287802d21af068c0ea50cb8c2e16bc2e94fd1857e3f4285dc2bf0fb63f4677b90a51d2615d47e850a9841a167a197c02d028a0cba84ac12d1f6536266c488f49fa33b1c29590951fa142962ba841d014612a27e8c1451fa142567638ed69fa314441f18fd0a0df181c344506d85b612a2374c6e9035941ae301860514fd413e30285cca05315d420e90a8a02f0ddc1b550118a2214fc08481449f0f15d42098f87021214423edc4ed0aea157c2378471056a11940d381ab07221fd427680191f0e019c03285750fb6106c288814503160daa7fac03f0fc91f6e3f09089007e1f6a3f0c03f0fc13e1e2ba84130a2214f40a247f583560afc2ba87f5005a0274734c41d0951397e30b85af1f0d26f606b847c8f3300a400f814a846b08d43cc89bd20520ad46f2c4651b97372c30b4d9b832e074a4ded029056a11944de8d9b1bca39a45704d9b8af2053c57049bd8af2366c4de86791fea39a434d8af70b56413a4ded029137a02942bc82b508ca397c30b866b18c6065c8084d9ba052029415a8d9b202d413e274915b21e1405e2bc814f202d40a68148ada8cdb19b42a85029814a1194578857920513fd615f80a51fe939a62bc82bf014a3bdc8158e68a08b0fc42e94ef7804a3bda820cb2f1ad22c72815c6770d3e1a6a465ca7d0a6a232a814c4e9210e065c8ad81d4a04f0ad4844501788ca38d2808c1d502260d327fec197210d3cbe19b82ec9cd339a43b64df184521a9c8ba421b843603624e5c2930be5271e110814a937b0afc15e8ec708ca271c7fe8f2f137a306c6f889f2937b272c4de84e90eda0fd427f4ffd8af219e434d80a521621a8c7fac76d081e39a477bc0d108f93a161f8847c9cd315e4207841f08fa00b406580d5034607540e98129046d271e15a84651372119415a89c709d202942bc9087032e0754089850507ea1db24e3c9cb2112271a72fd08915d1318e63186169c4b0fc47124d03860a340a6f4c24d048a175211ace85046a37a415a84651cbe2b7c5708adb1cd2185c7fe86631dee296272fd0110f3237a415a84651cbe185c2d78ff4a023119415a8e85046a37a44fa89ef13e637c430b86631ffa3bdc4d34ffd882a459a7fac66909fe0fd42e94ff386ce3f1e0fb810d03593e1e335834f0a0a09441fa85d89c4b0f8c2e94de98f32) (ReplayFast.packedGroup 6 0x185c3088ee7856a189c1c9865b073a3b9a487c331204e1a8c2328adb121e2b32813c4650662409a4e3c6a5138d409e56d8acd15863c3431390cd0cb6286418c88ff841e0ee2198c78104b20cc47d1856b0cf242c470f88fe9eb73d6c33048ff91fe409a7aecf5d0cc123fe47f8258a04f1e0412c83310a8715ac8f38f950a85387e3518e1f1cf53e8e2b591e708de069c3d5855f0ce63b3c1ca85d9061e125420f82c103a6026c011916c8f231e444fa4f958ad610542fa85db1c47069c7674e1f9b3a0cec29881a9045d367607d866091ff15ac75a45438ad6150a3c8c679134e3ba44f585b70ba619d426dc3f509b517d620a84a91e52388c03485028a8719e42a384f30a8345048b845038cf2105425485d30bb619cc1c7c04f1fc10cc619882590ad61e042fa838f0d4637dc23287911b3a23a446c893704aa15042a188ff10aa140a6cec6a3121d211e069822e8f2314bc496438f8bea0cc412c856b0f020e3c6ce8791242a37dc42347918ad6367423287910ad636742378465234611943cf88fb0d4a42c43388f0d0abe189c9084d9d9b3a37dc75a86a51461367647a8fa312590e3e2fa833104b215ac3c0838f214e1d9c423c8e911b224dc12a869d1c3e0fd43f184a90632021c169438f8bea0cc412c878108ca36743c88465071e46d412a8847121d238e08f884a908f15ac23784650d3a1e7c8448f0d056a189c1cc912503520fd41c983ab0cb63e54254438f91da238c34e8f0d0c4e19643468319071e211c1dc4d9d8ece2396847892c8beb0cc447285f4938f0cfc3f148e58ece47c23c8d0270f5517d61988d9d06620964237878108ca17d42d986171e1a0ad431387ab22f20e4c3c883ab01b20d0432d45f58ad6479c47287c1034e1eac1ca830f075a0b0406c801d0137026c0e989c703a90cc612c87810bea0cc48eb81230ad6429c64791faa42b1a9434e8a38a3f73ad44c350a79d6a2c6a847c69d1acd28463c2836490531e1490a43318f0209642fa921708ca0cc484482b5121e048c2b583991422065c12a909f224a021c8534331824615ac23791fb2432486c51683a31d6a065c0d4882903720cc4847521b9ace28c290cc56b024647ec232921902460d441a6866b0c2e0ad416482c5213e0ecc0cb839d073548666b3897ca3f71a8c352869d146247ec57f52178f02475c2fa521586ee0d92909c15f1d2d17d62fa89eea42306a419886589f4719dc858481786823e8a2fac5f5102d483e232890e902f119448789e48beb1a944cd846513ca422415a8399032e0ad41c9839d0d46252c4ed820f21160b1c1db42598bea1eac12c891904b22b6c12c85f50f02483c7128477151e25ac04684c5219a1fec50c86a30732205c561520f84b21e0423289c3151e25ac566920d811a0954905cf0d05a624c631388d78632196a12cc5f50f5646b43c0825911de235c48488d923ee24a47128477098a35ec4dc8931126e19fc26289b90d0e24da8fbc25507fe387e70f85ca91af17d43d58259235a235c7128477098a35ec4dc893d23d324cc68bc67f0d0d235e3c085f50f5609644778d1711ae1194486885d125d235e23288d7236b236c8d1c69d121d345e3d591f090bb0ffc844848d0592317212cc5f50f02096442e8d171c4a11dc26289b923ae2ab48d189869a2f1e042fa825910ba048c4a38d172347023484f9155832e0e6268bcc8f1541251e091895f1a2e25ea42ed1ad08ca251c4d88e2508ee131442e4de5867e47a26bdd1f90be60a5432d425984b2339e0918cf894231a8c352869d073225dc6bd89528aab02348fb909e84b317d43c082591c4a11dc26291ad0aaa2176435885c8aab389423b84c50aaa21ae349865690bb19e4858846507321a6c0cb855b0d462174046848d07ea174c2ed918504a2455432d485d932221ac4d645558cf242c449f8679235a0e6434d81970ab61a8c4a18d21023a433c42e42598bea155412c490f9e1a189c32b425984b21e04232890f1e1a189c4da83ff091a02344a489b98d3a195a487ceb513c5022e045908884b346b43c0846519ce27944da808b87fe3c3417e848d18ba0234045823f04b2440a40bc19721151856338869a8beb1e0440b8de50bea185448787671225243e15a846513721a948da9089121d26e615a8465211202ec4878a110ada069c0e98203217e0ed230ac5f50f02205c6f282b51372468c3c282b5235a119430a49b988ca1e0415a88171bca17d44dc51a392ca2a248d18ac68c2b42246628615158a189c2f951b58ada37de0d3869b0ce2157a524c4c501b128b61d183948beb29243c0920d102e37943c282b508ca17d43b38df7145a24a26fbc465056a48346fb45f5a35a11942fa8d9d8ece23a2524c7811492483440b8de5056a46b423291b51b3a482a906c69d241211dc0158d039a060b02905c987155a468c58d52098d3a1fea6cec123056a11946ce52058b5e19d28dad1b51361468e12a917f811a0b42524c781102e37948eb8465235a0ad43c289b10beb422430a86171492189c2d785f4902f009c014881699cf475c67389b1928e277c4d883ff1ce702342464de59982389423b8de91d75339e8eb91b493db013c05447818f0227b475a85558aaa0e624f6cce7234627b448c89ed0f0239cc50c917f15f62b0a670c33705cd27b66f28ce7234627b467051fd8526)))) (q (q (q (ReplayFast.packedGroup 6 0x398c4b8471d89da15a42af8197041e422c1dc8e91059625fa20ec08b0f5e23bc167808b0f5e13b42b4855f0352479c38e841d13351f0630d84131f0e144402684a8883b186c27685690abe06a43d78465083a1f04786862713b61a8c32e90a31cf51f0629289d0883b13b42b4855f032e479c33d8d21022614441fa841d08261f048bb8607134d1f063e089a31dd21e6c4ee471d832e19142328025128624fc8458d210742044c78690890a221ea417e83f50956333c89286330e3a440a49fc9911cc624fa012c77f08ee00ac012801f0a760cba3bfc0cb0efe39ea4a1c943135a398e0468e11891a06f44a2c3f5022614421d0c9af011a2512167c2cf08de1874045856909da157c0d490e7074218743e890fd0f470eac1c943a18c3a15a433d846f08e247b4276855f0352479c3d78e11074218743d1911c9c2311944108b010656213478643a18c3a2bea167c61d011619ec8f687af059e0e8451f482d9a42046c4168d26958f14ac461482d956a234c269853d150d0e8633d84ed08ca0e8415a8b1115f624f21d0d2050c2d0b3e1d0808b059e11948d6861d14663c348448627056a436c8a585f9139628da167c61d0ad219ec8f684ed0abe065c8f387af08ca20b484482b507260e741d9831905ce0ba412882cf06a2032c08987a8905b19ec232882d160224bc57d8d212116083c15a8113010e0ee446c8511063238443cd43a181161ebc33d861d23da0e824e3c56909da015c029851087431874232899b11de27944ed9089056a2bea11ac6191c49022e045823515b5022e4e383a10116186c7ad49c7811609641d045559cc60b021d0c3a1138e15523b1c6a51df115561d0808b0aaa11e23b0c5f912611556262855a874308d41d0855515c11ca630c8ec70b6e35ec2e984c5081e11f22aac619046a022c7638e2508fa13146bd8d1715a90e8611a8ae107421a8c045823522b6155430d920e8aab3b1c23c84c51dd50e8611a85550116456c50c8ae11572119456385b30c2e3c3417e8ac30c8a17743438665074215342be863287431d8c39487610de61994333854d0aa20d341d08fd50769456e11a8acc9dd7272c563cccf15a9155611a89c285a315e477542599e6a11ea11ac08b046a186c30c90b7011608d430e86190c362b1a11ac08b05a208d412c869d0cee24e474d8554846b0b4404582351d8e456c712847d098a35ec8ca4e638b76398a8cacb311a2e2c928add15516394386870834aa2ab27bc4c48cc1166142de58e8af1155e426e2748f9587fe13fa168c2d101163d6e34e8ec70cae19847ad84c50c8611f41f8868d053617c272fc8db126224b2437cef708fa420400f80f3232a029c1cc886f0729387e02b842885a3022c1688e2508fa3b1c2628d7b08ca397c57b8b2b0b6a387a72fc4651cbe345c5754f15832e28b2662c29306c915563fd847885a308d404584650aaa331472f82d11c69397e34386631c3f421c30b8197056a0e62662caf715d225bc660c2551d2115562aa89e485a30ad41684ac788f2035c23d802b058211941688a9715d221744b74235811608d478a8478846b456c11a89469373047c8574947866e106212cc08b04b2251c712847d098a26e44f791d7166126c606b802b0581251e12c894713de048c4d84a53835e277e23c847b01ae03540158029058245f24d8cb1d191e26224a3c1af01163bdc8ad847b005600a41f88a53128d25ee85f83b2928f022c12c81af22b62bc458e89ef155e13a409183ff0a0925060cb8396921f0b041c948e5856a43ca12cc25901163b1c23288e5121e389423e80d52412048c0d78af709d2397c15a8ed722f924a67108610921f239412c812301163b1c232890f241e24a2498c255229524a67aa8ae8921f06bc34e8e35056a241676b915891d303cc05348e5a3ae096246cd089198a2c5a3c8c11d10ed1e0633785ec8beb3d6c8cc42598116096423285f513ca3c3431386570d3a27d22face2508fa48244fa42598116119412c8555a1120ad44e782d1a2aa421a12cc1af011609648ad89e51c4a11f43fd86930d0206bc76387911dae17d212cc47b07c60fc42e989e48117022c12c861b0c32187434c86910ece15543c08a89122625940468ac704aa0b4416982b506320e640cb81bb037a080c42a8e7b157a422c84d8a128f031d9c04587811231235616989310c212136313865a8f03155404582590c3618642328acd0f020954547808d24151e0630e896a8aab270c045c2590c36186430e84650ece022c2aa892911d223648fb89088aab186c30c861d0d3215544d88123191e251a2aacaa113be15544bd408b88ca1e04426885d04b218643b388d5011647c447247558eaa1cfa426c781011609643b388d50c32186c482825506a2047c42691f10a6e242a46acce701151e0612c8767011618743c088d5240e23721bdd0f307460dec50848d58c3618744b047818c3218744bf455b867e196a2a1ca2d21e6156c66090b921fe00b2045c5430ece096430e84650c32186c46a8945011625022a1c46504b2186c30c89b510ba2792198c3410cc1096619882590ece246212cc2590ad606bc48786792162387c19882590ad6243c3c091e71f2a150c0d784710faa429c34e86790ad6198445384a9083e00b427982468a87243c3c0854304b1429e2ed85d5083e42da813c34b0cd6) (ReplayFast.packedGroup 6 0x940d089e50aab1a243038527134d0486012808b0242155423d83e307de1d842aa847908f600ac1f183ef003e00a477b86a50efe1a646f2477f8d4a0cbc288818b030a42ca2aac67b0c3615d48584121804a0484045855508f60f8c1f787618aee150a2aac47b07c60fbc23c84c50116277c30e886b0a8504862aa808b004a186c090877f0ec21f6c2d985750d0e199c4aa825509d60d3a3edc4651e1a3b9c84447bba1c60afc4a3477f811615d430d88dd21ce156c2a1839b89e20e6c89883988cc7198c1cb4761a1ce251a2aac0250242155404585751dee19ec3b084eb0a4e150c8148a73092a438c77480270f362c5a3b0c575083613ac2a145558116186c2aa90e70c36368c49745558116068449743a19c4a26f42aa4121804a11940d783a10b66048423c847b01aa00a4374d17d0cc70ad430b4121811619ec30d85752192022c1d0802508ca3c343138f0b127e04844aa89310a4e2542090c4650b66185c15a857508fe06bc1a1839d07362504090439b89de13c4374839a8a87144408988388743009476383a108f211ec2a181af01aa00a48be82b507c60fc426284650cc617b446c4663856a187423290ca8a87294c1d0c1af1d8e022c30d83a12176150a2adc61b092a44d22a1c1af12090e8604581af0a8611940d08a3312fe0e8458045438aea186c3518e7b10de03543bf43a1841e0ee441385af1d220b1430b41a18aea186c20d8e25095211f406b80cb01aa1554053801b22f90096045867b08ca13b42b487af0abe065c01290b10c3a186c1d081a111da26cc731894883430e840458569004a19ec85886190f5e11940d08663125906861d0808b0ad2009433d90b10c3618640d0861d23ce1ebc2a1434f869e25142e545438ad213b4232898f156a2c8c12a808d091a0fd41fd8511150e14e429e8b1111a60514106801f138e11dc75f8cc68743022c3d7854311de150c0128465011613b42b4855f032e19ec858861d0c32186c2ad83a11c2226ba2a1c0250116150c2b4867b216218643d7892f08ca156e78686270ab5150e01285430115198e47290888a8713b42b4855f0cf642c430d861923b618740cb91e708ca198c2a1867b2162186c30e8761241a333c4c1476195521d844b04663954e398c4bf42cf80aa109a012c08b09da15a42af81a9032e479c3d782cf0f761f6c01288d7127a2c443318a3e91af2ad4588898f147e250c49e47db811613b42b487af0abe1f0423784710f760b3c8f387db1fea1fd23edc7af147e24f42b48619083613b428887db0226157c0cb8d21162123562dd882d84c617523ddc2cf011620b43dd87af083635ac27685690abe1f0446a88f11dd223da46ac41b09da15a428881130abe18640cb81bd837a021c25447f58c3206a43fa912e8f77022c27685690836144408987bb107334a434347bb8116106c6b584ed0ad2144408987af0abe1f0430c81970f761f6c41c8d2111c23ba4473483993a63ba44d047db9cf63bfc11c47bb811613b42b487af0abe1f0423784710c3206a48f387db0f7644ba416c2cf105a022c3d791ad0c32389423b84c51af647a2416c08b09da15a43d791e70abe06a401291ad059e18644168e2508ee13146bd8d17146d20b68d686191c4a11dc2628d7b11ae1c76343867f16091b4633f8aa88cc7186469081130a221ea421083e31d7610762dd82670ba90b3e04587af059e13b42b491e70abe06a420e8991134620b43e086630da2249447d88db1202095472f912508a6167c108852b10b11b462b487af09da157c0d486630da228a44a989ff04aa24c489284530b3e083429588848da311942b487af09da157c0d4866308fe065c090897704aa15a4276871c82433c3484482fd2116348408981210a220fd4693912501c6095488186d1012520b64d185b301161ebc16784ed0ad2479c2af81a9083a26442328025105a242c49288fb11b6095446a912507f6121c480853d0b3e084442c482d811613b42b487af23ce157c0d4802513460b3c20e899108ca20b45058a2912a6023412a848d07ea0fec41c851113fe14f41198885028a08344d6482d811613b42b487af23ce157c0d4802513460b3c20e899108ca20b44bb8a9d04aa023424683f507f620e42888a670a7a08cc45d8145041626b64e38cc6905b13b42b4855f032e20b24d1c08b0f5e0b3c276856923ce157c0d4841d1322065c49689a31cf6080c29d88c3023606e24d1ca310f5e24b427685690abe065c57f8d2102362b1a4c8c19708ca25244c889a30cc7186c35186631cf5268e47689e3133227648d5820f037206ec08982c90a220fd4892499191da26640cb8025136627644a1c08d21151c76892894506a1198e29d8d9d045d1076167808b083a1c74331808b0f5e250a331c4ed0ad21ebc2af87c10cc628cc4aa893112a3181c500466388ca198c430ce910d120954303895c8cc713b42b4855f032e198c73d82030a7606ec0dc83b91d22046c16588608cc713b42b4855f032e1a1c4bf8b010cc6083c8458617058e0ee238ec08b0f5e0b3c20e871d128724bc46ece9104aa237238ec2cf083a119404584ed0ad2157c0cb87af23ce06a4012871d128616cc2938a0d22de28024a1ca051cc6254238ec08b08ca1c74786862711ae24fe748825512f1235e10788d707711c7627685690abe065c232871d1532)) (q (ReplayFast.packedGroup 6 0x187c1d090f2873716dc60d85f1098a0e3e18a863e86770e7410183b6829f053c4c441bd874620a4879414f837a053c19d8adb163a09546f98938869f044c10181d086771d9c0de814f15b60e3c58e83fd150214cc8aa414f8676053c1fa81bd004a11941cd8491069e11946c285cc892325cc4908e7315350e6e19d814f037a124420f8adb07ea19e41c791e707ea13fc28384e702461e743cd85428677053c1f181bd0676187c7d183f515b60e3e8ef8af086771d9c23d414f873606f401284651616053c1c7898912720cec557438f930a3eb449a8aab011a06fc245820d09a6232a1a7cad712ca2a24489833b89ae0234245414f837a0e6c29e8b0b0ad6187c281866d0cf20d3c0a78937024613cc19d8197037208342a088cc869f2c2c0de839b0a7a15ac8f3861f22ce150c1c7833b032e45c41a74651863e19421c7c61f0ad619e43ce84f309520e3c2ed466d8c3e15ac56c91670cda053c509466d8676065c4898d210a8745c442a453d873606f47f3450395b6475c49c44138b6e175a1cdc767004a0e6c209847b1e6a2cc2209cb0b0cf2187c2bc869b08261a8459844138d52459c597898914762c942998a811c8e17fc747439b87361194578866d0d0d0e6e1cd86990af2411423d439b804a1a0433c86a90d36187c23c847b098a0fc43408ec70bda46521a7cd21110206e20dec5030f5e15a4276855f032e0094232839b037a0d3c2a183f5082614f446e45cd92121d9449a441387ea104c2e645438a0615a42768511022606f41cd8529130e323c58d453fa1e60e8c508434f87361fd20dec39b004a140c3d7856909da157c2328543037a0fd420d8417069e14f63b28529155906f628187af0ad213b42af839b0a86065c2328511022606f43bf81b9041a14fc731853d130d14fe556853f113506f628184ed0ad21ebc2af839b09da15a430f85110226065c0de877e8f830b2c1a8477f8a5224da2a1c1970ad213b42328b090fc2187c20d87c120210e6e01285030f5e15a4276855f032e119446b8b0b0a860fd43bf88dd0eca2a841cd895e91bb2aac4c28e6312691dfe1fa84130efe2c748ee898891af009428187af0ad213b42af819708ca235c3f088dd07ea105c1a78765155d0d3e5558985126a0d3c53e48dd8a0615a4276854291af15a4276841b0a8517362948b2d130e2c6c12a906b0b99140e281886b8a522cc2431c3e308f51fd62948b088eff1dfc301860914d91dfe58c860714f919b63328f150aa1140e01290410a0611ec1f783f107c6174c34c85428a07187c20d84eb0ba615d420d85110c3e3bdc2dd83f10fb611f408480d510d606b21cdc255224d08d620d81a18c3e174a012c235004a140a090c47b07e2209a012c02513de022c11a81210c3642940d0839b11b9068609080a50c36022c11a866c82430684012808b046a04845988b1d0dd333044c441a18c3608d4045857508360684852876d073623c446b439b9dee0e6c15f8e928343106c30d81a1065e1dfa11ac08b0a4a423c11a455b8c363ad229ec53f10c508d604580250ab608d43d789390ad213b42af81970cf615a4858861d09da11945578e63131108d601289ef004a022c2ad856923ce08d42b484ed0abe1ebc49c8b0b1476065c690811b119e14f437447e1953624847318972846b08d420b87e107c6108401685bb09da19ec33a434f89a6459211ac23508ee034430c834f0c321f064e385da8ab7009404584ed0ad21ebc2af87c108de11c48f3855b0dd32cc458e906f1501156e27685690f821f8430d841b0fea35ac28884a9009a029c06480f50aab190c32d434f805a0cbe2dd85d282433bdc34e867b0c3615d474d920908fa00ac014801f07de14fc1974025811614a409089f5004a04841a7847b07c60fc41f78479098a3b1c04584650ab61ba42bb85110aaa240415a85ed2112185c2da8b149203187419b88d905d11ba6012834f08f211ec01480d5024211948be82b51c6a00941a78479098a156c06a847b005245f430e83e307e20fbc04584650bb2094416a865d0d261444089917b0dd1156e012834f024211ec015823508f2035c1608465164643cc2ad47bb853a17ca2adca3f131e0954813434f824227d42ad834f014a186c04580250cdb42942ba8ef70f761db21a7c55b0116048401284eb0aea11944808b230b66422415a898f073209540cb834f0cda2bda4a0c5bf0ce924062ba861b08360e8428884a911b307141cc455b811615d430d8121004a156c48090e707362362480c46521120ad41cd846521120ad448083f5224a24b612a898e920b01343b0c0f5014d156e012808b0c361d84873839b0ab624062ba88d691e3186c7e8808a8ec3022c090802503422c8a2aac61d0ba5048601281210a0711ec1f88827011504860128761004e00ac23e80d502420afc4a3917c824300943b0808b0242155428148e58f0a0e4a281c0270aea140a394c1970729140e30d8ef713ca1ca428189eb1dd2269a3b0c08b004a15d430d8ef70ec2429447280a521c612a2472c08b004a3bdc30d8761214a3a4c46ec57521ce23662ad88d78a224564437c10907311d8604580250ec215d430d8ef70fb6068c4358e93014239a2435c575205200b41f184a9038a14423edc3991d960e523bfc5750c36106c71283a1095211f41cc80a103463aea3b0c08b0242) (ReplayFast.packedGroup 6 0xd52478d1c104d1067e20888f10176260c0cf89a8930723c405d8983033e26aa4c1c0bb033e260a4cfc2110b3923c68b580bb082211fc436819f84fa10444d181a3033e23c48e08921884a09a42eb48f189ea23c2246c95f091923c633c819f0ce909f609e827d06b122861c3868c90db21b44d08921136d21b643687d78fae270a436c99f1326134c855853710d91f5e2748fdb134d136e0a58990891b3f7454040bb869226c48b580ba871701440ea432f94a22284090c4d3215502ee09081a7136215b4208876723760e2c4788fbb0fb6242427d801d0d2202ec3eb899103061a32090c32f137a123409089b109b610444e281970a66274e4e98a5f15ea2bac4b789df143d274e4e98a051422257c554896113be293a26dc6fd0c3e26f424689b109b610542e991bb1059136e0ca83f50dfa187c2088a1d1572203441684da943b477c4e9cad515be29642ff89d289b7174c26d8fba937b423c4d8448d824226c4197848c869f14041a7859c865f26c419785330b6e3eec20890c70d221a3428a85f10f0a0d741c9432f8b6e187c37e832e891b423c2088a1d091a2b6c55789bd15e1287630f86fd1212123420a819f0ba512365978a81164a17fc24649df8bfe277a508ca0d12be287a502cab312be2bd24e9c9d312d5277e18f8e8f0c9e136461249d395aa286456f862913930c7c32749c7803a009c3eb448d9312391c51d8e8f165d0e6e164848c82430e6c09089b1082227164788ecf0fb6175c00e802b0a66109242ac62916090e6e30f812112110e2e30f839b083e0e2a090c9b106f6069c0cb89b10822048442a8ac311bb2a7c4af8ae690ab2af45718a9b0a663f7453141219362187c2bc8eb502422c3c0d386fd0af2065c515882112f22154573432f865e459a2a0c82d0a82174a42ac4e9105a0c7c2a884650c3e12942ea808704a20b4a090c12108221fc437e85790c3e068c24f840f11ba215205dc14f03a645a4065839901763f0a4d8c08b0a87069c3ed84f30a85261627986748923130c23b408b8922022c4e7454187ea477a045c411011612444c189c28923022c248854115ed251e14685f08e330e643c286b186fa3bb22a0c54109d2140408991df07ea1ebc0cb89848a83104457044918a821242333c23f0d621c6415c4491928e42b427f83f50d0e199c33f8aeb0b6e12424a3c411157115060458541128e26c44dec4e923be0fd42808113023e26140cb8e950a6a233a4d8c4e90a02047c29a889e935f18648fc49ad8c32176a4a3c94708222b6c23389ad032e42b474a49ad87320ad46e5494788222a3a458c211077115062a0808b1162260c4a389cc930713a44c191df0a02065c1fa8113130b23c476787db0bb2007434c8990928f26ac4cf83f91dd213fc4a389c89307421c4da846713dd24867ee89c4916310444e14541811624842088ae10a8228b429f819706f21ebc54a8a5d11620fe48e1454188222b842a089830f0a26144d1c8f11d9e1f6c00e802b084a175a4c8c1d103aa03cc0554985832e0e443d78a95143a297426990ab1f3222c24c1c399032e2bdc3d7d087156a119c598454188222a7453387af15ca2c241fc8e950a82065c4b2c6191211257e2748e9492a300740158424928b012c156493588ce318a490c08b0822248430c89451269251e2738942928b1a1c33286670cfe13fc1a583f504a2175c2db86d107f229ea49ac68914b2182456f492192420fd449a86870cca13fa4a1c679228124d6208892107ea022c5478ab914b22b0c56d84d308ce1222490c9010a05244e57388cd23bd240613a85da8a07140c2e948cd953e0fe4534482d8b7616e442a4503833e23c2197c40f065d0e2e478861f0ba617542078ed110a90cbe8d8882d10a9065637e861f0af2140c19790bd10a9022e04588f10c3e2402045c5790c3e022c20881a703461bf40cf85d50ba6103c20a82631d76215423e80650a8e12941c581948dfb15e430f80a11c25048637e8120833f068c0cf81a70b7616e475d88cd10a9022e30f808b121323c4480cecf0ba923c62dd87da8faf052c440408b876e1aa4045841f082a103c1fa8411034e067c0d188f11202098c42a803f0faa477c3eb49018c3e371c85348f18c3e165406888dd1d751ebe57284e9158106560e281c3032a018c3d7408b8c3e0e6c2bc861f0822022c37e849e8117068c2bc861f0cf2022c25380a10ba6176c3398dc11fc11df601f877c913737a444d885491bb098c85347af84c62152336c08b093d140e77b849e8823140c208857709da1ebc0d38563098619b2208c5030842104427588270a861f6c42a819f01a2233246bc5b50c52184a281c50309da069c2a187da8a07209c2bb84eb0a2204fc09885bb0b72140c75d80cd119b16546e048cb80c601a4231489b819e0b02440c7e1072a07cc0e84855805a20a60d187da8a83150457247f58b76093a3f0c1d103aa03cc11b479d860a0b023bfcb0712e6448451246a187263b6c33a466d883617361f184768a8719e42dd86748a832c3454e8a6708ce3f8a29ec2930b6e17ba281c5770ce616ec2dc90e50a21124690185d687373b3c2ed414f84020e52090c767029e048401284651d8e2b7c8b1839b15a90ede33c83a18c3e3a6a090c0250f5e14a41d085770cf21aa434d861f02410e8687983a108f226c423d43a18836))) (q (q (ReplayFast.packedGroup 6 0xdec0ca838511ba0cbc54d84db21362b8a197c195070a28944b9832f13aa15e42ad8b0704aa219a197c32f070a06541c48a9b11ba2b8c1ba84db8a522af21c4c385032a15e42ad8728870b0e1446e81950a52136a1c2c37b0af2156c0ca838512ea150c2948962870b13d40ca85790ab60e144eb83890a522afa1c4c2550ab644941fe853314c90e1627a8579032a14a42ad8389070a09544db8d830a6626821c2d14b0a8a18143138385124229a21c4c5330711194647283648a8b0b4c78644f58af2156c46e81950a520cbc27a897512c6150e6c1853312b113d629485790ab62b9c27a8543157d13d657385290af224248a5860509ea0b4c74682b507323ff456144f58a6627ea26dcae7153e426c561448d804e20a21c4ca27132a27ec3028930870b21545874195a2d60652197c38522ad067e0299018832b022c46e84f5032a28cc0cf8aa70a6629cc7ee8121159a14ac462419f952214cc52d84d30a6e20820cac195071213d40cf832f091a136c299852912ba3f744b544db865e13d40cf848d08ce217429985290fae296412a83fb224912364da8aaf12c2095429991250a52293c1fe8a8e8713423c597432f833e065427a88dd07121234197853312ae048442f432f91ba065432988dd09ea06540cf8389091a14cc2948537065e317412a886c891b423c54943899326280c50d894f04aa14cc4fc8c5d09b5067e0ca84f50a8a123429483890ca2227c4568533033d227e294889f0a5214cc0908a8114b2252e233885c8ca31944559448d91ba06542468653a11e2bb2246c8dd09ea06541c485290ca61514299848d065d2286089825106b1194e3288a928a8b065427a85450a52194c5038a130a663f744fe46538ca6119c84d8533238e27da329ca090ca31a74450454591ba13d45018a1b0a52283c246c3ff121244920cac4f511ba065424685450ca225844c484670eca0ffc294896a8ca30c7c4a58aaf13de135c12a86510ca61da43138605164a2484540494b863e252c12a89310c0a253462e85290a6e25ea4a6c533149d252e4da846710ba14a44e14921887a272a2a2c8dd09ea0654246896f139e15144a6448d941a255450f8a3b08ce21742948a18832b13d446e819512410dd627483ff06ea123428241958a520e244a5819512c2227e84d896a832b3184108889f119e0654456494b87122532490c529141a287c84d8a1889eb022c2bc855b09ea2c8429b84f5011628cc406c97f1242231227ac8dd0af2156c406894a87e7414c8c984f51fde16f41f9494b95ea2634597894b13e60954892852915be0ff42998a84929714a42a18ade90bf14dc42f4913823e33e2433ce8d056a0e4c1ce9120901b14dc40642d388ca0c7c1698087224a0fd4250480d922623744a689651306219c4a5880d12ba149c8a2896a9307244c18f852912f624844678d830a66224a4bdc8b11159259646e8913129a14a44b288670422167c26c853312b9259663082110a8622b24a6c96f1166248618f88b0922714dc46e8a1f147625544438913133624c43028a010a4e451450c49138a5228642a1c5431ea92426128898291e30fd42e5454595e224c4302854514bd23760d38677115f13cc41dd13d0fb520b62329088904342ac457480d89b242aa402c5b30c251fb64e387da8dfb0074013814a8baf01a47d34543822643b2281c2112131136e26983fb091244942328255129a253c20ac577034e450a208c3fd23bd0ede00e802709b509f6026814a833f227c7ee88928117150c0454195863e1bf205dc37106a9022e05d85030d02022c0ca8579082a187c478819f032b06542818681011602ec13e88210bad09f620881950a061a040458ac3161e09f477d8a2a84fb25e4585831f11ba065c4bd41958a061a0404580bb032a15e420a861f11e206540cfc3b70a061a040458efb0d5106562818681011602ec0ca819f1076175a0cfcaaf165e135c0cf8efb1475067e8558137119d065620885030d02022c05d81950c32175c4848197101a1fb44af8804832b140c340808b032a2bd454b84d7033e3bec50f41958822140c340808b04fa210c547880515be119c41681950ec9210e27485010f5f044c3bfc37106ad1ca63bf839d0e520e4a281c50310862bda394c78506ea0d9237ec3b3073a1ca44af45038a06210c77d808a8a0702ec3d784150dfa187c28148f1893e3bdc2eb47af8822210c51f898f15c21ebc0cb839512ca0e748908b32908714cc05d45d784fa20b430c8965239e175c2ea47d5870e42722ebc1a31eb106561fa82730bad02ee05d808b1df606522a0c4f50ce906562a080bb032a022c20887d511e1150605d8195076e1aa404585411226297a2a0c27d0a82210c489c03f11e3187c48481a304fa20b42e985d5081e09a2421d1df0d0e0fd433f8d6b14f5150630f88430a81226e0cb90be891b044c1ab4195882206545618913032b104405d808b032a2a3c52c8a1909a642ac09b88ac832b02ec0458195152e287c52f84d3033f42ac09b88b2832b104405d808b04fa268c0d1819f0c32065c0ca8fdd0fda15020cfc9a3032e067c5788aaf1fba06520cfc9a3032e274c2db86791cc219d427a8920832b123452740bb833e1bf40ca840f113602ec20889c3033e1bf40ca840f11360fd405d91df139d226e30f889b0732068c478898386ea) (ReplayFast.packedGroup 6 0x251e0eb81d30212445a4a0c055029524fe01681a3072924c64f58601134d24b620d84a8921318642ea48f19012196a273c1a3025e07520d2c1a509cd23964048658902700f440948dd87c600b2457c47b0b720f8c2ec48a1896e39ba44fc3ef08e922061ce836690db058c1b44867862e190a430c4c70885217e6358e31089638ca067cebb005a033c2aa485da33a196a2a6c56d0a99215627b81108a9b13ec0d2854d0922158a2a6c56d0a9a157c23b81a51d7505ee09881a3022207440bd8880908700d4643482d84d204bc1ab4829806601ba087c369021e19d2406c12f0059202606480cb0c851f8602f8c928aa315443f047ed953e119c57347b18ae643223b3cc791f521652394c0a522a11c660af836a8dd3433c2a34591821619d2110c0cb01aa08da10dc221043515460fa81d08a9f15e4833454d8ada1572280c10903a513d633f8a3689cf13ec2af44db82c6148a18dc31b06a911b6759908108da3ae2246cd61185e113c6af439b8b6645ba1bdc5f90c06279a1bac1a70ac5026e04d852501150cee158912905550c3e2fd8b2685a70e0485a409b861e026c1698adb0676022c351867d06ea1ca485b42d3861e0dec1cd82d3091a25bc84d896101160e6c169896f0ae613a48ef83f50a99123604d830f06f60e6c045848d09d2426c8ef83f507fa330426d852d1339136e04585730a99123604d830f06f60e6c16987190737022c351867d06ea1ca427a839b23be0ff42968a4e873713d454b437b861e026c1cd896b09ce026a169c2d306f50e6e045872915721a8c33e83750b662a3c2338617056a0e640cb90ad0aa10cee37489ee861f026c187839b0675104621c8354873735a40458af50a5a153a19dcd6915bd0c3e187808a84470ffc19d409b8116026c1db830f0736104457784e90445104604d83b70736022c296808b061e123484d8411149912364b68a9518ba095427a89cc8737026c1db808b12d22a3456c830f156e119c2d9852d14ae0fec30b839b22490c3e2c3876681370edc0de809a8413262c12a89f08137022c04d8ae104122bbc8ef83fd0a5a29fa104c09b15c20824045861b0d4647d4246857309d20c3a246c96d139a095426d8db714b90826570808b0412262c6c1852d12b5082604d8ae1091a140427482088a032b8404d89cd15e6095428084db14b914061fe904e89b714b4045448d908619f4246808b0ae620241b8835706aa3b3c21c81c523263fbc25043b78a5e022a1bdc08b0ae6069c3ed801d13220e643c283b702ee062c1b4430f8c3613fc1fa837a85a7186c04586a3034e0b4c01187da85a715cc0d38df7072a0e6476e85890b16442a104c98f147e022c2b98b33063e0c3c57b8501022608240cb855105a6094412a835913e90c3e04581a7072a0e6415a830f09b6162c41687b08a9f104454244db8116069c3ed8edd0046036423785890f610cee1fe8a4c84472b647ca8aac84130e5419d81d0832b17dc31484da8117022c0ca8b01037a065404582090a5613ac33d8a33118a20341088b21076a16441dc420984120654045809b044627945668ae90d0e451433f88c5070a2c5a111cacd10862ba204dc1a709e6026c3ed83990cfa42e2104c54f032b08244bc822309d61fb40ca47898b7a1e22401c5bf128d088e1118195041224fa350c07b055d150e87f8941005906561048b0b0a8616cc0ca820913b608240a0835904a2149c2e4866d8c0e29a22a1c54304122b0c42189da8cd7103428845438412276c3948ae6832b08240ca89d904120654111814106b215dc40e848d0a850826104866d0cd6149c430466d837a0824275852b0cf619ac336899b10ee08446b483b5077227cc2c8c39d06321a8432d409b891a069c27987670ada0e543ed85630b2616441d5801d004600ac23b809b01b11fb62bb87d784aa0d2a335c22309d615dc0ca866d13ea24b41a5c3510696044c33588f10a2119b610481410efd150e13882610cfa10e47498fef0a2110e6130827100590d3e14985bd087217c218dcecf03820d5a104c1bd044608241a7831b0fae13a42a191df21360fd44da85790a9a35a44f9454d8c3619b424f857b08ca15323ebc96f0e3333044e7431b869e04dc38c8843063622ca38cc843143d194e18b83130be50d3e50c896b069e139e66089c2870b0a4c358434f826e22b418dc211076a0e741c242098446069c7678209131202ec66089ee8413088c10481a707320ad42b6908908ca158c3d884e70af60d3a104c1a707320ad41ca839d1d9e2864403896b10062b6c05d89c304aa3a344989089076a0ecc2fc821304120c6c8a688048447088c2a7c19501162c8a111c223032a263a111c54f0ca61f5c0ca871913ea2bdc12a914511a6088c87983a306f20ad41e7831905991c660d38a2c8a9f06544c781951662065432987d70e3227d451f8af704aa45144a5912511a62ad41fa83fd0af22a1c3f681970a9e421c2bd82d31666186c33647ed84aa0e6476782b50f0a0b3418c91d48e331f5c2b681a70e321fb2410c61b09511f5e32981950e52210c57b47298cfa069c4574653832a2b822adc39106d915167a384dc8a873a448ef85c50d1113d61ff8c5d1142141a26dd14b0c9e0b14402438981de192c17b8f02870b0dc4328437ba41e127a1bac61b1d350cbe1ff83fd149506560ca808b1602)) (q (ReplayFast.packedGroup 6 0x112487d860b8eaa182a2abc4c30aad3d6e0f78c9a9eb30d746524f57832632927a7c5591d8d18be2f08c7f0e2a1cb4317860f1e9e32b2317c6490bc20bcc3174ecb8c921784765808301023d26650839119313b2e179805f1e123c0c11d824105863b2c6504ec38bc23d247614f55854a32927a7ccaf1e6a32ac7638f551e9e329a7aac1ed03ca32c42ac8c989e9f32bc79a8cab1e9e32640f181e70a43325c2908cb09e9f156465881eb192e3d2e1af8ca49e93000c006915c9e8f021425686d49e6b192c17b85df089a12bc21a873f0eaf1d5c3194f1b99460bdc077844f0fee327c421c8431e2b0a5c65248439966177c4218c9c9e173d9c7af91109e0b186c8b44d1186aa0d5c029814695672acc6884a178a2a19d24ccca1711f6048c4cc48ad8f2222b277bcef71a5612146574ef7890e12046564eeb87b643ea773cc0917fa17945e34edd8a3a05a45c24edb80ae10aa694c0510cf219ec694414d80aa0532694c3e31a5129462408a509d870c0436a4eb79d6e17842f18bfe9d6f2f242ef8bc09d673d1c26f4c2f80a230ba318c2fd0c61244678c84a311cf004c218485390a6244408f88e68f233d2c3c888ee9c7b113c71e45b58b6a452274dc29305613a3e2bc81d28f5f1ebc8574e8d841606e273dc11b107139ce19b827e9cdf188c74d4c8388a2320a734c29f0be1398e1628ca29cbf32742e28ca89c8f06cc10b4e358a1e10a2719c61f214d38c687484a49c4f384c712c2bf0725384e01681ab07290d3631084211c4d0d1e17580f5015104661a381190699372e5aa8dcb180538467ab8302964b19dc33d867d13e22c9456e4df781ee44a26b4c44f08aa35a26f4c68f0d2a19826f2c5f9118d35a66b48bfc9b97113c5fe4dc786f627742fe89e09b6f06bc66a4d9d81d2039c5ec45ef9f2217ba6c1c10102a935ee7cd89e69ad32fdc02b8c2e84a7094c3b44d618e6e1cba6afc4af1d4a279a694c4950855335607189e7090641fa665c6970cf219ec1f1871b085615641c54cc783d21d624dac0e91369324e1228a0e98d7120c66f4c6380963fda617c6790cf63fda615c0d50d1e1a5475b4c1b8cf219dc33d8b2e982f17f44604917922e047c4764b2f95962b742fb8ad2965b19bc51d4b278cf219ec59385fd0c062b12593c6790cf62b242fc8ad0964b047c4684b1b81320bb24e6c31913992c6633d90548aaf0fbc2ab847c962b42e4160468584aa1a12584c2bf07312c1e00e901e95eb18841764af384de18842ea4af181ee08c24c6c4cb1319053e0fd814e913f13cc44f4aed80b62bb2577c0e701d603bc6254aed80ba01846184aeb83c6076c61544ed89da06ac84a4ae38cf615a434d4965808a25924d1c62113452af62658aac95672b8c5598abc95d3187c2ed410b8212042c2af4ae58aee1442571c1b715792b7e17988fd8bc623f256dc803087e00b23fbc4bd0fed2b5e01b83dd090a4734560c0dd00e12af666481b1197d2ace0da8d74955b0c5c31f4aab804e0512550c4c30ab21c6a54fc54909861c6a190cf6d06412a6e1ef84b508652a66018806e952f006c0148426952b020c17882c51e092a4e0d9803b01212a4639a86d2923f18842e948f7923e214c10888f6951f03dc0f882369513011c7614a7d808e052a536c0f7046d29a62f091a50e2a1d6c30548fda10a10cc443c00f002a3c2242dc85b1456221c10688fc90b7216c493820b1179216e108820f10b5299630c90cc855346841544a6381ce342c0384a5b80ae3ed413f4a538b6e28ea528c4ad09bd28ee21e91fc944b015c13f412b805a04ac1ab443f8b7a10fc2f84a1d82820d5a1f8c6730abe158c1f88490943715b475a4a13898611d23a8c57f03361bcc3a8436f86de0d5a508c0ef09623c124e6c5b3139a1722507c05711b928362f285e11c9128261798cd4940f03bc7cf4a05838a06b2501c05b1ef527f6077832309be1d3439349fb89021dc24fcc1eb0eb127de18680d893cf12d41ef843093bf0f1434d49d983d6056240ed07708591fae2b487ea8fe3039c03847d984a20aba3dfc0ef0771154e25e823d0aa5085607282151e9201ba3c1c9d70f06149c3ec47838fe21efc8dd881d0fb214d44dc878293af0dc48d949d582d2059c62649d3a21201c24e6c80504a20ad417349cb87ea118a4e3c4af199522862bd88a08a9f02942a743758ada0dd24e2c6211bcd20fe100883e937b038460b41a58ada069220ec6210839205606e8814936f017c80a44a380ba47fa250c4a30d3212822a9c5e51ee6154a4dac455006e01ba0a9c16b1996113c37581530026001483849b181023c6a3e0c7c1077126ae02a8ed3028d268e13791f8933b011c03e49958ba62354205499380aa10921cbc2bd072d2636185912c93133d7432b498381a6035431f494f84e602ea067c619019e253c052826f1e5d25fe874849e92f705841b449759e9e0d9a4b9c4b70a9647824b7c03f0fcd25b60ad836892d7186420f89008ec718643b1495780ce1ac2067c61911aa19e44a7826f066e47e42ed85d505da16e402889570f624134067802102f5259607880aa8d9f038436749638c3225762108900845308a4839495b8c3219e43d849598c3247e42db82930be209d481049578d4a19824aac6190cad253e30c86790f62022a0bdc5771d2605ec016494d821607524a5c0c91cd5) (q (ReplayFast.packedGroup 6 0xc9626e847f03fa3a7a16ac30b1f4107fe179870d193603ac26481dd00be117c0ff85dd088643a428c83d907c232b46588ca9226e448c3978771196507fe17980eb03ba08f414287111e1e1cc428c8cb10962465c2cc8085195a3b1c0fec5490afd07e6251843080230b5436a8c0b0022111465780c703f2059403e804b1952114c65941f9995e1b54605870d193616642588643064a327c02f81d903f2325c0fe81f7194e326417f808101861c04520821883f332bc25886d518161c3464d8011088a190c0ff8cab064a327c4d881f9194e0bfc4fd85dd21d232b40428df493631b546058325193e26c41798f949363326465784b10c8626c236ac011195e0fae22c8cb2802332bc00884b105ab32c40ff815d8a3232aa008c6d518163d5c36a8c0b03fe32ac22f8caf0022326c6458ca7040232c42cc864302ba26dc1928c9f03b2031c894807d193a012c11e8ca91e120c0465a8cb307d60b52645ccaf0c8605744fd4a4187623e524fdc325193e32bc32189b703b20bfc7a249b7995e190c1928c9f010202e464c81f703f2325c7e88ca68dab004464d8caf0c861b540408003001632640fb81f9192e329c0b58c8b20c11b560088c9b195e190c0ae8325193e076467e86d519620bfc1798599194e3e3c03986c30e020ecc10c4011995e190c0ae8325193e076400881ef03e6302c64c8ca701020bfc36a464381d203b478a415d8bba07fc65586431816117c0ae43eb83fe32ac1f48325193e0bfc65381f90402334216accaf064a327c02f81d901a632b477b83dd09ba1d243a287330ebe27ec17c82f3193a3284651824505aa0b020aec70d193607fc6558caf064a327c06a80c7088643a400f83e107d632b4250807d010a448c0b2815d192e26dc65381f9040232642b28cb10a962902321c5dd064a327c0ec80d501a632cc7618643196907fe1928c9f1d92325c0fe8ca705fe32bc0f88c9b01da3e1c605844f095e1ab42f28cb5195e3b2464b81f1193603b40fb8c99010207641928c9f00be07f465382ff03fe32c47c38c0b089e3a843228fb09f0f0c9464f805f195e3b2464b81f1193603b425781f7193202040ec81fd194e0bfc79d8f39018e3e1c0be807d009632a47f4c44720653e1e65784af1d92325c0fb8c99010207641928c9f00be07c464d80ed03fa329c17f8f3b1e7211142308cb3200a32a2764ccaf1d92326c07684af064a327c02f81d91fd2329c0fc8c99010240447c38f3b1e723ea421a4f87864a327c1798ca3195e3b2464d84af01da054c7c35011864a3e8c64f4fe9995e3b2464d84af01da0c9464f82ff1f463f42764ccaf095e0c9464f801103de07cc6058c99194e03a47644f879f0e302a7c7c1f303fa326c0b58c969d870c047614cfd864a327c0ec81ff040207d464b8ca719fa326a192c1d9064a326c38681ef03ea07cc6058c991962329c0408ca505360a5c6598ca3193a039c17a8035195e3d6e22c9010864b3eb419281d902d6039464b8ca503fa07dc0ff82970536329c64c8cb11966327465182f5010200d428e8cab08a212ec5014f3381d6039c78acc9b0e1a302a731c2f71cc50c9678a8c9d1f1e10cc605803501ce01b435e8f271e6632941b08cb3192e3fa41928f5b19313cce0f981fd03f2326c7998c96a0333d64653501588b203a4808c4b11405401e37589d89ffb14746554fad8866302a7c7cf5519450c967aa83249e673e3c64c43259f5a32d460580e5194e076406a80d319460bd41d88f330e4a0c94322863e9f5b302c0728ca71eaa328c32487b30e463c543608f6919393d5614d8ca49cc71924192462f80d2036488583130612328464f8ca3010609047fe80e70c5e46a272fc301095618ca697c0e9140529a622885e31a5d1d5614e8f7319451c360088433853e3292008ccb301ee327c3aa818f1d5a0044655845f1eaa44048948ca1003e00bc64e8e5f04821c32008cfad19623ab46548755193e32cc07b85e308920f6c25d84330e7e3ce4787874918fe32841888011192e3edc2628caf195a3e1c65180ef050f19345284011993e32cc2f18ead195211241ed8fad196212ec219873f1e1e1cf4375828700222762386d19d0bba31fc38686b9194a096c1538e628eab3ab465a9007195232cc64f875514d2114c6574755831e32cc07b912908be32bc3aa8caaa00f32cc3248f9494d3327472f8a68a003111422b844307c232a27b3c3dd13f53d5626480f700c645b41888ca701b23edc17f81ef192e32647b386ed1e1e374c7aa4ffd8bc61784655900119691d5e65a864b096603bc2ee82ef0a3a325c02e81e91fa2327c1868ca10eae44ea7e8c1e900ba3f9c79d86b30e1e3f427f3c00b001a46fa778c64b1de13f8e25e84bf19563f8628c8cb09fbb325c1b18ca69d4312c47504fdb8bc232ca7aacf5519393f4600882849f43018c7d041df83be0bd43af4f1381060bec79d42899e260a227e1cfef22093ed66528361192d3eb603180f71d5a07d46548519195632bc1ed84af088e32cc3aa84cb01b20bbc18883151942401c64f4fa9889a32ca7d3c4331f47178c6594f9b806a3e6607480708c17182c21947559d5a32a41ed8cb51e6a191c65182a30ea93e566518f87854e32927bdc0ef0c9a138a7b9cf3519653db6227844718163ab46544f5f86c232927aec4bd08691d562ef8ca91cbe) (ReplayFast.packedGroup 6 0x177421a4005852232ac0028011098e128c65840118182329c002830d052232ac03481ff181600441838c9703d632c481b8313196903060028291097232aa002ccaf061a03040028c9f05e607fc6058f330bae32a401b84550a42280c35e800d2011175e3178ca1195e0c341488cab00d203040028c9f05e607fc6058f3300b600441f085d71e76021465684c1221603646538311196a1d5c0028c9f1fb620da2ebc62f194232bc1488cab00d2030400885d70c86110c88580d9194e0c443ab46438182001464f82f31e6607fc605805b061a0a4465584c1195a021465784c9196a192c78182c301ae18bc6508b590a2a2c52317c30d0182001464f8f331e21175e0ff8c0b0182001464f84450ddd148601b84551f3112e60f481ed0a410c4e3178cb2861b0c344db8cb0861b0a440ae43079ffa0a4665780c1000a327c17981ff18163ccc22784af1f461ab2002c0c1063207fc6058005062a32d465782911e3632aa148c307000a0304657830d19420bbc79981ff181632cc22c85d70522327487484b8860f001418a8cb5018232bc32584b3061a32840418313194e0bbc0338f3303fe302c22285d7193a090c7b98cab19663f840ff8c0b00b602d40f68f5b0ebe00bc3a283068baf00d4162823f1f0a01c225cc243018207fc6058005061a328418a8cb501ae019c05a8cad0c1e12e483a8ca900ae00b41f08cab08a2177c1488a74800b001465744a389463292002c06701820c640ff8c0b002232cc22c80d90dea32ac79a8cb5099613146588cad0e223ed441789e7000a1d04363828489471b540f58c96818303046514285889e3e62060ccb31bea030400885e10bc632d4655830b0bad03060ff8c0b0946019c03489b1193e32ac2288ca50542327411e803500e21af439b8f23050a030421a44a38c8632d400886dd0e1a327c2f984a31f2e036465089b10612020c63f8ca70e1e14647f18cbb19611c3614986dd9bea190c65a81ff1816004418084a31f2e32844d88c7f1e461af43868cab097a1b72386c1ff181640040ff8c0b00e200dc65483e108b6110a251c30103fe302c25589b10dba32ac26384c1195e32c4656864708b23d1c25181e703da090464c8159194d1b7622886ac8c8707fc6058011061632bc06c8643095613242628cab195a3e0439f8f0f20fa00d464e8295193e07fc5348c0a860f00b41f083e9195232b42298a5083ff3e546578307196607fc64b875d1ffa0bcc257844d0bc63dec3a48f390e1e40b20ffc2f31e6632cc3868c9b03ba07fc65584af089a23f20ffc70d19360774179805f19661934799884310aa1b7439287b3194e329476582a5196a07fc64e485589623f82421c085195a1c3464d81dd05e6117c87485dd1fcd0b5626282d48ebb1c3464d85990e611d56257844720051c5e0f08c9a8deb328c3268f330992130465a8cad0dea090c1248c9d0e2e328237ac4c1195a131c65884c9196a3ccc05a87111f5a116437a471183d607b47ee46f580b6021417b84ab1de2280c891802f07c23aea377c2f30d821c3c76146318a2e19d225cc01100ce27dc65086bd0eba03647c88315194632d432484b90c6116160f0913688673d6464f40b5805202d465584331932161425584bb096a32c4656855908f9161665789b10eaa327c05a8cab1482325c37a8585193607744434585816a32ac3aa8c9f1eda00842c28cb50dde32c44c68ca30e1a302c7d18a088b0b32bc05a8cab0eaa327c2f289b11482325c37a871103ba326c38685848eab290464b86f501fe26c43aa8cb510aa1acc0f490188eab32bc3aa8c0b016a210c6554755816a1d5465549d98b2e1372377c6ef1482325c0f5843319321bd407f89b10d66020c0ac46ef8dde29041b346ef816a32ac07f8a41192e2764377874119fa327c0f586f50536397c65184311e66003c3594e5f853e32cc2288c0a99fb26c467e485588663264014808510aa32b267eca41192e07ac05a8cab0dea221e7d1871090ab13140d5847c8e23421444384368867065c5208854860f10cc64f41598722328205aca41192e1bd407f80b50956131c2608cb1195a32bc0f580850c861aca05accaf1fc2190c01480b50886177427b8a41192e1bd407f8b5903d612c43598fe70bd2327a05ac1590dd61b0c22f8c0b016a327c1838ca308b633f465443078022397c1838f911fc61c4205ac45f1816056437586c30dda3c3c22286f51d863a8465180b51cbd3a8622286f51d4201c2761c7f11d43001c14141599482325c0ac81eb1fc105665208c9701fe056272fca41192e017437a80ff1cbe0c241828ca7194207a40418fd913623cea72fca41192e1bd407f8021002203647d080db01f632bc6058c9b02d607740a88f190dd6000c36183eb00dd37d67aa8c9e8e2332d42f5871099fb41d465947318a3632c22c2cf6d0fee302a061c0c30e621612520ca4119173d2c6534a41821a42fa4fdc47d08ee15ac2af49b7896232ba4d8c643195d17a62f486748deb1bd47aa8ca305ea4062417c1591d7a279a388c3410c791bd61778021004e004464f830105e60be465a8ca319421bd406c82c10656419237acc9f060232d42628cad099232ac1ef84cb196232bc17c8ca105fe329c06080ff0722326441786f51e723ea47d346d583da0d7c653457f83c23a82251c5e106020a1438a872d1cbd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38d23aec0fb046d1d5e79c90328e6301542878ed302951cb66d68d4d02d63162395c3a321891ca625784de8e2f00f42018a9101211aee03086ba8e2b18143018a86865f0cbc52a83fb1515144e38a81d3034e068c0eb8c790a260064292871713ae052a38bc9570a25195626588668a27132c43390370e2a074c0eb81a30e2e1a5432a85130ce919563c49065008e195407e4153895e054a38ec1dd042d1c5e38a81d3034e31e481b84cb03ae068c55687b10cfa19ec2988a7d068203f238ac56d0ae631e2389c11b023e23ca388c4330b823b7c00e81448e1b130c7bb46f580aa1e6421446ed8192211a372c0270056254471984288da30154817468386a6445a32fc8530cbe047409188708cbf229408d89ba815b03cc0564633889615f2308c285095e47222cdc053009e07522bed07913cd122e1458eec89133ebc4338392870f0e1c8754479821206b21cdcdd7090a3332102c10903de06b2054c0f3009a02a2044c5690aea022410284890736119c2948af6873715d404484890736142c28685690ade14a4588852b0a4e234c54384d3091615f475f84791a56399c08d83fb13ea197c591457d9622234c1068a870b3615f423c459b9622234c1068dd68afb03540658ec708f600a400f8d1b1b9a37440d680a900fa112c606448b9622349c51f44898a522ad2102c86b01130e6c2ba856f01122c2c557852b119e08348e88527150102261cd850b0aea1a6404484890a4e293c3448607040a2a9a244c56908ce1224233856f0ad215d43f6848b09a642a2044c39b011215f4293852b112515f62938e7b0a1a1dfc4d3448b8a4e297a044c0890aea142c245906f154d122e2ba8699040a1a0c36885b7104d081630085d30b6e2aa2044c5690a16081426980890b3e0834244c52b116508162b7820520de2c02102c56f040a13545878d6b1dd22c12102c56f0912122c1fd808d160225e42b789a30e39022628586930d32134c69386e50c12022430385af0ba628cc77c8b208113134c37286010c1245bc245807f011a02242cf8617040a166c308857d05fa18cc39686df0f6a20d44d1882a8dcb122c37286650d051b962cf81b31d290e6e49c839b0a4e240a1cdc39b0a5224f21cdc575121a1b941cd892e8dcb142c34c85db04a209cc47785291d2224f2187c4c5222900360068c41061e181c3008b12861f310458f85c318820c3a35dceeb097a1aea36ec03d01be06cc889819a8dab187478246ad8c361a8c74c44a3827a128a321c61d04da3cba205c99511aa3f7c20589008c5f1a4c25445d79d8a014c1b7437386e63bb22c1c3370c3a1fa2135c26b017512e631182ec894709dc1ac44338052007c0a243eb87d6047408f88ea87d7245408d89be873f019c18a8a488673130c89543179276046c4f843138d220f42186cd591a4605a4639430783de2bc2141c33907a10a060f782308493188c04542438d261a4424f41ff8c461ca20aec4b103da1d7a0acc317220d055e0848a048183011c82340b78d26075a05ac0ed20850036535881914de2a0a005c05111b900160068df5194a002c0608c9703fe302c05a8c9b02d6001406d80b7193a3da435e8f27017a055a05bc00b05e60a8465140b5800a03ec006cca300160bd465382f30865002e0058caf001a2154655400d895e32ba005c00d193e3d64005400d801a327411e900b001a32740ff8c0b006a030464b800501b601b4038816b19360fac88f400d8182325c00280c503fe302c05a80b702d6326c88f800d0d7a148465481590e2a3c3c3a0815d010602146508c93195905760ff8c0b000a030464b816b1936447c06d919719621464655844f203a0a120acc0050182325c0ff8c0b016e05ac64d911f001a1af42908ca900ae0a0c0ff8c0b0a4232a400280c5016a08ec003802d050a0f84655400d801607fc60580c1192e001406d805b1e4600343af81e31e0e3d22006c00d050502de00580c1192e02dc12181e31932057435e8f231e0e05620aec0050182325c0ee8c9b223e07ac65880db03fe302c0398f6d02b9090e1218ca30182325c0ff87e1181502de0608c97000a036c0ff8c0b016e1c4a121c0c1192e001406d81ff181603ec8f78c9a8017030464b8ca703d2001406d80c503fe302c05a8281193e090c0418085001632846568249060e32a45078c9d061a447c64d816b20490c3600580030182325c18686bd1e4e4632186c1ff1816001406d83eb00e10c1e121800b0006030464b81e9000a036c0ff8c0b060e328c07d8caf193611540b586e4860f090c0428cad0106328400580c1192e07a400281ff18160c1c88f8c9b02d60544376872b073d0c1e00280db03fe302c22a83070d8a1b1c392874d1966193426f832308fe0b0c412430783fe148460542438182325c0f4800501b607fc605805b0ebe1af465782430a4232a2121c0c1192e07a40ff8c0b000a036c06280b516b2090c64e803507d6280a121c2431f850a06060828106d90a462cc8582818303046fa8005018203ec64d8caf0a3a146c6558cb1095e078414882ff191503067fe83070d7a328c7af8c9f05e63e8c28d80c119610c1e6518f5f193e1cc417981ff1816001425d829103c2326c88f8f6d050a3b0c00490510e290a4600280db110d030625d8737000a036c0ff8c0b00b610d421b844f001e447c38b875e8023) (ReplayFast.packedGroup 6 0x1c06686ab0af2133c24e83c880cb255c0318c1f0f1d018e00386ab00ce01941e387048047006433e86ab000e0ccc011867904fe019c031878307760aba3c1c00700ce019480b477d919625ba3bcc52712dd033600380cd0eef0e048d940cd803200844ab8145000e1ddc3c58ff506ee03340628c1f0a5a08c23bbc78312ae1df4293878312ae1ddc3bc47838f8e1e0c2938e7b0f291e0e4ab87778eee20e23b9c3db0805154e1ed85528e0b0f041b5427984f20d52355c06700c61aac15846b98c362832355c377000d03466238c750b3231ca034c6eb138d01662b490d8800f001c4ab87e50fce345c3c340078fbe14b4003403f9e461af43f8400793961f443c18211019a255c06282370d561f7c3f3806900c6149c0038c49189a178c3fc8507023e275c3e1400793961f443c18211019a255c062823718fe1e5c0d7803f01a201a40b48059000e1c1435c87370de21afc47e87731a3637446e68ccd13ce07146eb8d77222a078c0828c888ee71f7c2938957236600fc03480211f32002401a86d91a321a0c6d346d9895e10c202ccc7f02d21f7c29387d10f0608440668957018a08dc35587e5007e01a40318059004200641a4814b076a0ee48578d191a3607a417f8aef0ee612bc36c400798fe05a43ef85270fa21e0c10880cd12ae031411b86ab236600fc0108c4318da0054003823d0c22346c3418da898db1aac3c180cd12ae031411b87d104221f7c2938c7f02d2310c8d980211916324c3418d1b095e31b46484c939b5212bc64885e31b55324601f8f3699171aac3c180cd12ae031411b87d104221f7c2938c7f02d2310c3f2803504ba333c64390aa98871f943f38957236601a40108d190d0637546d3823d006a09742fc91e293971f7c034806313951aae63f8957007e1f4406680c500d2019c0318c8b0f0608dc1088db1188605a46898db3192236bc01b86aa992303344ab80c5046e019c0318c4300d236c43f291b3007e008428789411b6a1a0c1a48da1006a265464386110d7e17e400a86b904b932262a4819a98ff1f443ef8c8918fe1f9c3ef8957019a031403280210032149c29689d70ff208dc0a587c3023e342263fcd170fc920ce04280811a6d1f963ef852712ae1f9c3ef883323761e2c3e880cd018a01a4033806318fe322464582370fca05a46248c430bc62752645c52d0fbd20ce299883298ff1f7c2998c7f0fbe255c3e8878b191308446444c7f8fbe31fc644c52d0f0531fe0668957018a165c11b91b300ce008400c8c8918fe344a644c957019a03142cb8237236601a40108019191231fc68c4c89819a255c0628597046e46cc01080190bc6347463fc371029531b62f18d1c8f2f1f7c29687830fa21e5c107806700ca1e7e7b883b48f2f1f7c293853312ae1e5c3cf89d70eee42ba3f2c06900ce019469d8d3f0bc6350a3efc7e7007e1f7c8dd803f1a2e1f923f3c7d112ae00fc7308dc10af61f9c3c7852d133e1e0a25cc0a509713106059806e986f078410b438b80aa0e2a619ca670c0a2c324fbc9f7192247cc73b49f7986627dc6444383870604ea614c6950d1e195a60dc8111e5215c47e54c0d981a33b40778ce4981b03840718e2a92231a3c1eb41f98852109430f91f8801f244400781f8981701fc0428cc28b0b16642c24b59810601fc0428cdc964f3a4c2884b158a823caa578c7390e0e101a560c4fb09f200b2527c673149d2abe259864b09c52a9e07d83c106890be6636814d0bb10aee24d8f8c8483090417c82ba9533076c0f18d3e95272a4c0ed81e31a752a4e6b98d3095232bac61b81dd18512a3e5478d4503b634e2547c1e303ba35e2545c647118237944684477898a11da143c0ef08a60a1a544c0811fd52a060408f208b0b12b407685851ffd29d60738d0b20e9283633d903890e739645068e0c90af0fac42b812310e529be2598ef0930326044c585f712f929ae75e8f2494d3020c1788f3a94ab1a8c2b88a518cc2129407a89c3894a3de424f47a988661ea24e0c37f1a291aae1ed861084b71aac382825a915b0cdc86f47918f2222b448c811b1385245e0b081109157097c136802c90eb21d448b811d0236270243ac8ab10b2048c43a4a4f82221e2218bc31711a1292668e89d51a8529065208db90c92377a520c64d0c8e36f217dc2ff05f637f2504c1db0711220e45c8883041e215a503c26f135904e68d68522825b04b409c802c90e3076c43840898aee0222502c1dd1ec127de2268e3c9377037c54949b78966281a2a6c0270a99026e2e1809a8d9f079436749b1896a47824cac4591f3525663118f6e92a312bc7f440c183120302335c5750cd524e60ba8a88921b2c9c60d490181ba2a6247ec031158123ce0bc8a8e91df131467140a9838e02a2102c1c104091d9e2658766871312cc1c445d180ba17422a6c01b0a9923ae00d8cd8919f19f433a48a581e63e321e5c0f30795221e0298ee290e3037c723486ba34214ac86e486787861a6a42ac5591d71214e1889096811f0384798808e897b0c0425e484788923baa421d1d91c8920de09f81310f1120d630e8b18905f39bc045482b8cf2454a412c4cb0c7d206633c91c48fdb25646b547e98d4615c42d642838d4a0a0a3f0c123037117965958b330c522cc225ec4bd0bca3e0a3dac61d04de26bc7d78da28deb143c37a47b180aa)) (q (ReplayFast.packedGroup 6 0x181e24880248beb176c20787868bdb17b41c2868100ea033c30c8547083615d48688ae90ba625fc02987d102c23b5c2fa8975073a216c1da851e8beb05844ba865514c917b62958075070a1a0406786190bda103c20f88d506fa00b486284f70bea1ba410086550c32255432d869306821fe419b84c3138517d6874885d233a195c1a083370d26270a2f6c15f070a01d430c868115d2174c33985b90d6225d414a885d0dd2195432d451f946e180450043858d0201d42db8385104e151a03bc6a300ee186c2fa8a548a07344421dcedf1e2d01d668b807487a70584688407587a601d458b43d387a6149c21d85f900ea232456a89b90f5e27aa21dc53507a701d42fc860714f50ee62758522875b18d422085ec86f746442314223857e0b9a0adc3ab075a03620a1c14307a502266ac816b18e501de351861b0cad01d60ad8293087e0e1403a8377067e2b6c7a982ab1d36012413f83690b7e022451d8df71222404a03ac0770f1219b403a8077044501d603a838500ee0dec29289b9077101d603b864f070a0dec108829300ea17cc28e879e811319cc28f85f080eb01dc1c2829300ea3e74327850306f501d60ad8077070a0dec4dc83b909d619ec31b8635052610fc82e8ed709b61e6c04480d90ff201d403c82ad105a144203cc057128901de0ad8293087a2cb4490843b100618dc3c480770ece036403c815b0ff2118c29382ad0fe63ee4512809d01fa080c296857b0efe167451547678b1e164c3b3477f82b603643fc8079055a118c293851b0fe628941b68fb9013a0e748c480fc80ef28ec3398293087610f476b84db0f361fe403b82ad00ae118a38ac20b11fd10ee31a843b0be519b64d3860713c9193e3368b00877329643038acc86f723143038892844728043038a3282b7088c0ad8681001a17e4301837b0a4e2b421bdc6030bf214d446389b90f5e0dea111c68102b6181c111852d0e29088e111815b0c0e1a0438a837710f9088e340815b0c0e1c54111815b0c0614d4293864f0efe2afc3fe87ff122a28544df88a9041a0ee23bfc60310ae42ba327c37110f9088e111815b0c0e1dfa111c64f02b6180c4f9815b0c060a4c3588527044622a455f87fd0ffe285410883b88447056c343866504463a42475c4cb0616036245ac3a31fe628b21dcccc10b3a167c1dc83b503da12c4679415b9642056c304877f8d021c520adc52d02b50f4e099802c84ef0e8c1e9415b82b609dc57e8a610bfa2be4149864f13a2149c55d86b1137222d2327c77f01760a4c21f864e84ef2c840ad82770bfa1dfc05d864f162e0a4c21f487d852610fc5968a3b087a24842df8365157a2ab476b8ebb00ee0abc3f98462800f04c4003427784ee17f443e427784ee17f4340837d1256003447589dc925709dc1be8a330c121a0438a88c51dc20e741c982b5147624842d786270c262c7213bc277158123ae45f89b90a4e2b1213bd213198a0e745198ee11189056e13b8afd14c217f457c834f0f12056a1a7c3a306ee33120adc9d10bfa2be40ad837d123a39ec45a415b94422744149834f123a33141b4839d02b622d4119820b02363454083893920b605120adc07b02b60abc40b912112e109de13b892b149e23ac4f0878986e21e22475c8eb06fa39ec46048eb998a0e741d18343145d09de49785fd04ee0dc43c48b1684ef17f413b887d87460ddc6628b1684ef17f458b88eb06fa09dc4cb8e7b10f923ae662839d068628ca3c4c35504e209ac33e829306d223ac031878920a617c256dc36f15b6041c1b44a6194c2182457e4adb88723b12560c5fd162d293e68b8b12941f08b477949d78212051a4e6cc9513974684683498d814a3a3a154c33305523972115c6a704551c56539871515091ea63d4849092df3f1c1b648ff8f8206fa278c4eb0a8509de47f864d1a4d0996288835909e213bc13b826500590cd6194833501b10c56064831500fa0ab24abc0cb01aa08ba4a6c94d12ae120c2408ce892af38fc2438cea929b33b472684851c8124fe1788dfc91c70abc46582aa91bb0abc155804b119703e403e48aba3420b8415647c3871a238a19ec33d0f85001e0038b268f9b001c3e64887800e3852434c007158120e60038a4e906f001c58a482d800e221a40bc007115504b6003812c901b001c41b47f9800e205a19cc00706711b9600386e48f13001c3c44543800e150a005c00700151fce0038fc28fcf001c5074159800e05623f2c0071c4d1f7e0038e128fa3001c7ef47c7800e30aa3e1c0071f491e6e0038ada8257001c0954797800e2632205c00708151e56003893e8437001c10d417b800e05ea3c7c00711b91e2e003882c8873001c21c4787800e38ca3c1c0070f351df6003916c8ef3001c7cb4777800e442a382c0070fe50cae003832a8d57001c841421d800e0872327c00719b51046003903684d3001c13440d9800e0362016c00700590f1e0038e92871b048c08e886884530ffc44442238b8a13fa09ec623014a0baa066c9cd0c9d03161ff8e2880cf295c1118a7080cb083c4464063800e1042011c2bf0af2029401183e507de419a011c007127e00b41c8894c8043039c8124019800e04f44064007800e00641c691b2803300643bc800712ae008c01087770295008e00380cd0d560ccc0628019004602ac114808a8047019403180230efa) (ReplayFast.packedGroup 6 0x1fec4fd4439841a082c514440d8bee23421ebc8bb041e2212032c06510f10eb606b83ac87a7214462343818d0221fa102c2050a6a0312102c36f1d8a0e041e983a32186081414a836487a73b14139838107ae0f4c1b482931a2219f421d43d78a4e03121e6c3cd131d081610283ce879b24f443d918315690ea61ff8adc874f1a4c1e681d286e7039401b857c85a737240b58d5a818b0e040628ec506de0a8c0c083a3079d08b62238e6c826f062403e40c58702031409b90c1074e0ea442b80d90b1a37c209bc0c50702287409b916b0a8d08ae0738632826713d456440c59df60e040628133045a0da4115867d05261494281422d8d4e0f441eb822d04560d8c19d4133818a0e0429285311d8a0f4c14a8368825725f4302898a818b0e048ab836f018a04ac35282d30d723aaa095c4390bae0dbc76280c5070219f44a78261025610ec6888373052a40bc41b8acf04863aac1eb412b8872253c76282610bae0dbc06283810aea209c56785c1081a127c25086910c4618947a640c5a2d60e04062867d20a6175c1b78ec504c210e48cf813302550e0e31c892e818b175c44a867d129e10e43b48383209a142400680c5230229ea3b4c94f112a10e4006854706de04cc4a7889504d624c47628f8b04c209441c0867d0ed21fcc48a443988723b12095c67d0a8e285c1f6812a926324ac284492f918a396244ad16b067e1a941c083d7112a06141b748958d4a0e041eb88e11d7e151c41388950aa924ae28789aa924729240b6816b1a1d225e44b8c349243285c2f8491188aa113c7174429805210a245ccdcf1842320226bca83149a135c533489d93aa30d2102c20507290c061808f009123224444484d71119225e6b684551ac5135644e88b909aa225a45bc91118b1123624688b71cb630c244ec4d309b2227248ec91d0bc2178c725491d9c0a177c70749159ca6390c2438cee8ed3292c523876914892446702844f1c11243e02a842892070b6c1cc48f981ba0394664485190a2371247ac029003e051a470c0c901a608c2062ca8314ae29e453880c51499183e6298c570c1e313a46ac03300620012464cc67088e31a2462cc251509142628489f6916f11542258d64915322a422a845919ed22a6682845719e91d866468c650c1e3252312c6250ec2128242bc6a7141d210e42188571b2e31ca44ac5bd0b7e050c1ab487d8c46168243dc8d31622083449e486989a62ac242bd1cb088e31ba428c4551b7d21263e888268bdb18742f64795897210643b681ff048a015c1f187948bdb0cdc14985ed05d920561958b1b01b1199e8498f0d21120bf433347ff81d201ba28fc9a30a3d088e0158337102e187411147fd84161ed23fbceb900491c4e424871310f51fb609f81310fa11f1e3b6878f03fd1f0e17a8a1087d7215c1f588a8871b0e343e188e08ddb1bb4355441b88362ba23dac8f90422248a386c70d221e362451047af81de2aba148c4b105211df6222877c82a703940a9479f8ada434a3cdc309154d1e2e06587c68a9b00a42a641a18b720682335c081181513be277866a839306140e4850d02911e2602d89d28f0f00c440a477f85ee29ba3a8c1e70ea1184622786108c6700dc31946e5803a1b920efc0eb03bd02d60f080b485230784148477d88b235a23b1c3010fed1cd62618cca8e331e2c1aa470d91ea2144108891c8dd3390c72484471ca51a1e0518055095119fe02a842a8cdb0ff41fd88948ccb13cc2a1443986e20a4c1b4867d02c20fcc21c464f9d8e1c34291406382c2018a231ce6908c50cb603a8688851b0cb41dd890e849f0a34127440785be43d2127c2bf049d005e00b8735080d105e20b89c48c6f0bcc79f4635834600b20d4c1a9029e1582304c1ab0fb5180600c83588bfb014c016411183461e540ea839903a2044404c85ab078a466c3be451f8c3a0cdc6f3826f0a3e0bb22fac623141908d62db823489e319ec27845eda3420ab2284cc8314ee399463e44ff8292001227ac3f9154510fe31a84410be5104e14c82a506d1102e33c85cf0a110eb606583448343103c0d0435b85660d74156428f855e0acc1478ea6862b187c2fa427586be0aca03ac0750a4e0c5203bc8690ab901d603a807704ea0d6c1d685fd129e27aa1adc07500ee09d41d685fd06b623244dc8ad4875b01dc03a82751a2e2ca21adc535062b01d403b8275062a17f43048a7a862b2a143008b2884eb19e42db82930a7a28ec8d7843f08823c5c1ad8263062a18fa131c27504c600b218ac30b082601e418a4385a3f2235413a802c86b70a4c8d784410a7a0df4556871880ef0e1429680770a4a0e1203bc075070a1a8c456838500ea033c1d6861900ee0d6c32743ad9ad61fb420789af0c321a8c33088a70b6e0eb433c8637130a420452a4385870a149c1c280750c32102c27a83370cb61ed426484cb1dad13d6045838500ea186420581610cda1d8c2f684f50bb60fd434386650cfe13fc56a44f592ea0e7442d84f48cdb14d41c245ed870a294c03a430585820c146c344f58d0e0ed427a451f9f1a03d4478438580ea033c1c285ed0ec6147c3368d1714f50d6e46a837104e63a742ea835b0b72050c4c9468191ee082c10788b68cdb18044998b0523a62aa2327c9310c9e180452c91d71205193e56a91d7126518de30c91cf20621752284c5090ce9))) (q (q (ReplayFast.packedGroup 6 0x22662908e0290d31adc70480db09ba120c66980f5113237fa05ace091c1612c435b886919a603c407a80f31bfe226462c8dad1c121adc06d80b51193147439640b580b61d243a286c1016a000c03748ad8d6e226470448699c12382c25886b701b601fc28e8d4d00ba07ac43448999ef63832441cc590062382425886b718d521a63af8def0e8a152426e847f090621a235bc4451c12032c5dd87b51c1a11642298c591c0603e407880f707c214646ff8cd31b5a110c28e85151c1619342cc81e11a9a017435b82f720ba383a35bce09096201fc06d86b71bde11fc241854910d33a7c70347b59c12381427dc44d1c19139e701848988ae383220fc51b0e59106e04982c7072237f2207c51b1a990fce3d38d1e84e309c448443c796f61a6a1d0c3a307a10c56137841b12b2244418a8d670a8d0e063da888286e312241c043158c4209bc57486790d36126c17582b5062a107c57988ad08fe0b0c1b8853707410dc60b2807506fa0fcc14e83708743018c137841b13462ba41fa8af30b5e068459585e51666226446b886913dd0c5634d849b05d906860d0898d21e204241378314834306841d080a50af20f1c09490d68743103c2dc891e8343068433c85ab074106860ff81a1078e2324110847d119219e427d81a503ea1db43ae86750b9e12e2132c4650ec905062bb814104c904be0d184e7120604ba0dfc11b037d184e710861288eb13148c28475239e00ac00f8e7292e31564509496f831225b628789408ee71dcc4f14955803a2aaa116ce7f045a3a1a289c83f0a2518b6316846a92a7191c26f4021820200824a7c2331a2909ee13d82670059235646a806e928b3d441b3493391aa01b2498c061010a12d479d48f785e6374a317c6910c5d17de2fb84048ffb0d544a041d783ae074c0848a7c8913059447b8489041a288a3dac7b5041a1ff4513492fa33a195a491c24500c609fa066c6290199244633c89108a83121c752875484d3164488b854104d1245e25684811ec51ca62238728922b03bc7818f7f058611fc4b248e79e4e1cdc25d88e70ee9081681182048c4b08843128e6b0c8122560eb889503a910a600d84289223187c74c48fb9a36312c0b48d4091eb016c0308c708a03468453e81810a01234634980b703aa07bc53648c9866609bc25c48bb8ade16b2455c027003609fa451ce050976382a44eca411bba37843258dba8feb0afc3fa43c7883a00b413d8314869b19cc1a683c69133141c3098ad8912b07bc3ae46018c021db2087c68d0d22459c8fc85b70cee0a4c8d7810f11230f84131488f8ba6175402b883690f71e3c2524869926e048c56c485f92d2048c46d485991b6046c43248578526018c3d4911714fa0aba40ac16306cd1fb621984ee88f7464c23d47d592ee219410688da8f53041c74b477393e217dc4f446dd956a0ffc57044d789ae2c344348a828d7742e41a34223844600b2350cd610ee51a06265865a89ef13dc48b466d8af202847164601814a15e4878860103a519a60d18398800f097c1368007102d0dc663b837119dd199e168807c8c0304244a044a9928212a22d8cb07152e002a2c3c4650ccd15fe14985c08acb0a4c35043f99132228c1fc888e845319b411445418cee1502127c5bf049d141626187a885c70b8c455450388921aea253c0ed0afd12261d78680880f076c36e43598b0e16b2097c12f06b106fe10681be87e725b43e840778f1e01da1eac6730fda2b921e6c42110910eee1dd8392876f19e434d41118aee0f1c016850f02210e1e07c82ec86e3384481d435789120cac32d432f92de0e52138c5b90b761802135cfef04c109067838f43048109861239058840b166c4c8404f809e101a05dc61d1029019e47083d480c7019c33e837105260da41f9806280cf019c29780bb070e022a05dc0670a6e02ec102826100ce1f5433e82710876051a130c52900cd08168768066832b217c48888c880cf0cb4135894f00ce026c5914067817609c4130867d106e0dc41ab894f04d6019c1968205087621642e08acf0fe615ac8c5887b0486122434d861b0bca06541978535001a3962197c8f50466234c2938857001a378218dd193094d09ce19782ac82770074053406786e2019c87583b700ce0dc41aa827321d62874196808b063614b42b2406786e20cb41aa835721d60944139827102263b3c09d89d70a6a14dc03385070a0504ee1b8867d06aa098413990eb0a0a21ec1ab8113065a04ec29483cc8acb108c03385648a0b0dc41ab90eb06aa098442c45038a0a2b2a033c50300cd0ea61d48ab08a0b172c33485b10a0a2b4a445cd0d237922160028c0f02d232da0caca3d1462065451a487f930e45dc4be4851960e3fbc2e046518b3a2a722aac4d511210a1601a8284863719441d5835504c2214418d808b0d4645d42c687f90aa921ee4c28acf20bd21e62e4870c90af08441058924887310e442b8211124921663ed885108f1215e442843911f5214606982c122f11fee53f8a4d08ce29720caca39032a254a1ebc3d710b11da6491889d184d1ae615186608453222c114888e8663012c03e432f80960cc403e4133865e04ca066c5f70199189606480cb0c81175e18583448acb00342f286391cd90d1e1a382e68a07140c56583f907fa2a92281c3fb07fa2a3226bce8b09ad13d62af85650d32) (ReplayFast.packedGroup 6 0x383200accd3002a036c18c8c5900b6121c01e80e3036636b40b2825b0a42337c35f86c70d82165c365874d10260c0c26f81af058619147c9879b03b2380478987d90599036e00a8c591bfe334c2f384870d9a1d2418189bd136e0b0c1638de31c1e214c6fe401599a6036c02480471bc6347c70685c5002a03e411f40159c1a1714243803d036636b40b280b50676096c0e787090e661dc400a8408839f121c07181b31b5a05943668749102613740d781b50b2e0c1c6bf40f9890e00f41ed80f90809036e0b280b500fa334c24380e31c1a073c70780db0e923ce4423823f88be38120e7c1b31b5a38340b280b500fa073c66982a31bc608fc6bf806b090e1e5c12e87330ee23d9c1ec8cd11c0d09763668813036a05c212dc4b30962383c3cb8e0a847f06cc6d680b503de08fc25584b3066a1fe419e85d71c1d08fe0d98dad03de38342e28487007a038c0b2823f08ba204c2cb86cd1f261c2439981c10ee2102468f8015802a047c12e423f836636b40f7806302ca02d40d782310b2e14e426e8d010e92347c399811d0811073e706806319a6121c01e80e3036636b40b280b51bfe0aac32681cf1afe07bc11f84df0e8e1b2c4098093035e0b0c1638231045e37f429c86a71246340486f83eb1a3d08fe25784ad096238147038f4f1c15073e326848701c606cc6d68165016a073c14389b709ca137c7038e0f0b2e12ac25881591c16380419c88e1062206bc3678dfc839f121c01e80e30e921d1c39986cb1026024c0d781b505860b1c68f8dfd0292248c27e85c3081106ce0b280b5083e31640e78d4d02ce347c0608545008e38147018e0907b6111c257806301da38342a08d7f020a096c66981b3090e1174409838d080e08fc2cc86d3209237fc3a6828684b7073c6a6816502ce347c20f8c59008e02d42a28e031c12030470283db088e018c07685411afe041404084af03ba017400b823f033216047f8423f839e35340b281671a3e107c62c80b50a8a380c70480c11c0a0f6c70682a31bc61dc407cc0f90e5d005e70680b508fe02ac1618581054644cc00b8de31bfa0ffc200823f04b516067068dff0556193448a82db127d005e15191331bc637f402185c5047e005a0ccce0d1bfe193426f87470de606622a0c109028a052c0d781c509fa334c1c6c4870e2d073e7068165039e107c62c8e0901da07dc05a851d0a8a146c7028e031c16228c22489510b323ce43a48f7b0f6e13746ff86470902383c16a8e06839f107c62c81650a8202d42a28e031afe347c0e7845f1c1238144a887390de63f520e7cd1f016a151410191292342018c0e78e0d1bc6146c70185c50082147470288a307b61124819838d15e11516230804b11c60a8c19d4541820e059420f8c59008e02d40318a7d0a4e01f220fc20300d61cb428e841e88ef018c0a4441f80d6080c20f88a31c0a05b468f872d020e03940b2806312da380c8b0803720f240ca234c0630295117624385451025106e28c8e0483fb14640fe8e0487e712b470343259e722542148c4dd1d46254205ac73b01690a166bf8aa11c0d07f628d81531a9903e639b895081b712cc4a940b5816a382470585991b5a03dc07d82b0816b382c05a8e05050a334c06d8dad01ee03e44418e0681f303dc62c80311c1212c435b8cdf1c12032c23f84870b9a380a06dc07f00c2382425886b701b607840fe84a71e760c9462c80f91bfe193470641fd8522382425886b703fa316407c8dff05ea0bc47008dfd115a1d243a38f390d960fcc4f38e0687e7382406d80c907e626f46f1909705860e44234809487e711fc243847707c6380a0fec1e11c1212c435b80db01960c943a4875309ba11fc24184871c0e380c0fe871a864b01ac10186b71c122eec79c86c112020594396816d1a3e041c28b89510db2380c1ec850f105a1ff2148c0611c1212c435b80db1c1e0c946ff80fb1b5a0a4470383df090613742c287490e8e106c3a1862c8523383c1928dff01f636b403086b71c120fcc22e87b70e8a1d3c148445d864a37fc07d8dad03c2382425886b701b6032c31585411c06106c3a4875309ba160423f85490e35106e35b8f391eb90fce6d68e0f00fe382435b84a70c8e3832192c07f00c2382425886b701b6032c5dd82f70c961ebc25387490e8e1d146d686c10d961d7c0ae8a8901ee042c0f58e011afe31644418d4d0062381c086841b08fe121c701889f048e1f9a142c0f501e20ac2085cc59050a378a05ace091c1612c405a83f31c0e0fa40858cd301e203d462c8dff05ee22b4707874908ee1b0424a88988217382c70484b102161b3436986c10e9a22b46ff80fb01f2117462c410b9c1602d41f98e0707d20c9462c80f901ee37fc6d682f705e2383c6fe847708fe3b1c4de87a70ad6378c68f810b048a17f2192ce09096221a46ff80fb064921a635b88ad0e92179e36088fc864b0fcc70380bd1c1212c435b80db08ba1af4363874f0e9a0c92234c1b31afd117603586b708b90fce70484b10d6e21a43a487470d821d0c36583f31bfe03d407d80f919a6316422ec8c912010fce35b8e0917760bd417b82f11c02383c6fe890319a6120c4de8de3048a11a4701805711fa316407b845d07e636b2234c4690a960e446bf445d81960f8422e802d0886179c2c849039bfa38240788c591c1a26546f182db1d99)) (q (ReplayFast.packedGroup 6 0x1c644b6823f01fe35340f188e703362a7c70540658012111405680b500ca31640608e051c1a018c1ed84af029206bc0e38cd3007a121c40980f902161b343aa87330bed019600880b50251002600880b50012380c0e68c5900ca36b40c28e09025326d435e87371e4e2544702851d1a9a3c946bf81c10501019605a81cd18b200247018489002204dc0f280c500ca14dc094406580ca212a0f2c137025202b429b8148826f02d40e68c59025200247018011035e382409b87dd19a507360c4899c826f00540d78203016a01340e281cd1afe079404081db150a04dc076801118b2016c01b89b5042a1af436183af0e02085c268875f05de0c746ff8c3d055d079636a8eb4839f3d9470641298012380c05680110a8e3aac0c481771b5a31646a680e5006e04a405685470312316400484e6825301bc35e8f27140900260948e05016a053462c8009030a05dc6d68d4d02a63822004c0ad016a0534004899307ce108c4bd8011177624ac4a0854704d209c40cec5551c1105360c485448013316470481291c0a004422780091b5a07f40a98e0b1a9a16640bb888c801300440948e05138e1bac074844f095e25ec02a80ad030a00240a38741038e1b1c4808cd2801311fc4bd81291c0a01540568011016a279c2188e0707b2002486e84930f1e243c0378cd30b761afc0e786cb1afe024479281af1d523532094c055015a2eec7fb81e51afe04a40a680ff020e35340ce85b71e2d06760f183e1002243a44308e071c163c942a586e70de606720a6c063029904a605680551fee2eec10f81290b9e1642094c0b502522674157421f815a01547fb83e1005a224437241e5815a01547fb81090fa20f84212861f03ca15e40e283851c61079602a8ff707c2109430f806305f1073e08481c119fe031417c41b392a200f424386a0815b149c056410b87b61ce479c87070e921dc46f182a31bfe03bc3268728817b02f460b88c2817b17e420640ad8a5638242878e03002a00444494015816a111c22a8e0501823162008ce09002207940d98dad02ca02d414185a9046100460f281cf1c0a12bc00a81b31b5a059405a8bbb0022165c141822f040a087c45b80b3015a059405a81e5036636b40088283045e087c05980bd0d4e0ebc5dd8015040a073c70282c30b42408c1708dff0642042a141c1b31b5a07cc0f8836a843f00442cb81e5039e38142578015036636b40b280b51776087c1028c59116e03a414180ad815a23a423f805109ba380c3ab874885072eec05a8165036636b400a81e50022087c1028c5901d21a9c1d781cf1c0a12bc03090230b42378c16e82e105550816408887d1e5100460f281cf1c0a018400a81b31b5a059405a8231046607640f781f503e60ebc6bf8e0b1c0202040088f29207a0b0c3e18dfe8023073c70281b31b5a02d40b281e5046207c46a681ef1afe02040f98e0103b23afc11988e1095e018400a8c59116e03a40b48d1f01523bfc82b847f050637fc3bf82f51c1e3cec3208f39002107960e78e05095e018400a81b31b5a059405a81c70386072c68f8d7f03ca316445b8169006635340f88205046e0c3c1818e0307b600cc308430f83ce146c7054303875e3164074808117760c0c4ef904b1c0237fc17a8d2e8607014405a8fed093a378c79e90f705ba0aae6ff8a951bf9081600a81b31b5a079462c80e9038635fc0e581cf1c0a12bc03080b5177616942d58e0b0d36079c1028e0300a23fb424e90f70156042c6ff82dd0d8229a46fe4205802a06cc6d681c31afe071c68f81e518b2169470581e70b2e05a46a681f10066073c45b8103010238141ed80e9095e01c45018cdf0f121b1c177848120f61d343558e0709c613143158e0e83cb00540d98dad038e347c0e18d7f0206072c0d781cf1c0a12bc0b280b51776468402284450a8a380c70681e50b2e16942d58e0b0d3625443a88f390a961d247038f7b093243dc6ff41e582ca073c70280b5002a06cc6d681c71a3e07941818d4d0a8a380c0e18d7f0206072c2a88e0b12a2401c39e41e582ca00548d08445036636b40e181cf03320f041ca41999c1a36b41d78e05095e01846ff80ef0c9a0664707891d1cc61c9c3ad80750c1906666ff81c31afe02040e581c70c9a06641e28e0103ca0bd448a4199855637fc0778d1f1afe040c0d78bbb07a2081441f847f1c16079c0cc4303836636b400a8045016a1b6c47942d58f2e0b54705854b1c0d0a1e70289e7086a381c187891c839f00540b281cf08be46820e7c015036636b40b280b5177631640e782871a3e02a40e38eff0c463f1418183e9092e13042d081ef22710c0e77f804d038e02a47e5850d0ede229c81a4287850e3162166c7050561073e00a81b31b5a073c68f828782d209e628e8d4c839f0f840b281c71dfe116c287890f04f2052200ac369039e00547018cd3036636b40b2897b050e347c01c82cd035e383403a83650e0a30e4297851d1c0a0c0c226880319aa2cac70384c512390c0e70680b51c0a113466a8e070f1e012c62c8c87123a0c2c2628fb6859b347c0d98dad03e2059405a8f93045e14bc292836f10ea01d4706417398b200c402a83e507ce0f8c1f088cf1c0e381445b8db702e50a1e00a8e0302ca0976031823f820e25b20e7c0151c0606cc6d68ead056103e60718eb30121005600a80db88a6) (q (ReplayFast.packedGroup 6 0x73e0048013001e042c24b81d0824b111c25783db00c203b4020875f1e763dfc78f86e10e5e3ce4092840504a61d52007c1b5033a38240058e03088e12bc0098dad01da004405a81fb01b20bbc28d8d4d03ba003a0dac10b1c12002c7018447095e004c6d680ed08fe382c2cc8290833b042c704800b1c06111c25780131b5a03b423f80091a3e0044261846f1c16034c0f08599042e13740d781b10e8a35fc4738fc71a99042e70480131b5a002c70180091a3e042c28c851b1c0a353425784472066056675e842c8217004c6d68e0901da002c70180111c1607842cc80d3042e06bc4088c59136a005c35e40d3802e1bea009c0131c1102fe2a4847c815b034c7048c5901d2016c05a82cd1c0207a4158825b0ef23c4c6fe40138016380c00880170d7a26d462c818f0025005e0058e030e6e3c9c4a88e050a3202b470540138026334c0058e030012347c00880452342111422f8e051c1a01841ed8951095e042c23f83cb1afe020408181e5002e0c3c6a640138016380c0048d1f0026063c05f8e051c12033c071848712a212bc22381af036a3ce46bf874913b20c1a05fc21f0a3a353428c8e0b0982002c70180091a3e033c0da8d7f1c12121c0ac4013810e002c701801118b2037400985191c1602b437586c3039d004e62c800b1c06002468f80111c0a458446a86bd0e6e3c9c81980bf11461d64207400b8016004c6694159896208520a9cd7b00dd049e16582f70c92023a067ce0901c6002468f80390022033c62c81271c0e3fe488c41278026049a067c1271c12002468f80b51d5a15146d6817d1a9a033c071803902a5049e7048e0300221f7462c8159024e38120acc813064a1b320a9c483085a41dc0484129895e04a2093c0e30012347c01c801108be146428e8e0b1a9a02b408086e70d961b8c4098091024e380c23f84fd00964082094c487088e03e2067c0131c0d02b60048d1f002214740a6400b892a46b405a849500a23e341f1801121f2002c86e85b10a56033c0ce400b9c0a014424a80b51f1a3cf41f180091a3e004422284610a4e31647048e0d085600cc07484af083a01bc034800b0d7a1d2407f873702a60a1c6a6851b0349004e1f18011016a01fc094844508b611847028c5911ea382470680e9120212bc03486bd0e921cdc2188435002624740a984c51a9a146c70580ad1b5a05647db412983fa382405a81e718b204a4295854483cf038c1348e05095e002468f803907c600444e3806f0dee1af435f86c70e6e1b2c3a684310026054c6a6851b1c1602b46d681f71afe079c0da86f90122152423f8862815b002468f81b70b3202b20fbc3e31c0a09a407180110012347c01c806f0d8e1d3425786bd0e6e10c400981531a9a07dc28d8e0b00c201fc05a8281098a03640acc15905de057470042819c0a12bc00880091a3e00e4071806f0d7a1cdc21a8271923a38320a9c011138e1bac25780091a3e02d40a98f25198e1dd46d68d7f1c02382c19c897108220c2423f8e0f1f3e37fa094d0dd19a609a41f18e05095e02d4025807d084a11fc0048d1f00223ab40be8dad1a9a1e9c0ee81290d9109a61f180091a3e02d422288b7009621ac75685450a5610946698dad02fa11fc3d3881d1a990976796842c83fb146470581fd235a130423f84951c12334c07184b104f2085603f80091a3e004405a810103d63c643ac82ef0dce221c36587a71b5907f61f184c1227105ce2168d4c829b27e46a6414788fe120c212805119a504de4da8f75122d03060318144802b05240a3805306a9002600480150a62149423b40158012165c00880b5035e05cc669804d038e07146d68d7f0102076c0a68e031c1203b410b86ff0d8226d462c80c1002a07f47028d4d00c20f6c2578105026d053605a8215029a316210ac17319a6071c6d681c51afe076c0048597002206bc70480ed042e1bfc36082151ed508be23f849507e6137210ace0908b238320b9c009035e165c10a8e03045e31640b98dad04ba35fc0848e09015a111445b83e10f621c64298896c815b03740088901015a1b0c7058701186d09760b98087001215cc6cd4173845e316401882151c0601540d78009002207046bf825d1a9a38240b9826902ea11fc87c42698a3a22da12ec10503c600447f28e0918b200c406e86c922320244703847f07c643e2117c2151c0602d40a64215842a087e0718e08842b06bc0048597016a085406081cd1c12381422284af08b908560d7801118b21f7470441fd839a14e403241759202037481f41518b8a2b5a094c7371e4e10c40098150815b03b4008803112021afc36186cb0e02024488c887108fe0a12032c107008e05d42344009801214d4032406998b200447fd40659c12002422280ad002202d40328dad01da04a4701806918b203040238e0500c60f6c53e8541020e35fc6a681e594d6254209bc0ed00221c7422e870319a61d3400b84dc80d301a400881291c0626d436187011b5a03b40d787dd19a607146bf81db042e16640fe8e0a825336b4094825d1a9904a6004845b1c0a11840a98c5880d302b423b40659c12002422280ad002202d40328e0300aa118422d8c591c0a04a47e281471d52382c07f8d4d00d21dd2094ce0918b203a47028011035e071c0e08cd31afe00c448086bd0d7e1bc43658091223211fc70383e32322) (ReplayFast.packedGroup 6 0x25c04e87a301b1025e034856b20d101be034856b00ee06a404e82bd20d20362034c0690ad615642378097066e053c1ca83990eee02740374097812e01a42ab847108de15642b5861b004e006c3ef814f07321ddc195809d05da20843f180a302c2104c07e40a38d4a1a8c1198fb30d1e1a9411984ed130a173c29a86d0812f01a4238846f0ab215ec2b580a521aa2634089820303ea0cac25c84191da2166c15e802d043a208409883f50a0e1674561406980d215ac8f3855d09f201dc051822280ef186c62d406f8c360ba41768821057e1f9a034c0630049018643a84fe807346840eb402b84261efc2cf4017809a04240e28144802700ac00f827e8023371c3b9400f9cda341c2428e828017032418585ee8013382400982790022002c62c8e0d08b2002468f803301d201bc35e8f270d82004c0078dad016a1d6479281eb1afe382c26380ad110d002e7048013001e36b4005801108be063c75691a11c06253425080db1111004e702800b1c0e002468f80111c121ed44f387410d8e004c62c80330ffd004e01c81af019e334c0078dad0f6a004c0e181cb0e1602d436d40138012347c01c800f1b5a06bc0678cd3038635fc08181cb1c12005c0f88e050016381c0088bbb13ce1ce43798013016603a4077819b18b237fc0bc870b234223cc16a904b067e1eec70790f70a66383430f8a8a8027002c7038e0513ce1d043638039001e36b40d780cf19a6072c0e18e09002e002468f8011016a20a462c870b11e6004c23f80ab06660662009c00f1b5a005c0058e071c0a279c01c81af019e334c79c87490e721d0c0e18d7f1c1207c425a897309be382c0098e0c8073005c702800f1b5a002c70380091a3e004470480391d5e316445b803301d2054a01cce09001e36b400b81f11c0a002c70380b51776165c01c817900c2334c071848309f6357a030c811040a126c60d40399c12002c7038e05096a316445b800f1b5a002c70380091a3e004401980e9026e01bc70186c70e9a137423f8483114a334a00bc069002e002468f8d4d0202002c7038e0507be12d4030800f1b5a021403b89e701a61b9c3a186cb136211ac2a480ed1c16152c6bf810b035e070c66980390122038404b86af1bfe0b0c11d82b70f3a37f2085c00f1b5a07bc22281ad00364402076ce050016381c1ef84b51a9a01dc21b85dd001e36b405a81f501da1f3432a839281db38140058e0707be12d46a6807704e210da069c00b1c0e38146a6807707be12d421b80091a3e040400880b50eea331c7058e01082209c203bc0091a3e004439e86eb1b0501a66a68e050016381c0048d1f0022316401988b700d2279a00bcd4d002e3822034c73d0e821bac3638c410eb1005e23f800b1c0e003c6d680b5090612046698e0300a2229479e83cb035e35fc00b80e91d5a316200bc1e30012347c0808e05001e36b40058e07002e1b9c79686f31262066c177854b1c1607d435584cb1c1e0bdc17e8dff05ae37f200bc1e30012347c0088758801f002468f8011016a005c0f08e09001e03b42cc8cd301a6380c03b847f1f1a06bc10b86ff1e5a01a4092814c80d3005c0f08e090b320044076800f19a6034c70180b500ee11fc7c681af042e1bfc7968051015601a4101800b1c0e002468f83e1028e109c2bb881903a205cc086811104f61fd203bc00f19a601a403b805d00b6353409d8c5880ef005c704859901da002c70384b703c202140048d1f002201dc79d86d71e3a3d040d781b11afe042c09281588217034c7018e0901da002c7038017096e078404280091a3e00441f0810b02b346e46a6410b816a003c66980d31c06014405382c3021a3f1c01687e5072208ec15c8dfc80ef042c6a680770a3a0496034800f19a6381409288b7027705f48d041258016381c1ef8f390db2382203bc00f19a6034c7018051002e38242cc80ed03c215ec0058e070012347c00880b50dfe1d2410b82191d6206bc0d8831d014e0aec6bf8dff05ae0b7c0868fc700ee469c2ae410b801e334c0698e03002e38242cc80ed03c200440858dff024a3cb437f8217043206bc35a82fb07650496004842d1a3d042e0048d1f002e38242cc80ed0016381c25b810b09c209743a4410b8012347c08080171c12166407681e100220c7410c86ff1e5a1dd2069c069001e334c00b8e090b32002c70384b703c2002468f801107ba120409b8c5901b6018c02083f501da13743a4874b0e661c042018217024606bc60d89a080d3005c70485990016381c00880d31c0a01a4701813708be3162069c44501a601a470140d38016381c1ef80171c12166407684b7090213743a48f390db101a6222800f19a6005c704859901da078400880b508c201a437f8749042e06bc1178f8c802f382c28c8e05002e13ec70440458f66077c38f40179c161464702800b1c0e002468f851b13ce05646a64013816a19343238dff11d6383a005c0131b5a002c669800f8012347c0db80ce8017004c6d6800f1c1607840858e09002636b40078e0b0b3212c406980ed0932125c23f800b1c06004405a8bbb04320ebc00b86bd0e8a26d426e84e118b21114322804523421b6c29b8fd2801f106c0098dad0216382423f80091a3e002c7018011001e35fc040810303b606c409281cf036a067405a82ef01b2080470082fb05ea37fc16b813b0581))))) (q (q (q (ReplayFast.packedGroup 6 0x88419b82e70722050c785815101ce021405c800302e6298c61f4151832a36346be84bd1b15039e57780e71e060bcc17b8d8081cf2a4c54881dd01ce35c20a1caed106612340a88aef02862a3c5498157097a34d20abcaeb0ec62a620a8cd571aa635546a385531a95050e5778f0305e60bdc6a741418cf6028c286869b0336209c1f68aed0772464c28785250a520b0c0318433035e053c0798143082a055c04c81c702820e641ca87cd01023c2c8c7835d1aba34f46a88a091ab1050e0e882ea82833f041ca859506ba08846c98c3b1b22363c6ba80e50c6504ee275867b104e150c406806c8147143c413813b0a4a058c0b080f50a5219ec051835512720514388804d05da3e4c0a086930aea15a413b832d08f605546df8c471b4a37246648dc307a605420a0c04d05d60bb429281630a5219ec34d851b028211e445a83950d520d8c21f832a82831fac1c88cc48147209c07a84eb0cf60d841af832f072615a405190b90a3a464c5678143012e23bc2f9413b8a4a14a40a08577027e2c640e782eb05da074409d833702f504ee09d839106c907461768c111cba1aa20e7c19b002e0e641ca82d704e9062672486e91c8631dc72783731b9105ee1bb86a881eb188413780f502c20f342ed40f58c4209bc0e790d1138a10841e684f701ea0e440d1834681eb062441385bb082e14ac13781cf138a0ddc1e684f708420cb486885250b7214a44a2836d15ea0f2c0bd851f02aa3e3426b80cb1bba0e3c52080f4839f105c292862104de062429491e50bb5062620b862112ba1884137884902c20d9c0c485750aee14341a3839109ed0626310826f109214940b0852b033614a433d8819039e06240c241cf84de0aca0e2c06d028906de2e08261003a1aea0dac00d0dd106ce1968b1109ae06c60aa859e824329cc5188aff154a048456341ad801a0e0a0d4c6890bc9067619685e482770b5c0e983a702761d720cdd1a1070e01f2073c0e705e63b0447b418990ce25120c2c3370d51055621c83d680db01b42878476825b0ddc3d4406d804e00a409685350852066c036816502c203fc1be8d49030a06240aa8da518a21bac6f686c31ed611646f5419b8036009c0cc406d86fa05841b38251004e00a40968165021203fc29a818503123b4c23f835b00da30b46238c3b02aa1b9c36589bb0336304a036c47f0212058407f8035033a23e403686bd0d7e3c9c36581551a7a34cc4dd8cb8833b09440b0836706b604240cdc90505ae0e620ccc6790b9e20da0c7c32d09ad05e6712808a82ef2dcc34d417590b225220b9cc3f1b3e113c6cc4153851a14fa06dc0bd00c6004408f80db0a4e003205ec0bd118e22fc3018b2a802b04240e0801481bf13f4292815301be39b401e8e87045a121c22a8c95054e147428c82a51c7235bc744829f1bf601740f584b11c320b2c31b41539cda3a1c0a984871cfe290c2cc85191d11038e00688c50c7239fc7438e6d095e40cc1ed87391e721c1c3a480e30b2e151c27e840302a600dc4e640e39ec6137464a80e31395056603181d681a7034c0e1895680a70d4c02940d383de034a04bc0970c0d054e22381b2829b00c40ba414781c6446209dc1f3102904de1be856482530df4245412586f21caa088c32d13e1043e01e8128821718d43ed4103865a2a1a01fc035007e23da07ec37f021d03ce1998a2d07460ddc18983d1079e397435381c301e607bc395823081eb28f45868d271275038603a801101b6038459540ed90ca252408f896881c3047c05e40db80ea2cba069c1c30dd9033e38988de816b01d459540b3823623fa053c11b1249025e03487f680ef176c2e985b904c501be30c806f0cf247b2037c52f014e14b403786190d460cb405a87fb00ee35ac2e985090b7224ba03bc06f065a1a8c03b809722ea02d4059853100c616b42b7887507ea034c06789b31b0a2a32069c9ef1b0a2b62067c4670a0e2ada05ac06f00c61a8c30c86570cc2034c2988077012e45d419685ad0ade21d40a486270a5a029c06789a5016a29fa069c619115e218c23a40cf9a5a34ac22c8c22816b21d449440b3926e246c233890a814f14b404b806f00ee186435186b90baa26b42dc804b1176109204bc6a321be16342c787f880df256c03789af0c321a8c05a8097016625ac05340b580de01dc35187e90c3226bc2b884a509862622037c0770fd2186435180b500de11b205ac6190d46229c330405380a60512059c6a3062901de30c86a30b520eda037c56706b101a6031806900de01dc12140698ad6186c05a806900a21292034c56b00de02d403486a3011602cc347861b18b6270c07a865b0cca202205ac06300ed02ce0138608815b2474439407780de1a3c034802509e611c442a883a80df01a40378e23016601dc03780690ad6186c89f80ad002621541cc82451a0501de034856b00ed02ce034856b0c3644fc0128076815b15ac41540ab82ee08fa051c51b20c501de30d8a5080df01dc034861b00de1eac2b58a50812f03d4472407780de15ac30d913f004a15641cc406f8c3615ac03780770ab21a6c33e802480ef01a4037856b0c3611c403b8d03049a1e1423786611312457c126801d0ad6164c3bc80f5104e07e441040778c2a13d2037c61b0ad61a6c30d8c5b0ce20dd4034856b0c363df44e1406980de01a42b580770352) (ReplayFast.packedGroup 6 0x42343d6407f80fe020c8508067010202a484680c0810314bc03340198032028c040807f0f261ee484f87ca8047027404080850045027605d80c100ce028c3e9809d0d3e4234411409d81461f4c0608349010202c4411820f013a1f8440340b18692019c05880b8818300643d240bb80c61f2205cc5672055019e05187cf00321e84040807f03764234105881f0f1a14ec400909f00cd006642280a30a5e0062056c11f1585006600c808a8153423c40d4023800602b200cc0a9003202e405d85790492020403f8083018232f44c681d50d0e008c040807f1f7632fc74281830441030605c8677105e02a403f808301820e443458cd6818338940d180a9017215e4124876d0f8e19b402a84b90a6e225205dc24922a102e605c80a900fe02141bf8cea8173096400cc0a9010201fc041856d034e1e7c33581d3197a0afc15e80190a9a02ec1108003034e19ac040808300fe32f415f82bd0032018c3cf81a70cd615b40e98081010601fc65e82bf057a153405d80b10f32124405c40bb843604d42398eba803315b40d381d30f3e09240d0846f08e2086c00c8003017207d406c82d10a66243a05cc56d034e074c3cf81a5222e0bb43828394815302a434e861d106a286c0408085015b203c84388068153208c052808500fe1fbc8488840814745ac422409d81622b8a033c0630f8901665bc8b710c962df2029c3a500cd013e1968b2a805b242c505820f1539007e0c0807d01e2074a007c88b11f5001e584802c8007149c00f800301ea13ac33d826b001e15dc29480f50006013c0318007054a0944275867b104e414c2d7850914e6014c1a589a4809f003c00f800304a203d429484eb0cf6209c123826104d616bc56783ed15ca153c02780a9030225342848a4d14e6014e03a85c8809f000c07a84eb0cf614ac123801f04d6209c567826107da14a4027818900ea2cac59185fb150d013e89480c701960d5c0da81ac801f007c295800301ea14a4275867b001e209c123826104d62b3c1f685250466014c03187110fda144402c86990d26013c15191292342104c14c80c901963f1c330894d0c7a2acc0568906809f08cc0c4800d066e013a029c00f0a5619ec27580f50006007c294826b0a4a209c13083ed048e2b3c2d7843b00a61444152823304a20a8402788791bb231346e78dd5045636ea027c6991d020032007c01f018a14ac00180f509d619ec413826b0e2213ac2888693001d007e001826d003e13c4027813b0c4615d4001906d10dd013e413867b09d6007c2fa84f1052605841b686230aea25ec1df85290a4a144441c81ab02c2188c32786a9094a027421f815a803f13ac33d90ff000603d4213801f0a2220b429282930a5614a4098812d02c20db41ce832d0171007e28684eb0cf643fc07a84270ad211ec2bb86930d3214941498003048e14ac29482c3001e08cc00f91a1009e0b6c4f6802d0192032c0b0836d073a198431f80a300ea02e2051c7690176224c26a91b7112e385c3b58e36803f000c275867b21fe0a4c12380a30542453c00f802c81470a4c4bd84f0801f0ddc19983a0800714ac29384eb0006003c05180c10a221a64149837705510306051800f05260ddc46e40a3801e03d429480030a4a13ac33d80a30d32188c30e882721fe14442d7842707ea01441498079112a0cb4060815509ae167c61981208147003c275800301be14a45729201065a14940aa805905260cbc1ce80a281bf142c007800309d619ec06f82e705da01443c18293003d037e33d869b0a4a14a40c240c1865a171c09040b982aa028e1da8a2913fe4744505401f82c2156c27b400f8006149407a852909d619ec00785750c4613bc41385f50b8242e412582e7030a0f241e18364801f14a4081800301ea13ac33d882710a22b94288800f0d32414c0db400f904e000c07a84eb0cf62b9428885090d32066c00f81b6800703d429484eb0cf6000c30e88270146003c77a80b9001a17045678fef01821ba414f85088183003407188c50c723a0c73684811d0d02e6149800f8006188c30e800f014617cc832899d1306209c8c28699055a0b64194863f104a41a476b880d22f9003e07a8003104e14a4311861d00c61c4409f800d0cf610ec31c800f11c60b8c156910112de06a406f400f81ea000c41385290c46187405180630e2204fc34c82e1001e0fc40e08639001a238c15386f50a12231406f400f8c72003433d847b11c60a9c37a850901c6231400740a380c619ec27580f50006209c05c82e3014502e68298ef50bd21702051c4eb0a5203d400186230c3a209c292867b20a60b3c28e80a3235a0b0c1b4836d018216fc85c89550886467400682e516b206bc06a84ab054e0eec3ae80bb01be231444b88a9017222e43bd40df9bc2037c68340c1874600b409881b2814719ec829801d027e170419685e909ae2c441b683a30361000e001804d0a4a14a433d850d0d36190c07986a8800703d4275867b104e000c0518ef50afd02ee6328c5f0ec2090205cc4551bf2377470b83011d0d028e051836d104e0da4001852501ea14a4275867b0a1a1a6c1df86a90172009c85c82eb11b2030205cc5ed0b81000e41380a30336143c33d802907b216f41f691930a1a1a6c0a0836906da0efc060836d0756149429483b90d52191432a820115da0b0c0d780bb0956)) (q (ReplayFast.packedGroup 6 0x6445c1842d1731031e005837d179d02a60058b7100e619dc33d867d0146002c5b880210d7a3c9c36080a917063c942168b9103862e62054c00b01522f3a039c0210d7e1b2c35e805b00162f3c0398b7102d22e0c1af8bd105fe055428d8bda8147028c5ee40a9801619bc1af80a90a362f44257812117b501ce0b2800b0cf219ec33e8799029206bc0398b610062204c0488bd308fe19fa039c1650cf619f40a4800b04fa071c0838b9902d62e0a010c00b0cf219ec33e852117a6008473888fd00e201cc5d58b61006605945b88bcf01721e640a480a50cfd0086005852117a619e433d8445089e2f541f08c2f121e2dc4499851d02d22e0a008c293001619e433b867d00422f64601801100ea06ac0d880c704aa2c7c18f83771461031e00580c71b3a0a4c33c86770042300c0068445035606c473886c50e4a0a5c5ec867b0d2a19f40d982ed06b60df40708bef16f23f340a481c71741008600580c705261a5c34786950cfa04b40d580e905860ddc1ad837d06c20e5409d8bdd176a2fc45c682cb03d22da400b80d3078e1da4010413b801619e433b867b0cfa01d407080bd02762e0c5b8816b029207045cc413b8cf219dc33d867d0c9a2c7c51e8209175e2db41d8814903822e5209ac00b17ba2ed41628bcc81d306ac096800b018e0a4c33c86770cfa06d41ad837d06c204d400880e9121904d60058d9d00b62f745da8bf1171a00d417a81e9026a3024642818918021114256813a836b04b400580c71b3a0a4c34a82e703662f745da8bcd036a11146e5818921d2302488d8c00836b002c1498695025a0b9c0d98bdd179a0bc40638bb5006a298c3258639181106ce33c867700ea26020d5c12d00160aca096c293052e2fa433b80750259031e0638297168d031e1498b5500ea19dc33c800b168a2d443268b1f107a19f400880ef0d2a0acc59f81ab041209541768d29169e0d6c1b084ad16922ce417a81e9018d038e0f480e283632ecc14b8be6835b17145ca41ab967e17145a541a9801603045b08b5b058a2d7a0cfc00b17a62f545d585531771066e00582ac832b3adc77341858cde457a0b1cb770bc62dba0a8c6790cee10f405e4141865a2e8c0b688d281f70bcc14487f081e3115c2298b5081ab040c34b86790cf61a546018b55088e2fdc21184290dca012c43d40b58e8203c2005c00b02c6035405a86970d1e19dc33d8293165a1ac41b68705040216b42a3400b816a19bc07d80d7001503ee05a866f028203ec14980d9088217c20a0c0b50cee19ec1498b2d0d62151c34b868f0b5a02d4149866f1f1104b631c85e517d502d619680b5025a19dc31c85e5181104b633b8679016a003429a890d0cfa19e433b801101d3036c67c40b5828202d43fc878b033e33ea05ac0e9025a19dc153851d17d22f8c00485e301690506074812d054e21b2074c12d0cee06141968b2b11a6065412882af01d22f1c5aa8035028203540b18b8d06da05ac3828ba282832d5433887f909561e2c603819f0a460d7c5f882ff03da372c0a88c0281d306140968677065a2cac469819502822d0401a80e903361fe40cfc4c91851066e06a816306da2e04382816b172d03a63388bc11d6e11445e280e90afa2f0c26287f90ece136a0a0c185025a19dc1968b2b11a6065412882af0bc617840cd816306be1fe43c5819f006a14745f68bfb05fe07b40a08bf8833f2d342648b56833719dc1968b2b0bc2178c096834106da066c5ff841119f5066e34786950cae1a3c34a84c91311065619b819503360a8459f8ba70bc617845d88bb709921fe40b18b7f06da05ac0f98b9483371a5c33c868f0cf61a5433e82af168e002445585e3222e2f8c76e8176832b2ed41508be88313300c5aa81031b96403c22a8bf6830b1ac4096c29d053604b429a8103168e2fa422c8be6825b0a6c19b829d0cee2d1c14a8bad006a2fa41a0828b00ea2cac09681630a3a2f8c2ef845117d60e7c5f38be501d215f2096c67717d201d446986970d1e19ec34a867d170a05a40b58177173605240e087da820704b42948102825b018c4d38a59025a244c449412d8a6e040a06fc1eb01bd029e05389da82030404096414f9fde0c6a028c051029e268c19b868106ad014633c841d0c42223c2db85b9140e0cdc13782ed00a2088c76b845b10b9025e8c9809683070fd46c2417b8a5e2b0a0b9c34d04ce093a079c61f125901160798c1880330064022416f803224520aec0191da9055e00c850282ab00640ae4151803234ba0a1c019094d050600c901482770064501413580320e22096c0190f79048600c8cba81eb00647bf40f380321aba078c0190dbd039e00c875e81c7006479d40df80321aca063c0191e05030e346869123f100ae1968af7005614cc52f402b80560cb406f402b818e22cc00c8063139e202c8b5852f143e2b9c10885291572047c0b788b11dc200ac855899f03d60bd426680c281bf14dc57b40c7865a2bda062c0c5097e12c473c40c59cea12cc73e40c181820b241658bca81832ea41638baa81771a0c33d882c81731a0c1a9819e81630cb446940a98c6214745ea40a380ea21d204ec3f51f9502164268804810726cc476808d129102062fa8149014a251a03fc10912d9019e13780f280330cb400c40238132056a00cc063004600642948066804701fc01180c10102) (ReplayFast.packedGroup 6 0xa7c5e382f317fa2fdc1ed8041065a300c5da867b0cfa21d422282e70eda3214022848118010076009801d007e19f4000867b14fa042400c8065053e002c22f846100622fdc5ee8bb518062f1c5c68b9317fa010c07782f3047a0f6c25785d08063004c00e80010032117c01f867d0cf605240328cfb007a00c201fc00100260a7c00c832d0d2e19bc34786770d2a0f1c22f846108c6058c595401d8326000200cc01306fa0074081832d0026000400586970cf21a3c33b867b0d2a19f415291a100720bb443a801900c22db45b882cb053e00fc1e382730255007619680130002002c33b867b0d2a19f407b818d054a060403e91a1003a012c176803f01da3b640d4403f8d2a002c17686970cf21a3c33b83c716da2dc45ba80050b8a0b2c4be403d80023ab4000818d040601ac00586790cde1a3c33b869508be1984231803581b605c405e4031802600042898fbc80432b0c42789da8033000433d867d030e0522009c001001619e433d8bcf002611145f4845f08c237a45f38be317c203bc32684af00f6254439f8f390e4a1d2439484e308fe121c62a8b6312ca0b0c191832705ea3b8200bc07b0001004e5f4810300262f8c2268be68027040c0088be108a62f9a008c0010cf219ec63140018002002c6f4400180320df4009800100f2040c0108011002e00c433b80350c9a050201ac6790cde19dc601915f01b500c600b80190026000403c81030042004433c867b0cfa01cc0188ba116f2300c3cc8149222e02e4083860117160dec0b5815080631a5c347867b0d2a19f43268ba3078e2f1c88b81070ed62e3200bc019000201e401080110cf619f400b8bc5006a2de40a48031035e071c5d9878716cd00d601a80170cf219dc06d8c02806b004403c8185020500c60058d9d0cf219ec33e8149017206bc0e382c3007a2d9a00bc07902060044337915f0042004c325864d0032002c0008d9d00f2004434b868f0cf61a5433e8bc71812005c35e88fd00e22da401980a9078d005e179805b002e301c258815501ce2fc40f5835f1719005e79184cb1e0e31ec5e640138016004415883770042004403c80010026005c179867706fa00fc01a8031006f0cb451e40358d2e19e4347867b0cfa2e545d18075164a2dac3cc80b90586020453a8edb173900c6081832d0cee234c108852d1619005e0058d9d172e00c4019801703162dba018c0710d7a1b1479387250f662ef41af8a051701005e33c867b0cfa00bc0198037006200d45b78bbf16ba2e9c0a58149002e02e44c68fb88027002c00882ad0032004433c867b00262f1c02b82c300be02e403a8b2516dd017e0c8801880af00640088013178e002c0008d9d00f2064433d867d00ea2c945b78149035e071c5ae803d8062443447e4013801600046ce807900420bcc00983230dde1c8a009c0210032094433b867d0222000403c801300ea0df45928350802719e433e82c31156004c33b811104a21a5c347867b0d2a19c401e868515920df405d88c1023e0f1a01ec6770cfa044433c8b1f007a03ec0198c8e807b19e433b90ef163d00660058011056100065a380010126062c59b400181262cdc02b8001169600840088b4105e6017c5a880ef00f219ec33e8799029206bc01e8b5300322d5c259809508fe12042438b4f166a284c4b8827d038e152459d80ff020e2bac5404019814601e45a880111682017c01082f300022d2c02b8093166e19ec33e8149007a2d4c0d78b47020619bc5a68463095e043c80d8b351692071c00c8b3c814701e45a880111682017c01082f300022d2c02b8093166e19ec33e8149007a14645a94095968e024c59b8057004200445a082f316a203bc03c86790cf627f426f82c30e9202e438788f7167d00f60d784b102862cf40e38b35090e00f407c409380ae03041968b2480af008402b8b50808b08f402f867b0cfa024c4d48877022e0112049c6770162047c08a815c80032d44010800100af19345aa4001804201cc02b80a3166a031c0088b4105e62d4407786790cf60c8c39086cb012a097c000847f09063ee43f38b4e8003002c34a80a300f22d4401080ef00e62cd402b80c700222d0417983230e421b2c393874d012a0ba44fe8093136e12b40008b57169e177464240958cee19f408886790cf6296c4b3898b08fe475c04a40c78cf20b0c16389231685028e5aa80a316a234a45a784ad00e600840088b4105e603bc03c86790cf619344fe832308fe1c8c76d8f3907c22d342f18a9a814701cc33c867d058622ac05180c18022002c1be82b081472d44010867b0cfa445c59b8b550c9a01d459240798022002c15684450cf219ec03c80a316962d4470f83e1169a11345aa40a380f22d442298b5480f3028c03c8bf501e2300a054c1c7029101e6051844500f22fe42288c0280f319e433d8011001601e47fb40a38efa01ce008819a8043002c5ec8b45004211645ee402180162f645a28d9d00222ee4081807300422f3c0c58677001619e43378bdd22be02f2010c00b17b22d140088bb91b3a01cc33b867b0cfa2dc40548021018e028a010c00b16c2008435f86cb0d821a5c33c867b035e07543bd87dd029a051c5e9847f17ae0f8c39a8edb17b60304258812107222f42054c00b16e22f645a2801117723674054800b17b22d146ce80210d7a3c9c0058bcf02fe))) (q (q (ReplayFast.packedGroup 6 0x4ac1cc8097056a16cc8a380ba800f00d42b98185006a15cc00381d3072a089c0204007806a15cc04f8099000e055c01181550125008e01a8573013e001c0ab8022800f02040158151000d01060ab815a806b017c09580350176010c01280970b66012c2338663032e025c00180408097010c038809c808700d405d80b900be04ac05e80430096053c0a5800302b2045c132404b806a02f405c80970176119c02f812b01761d940018116808701c40cb8035012e000c074404192be02d201ac0a500960104354806301b200d42678003014a188c092807a806b010402586a901b2068c2bc8623078a00d40bc84b900861db206cc0a5009626341d383c50f29017e4d1805f00a2025c0d0804f033a16d405d405f80a2019c038814f00be2064354815502ae169c0e9809901b20af41cc412f831a393202fc14f00e2017c040802b0ce60fbc310800704f60e2c2ec405f80e2053c0ae4041808215e434e802502f2017c09784a30f8d017e02f81fe828f051c1fc41238166048c05440eb81d6046c071417f832a05fc0818c4c832b31240ba8dd4832702cc08d80a8832333b471582cb1bd504462d985cb22ee058c08841679ab2059c6e2418d9ca2152c6ca418b8e1a058c1c04005800a0d44041418984aa172a0c3c17f1ca501e60a58078830b052c01541838a4e01a2081c44d02050606225810282ff113c081417788aa040a0bac459020505ce228810282df1124081416b88ae040a0b4c4d90205058e30281028057157c015415d8ac200aa0acc5630055055e2c4802a82ab162c015415189f200aa0a7c56d005505362b3802a829713cc01540df8976037a093c055038900ee01d812681e715d407941478b8608a2096c12d1a410476089811d22e602c20a1c7d70255050603180b282770fec0814135900a04aa042c0eb04aa2582012c003010a18740128ce080d3134c08140258b063d4c1288025010a0e7404b805100d20e64099c197034e00ac074c0b512be02ea04ec085073101a6095802d18ba03a2012c06300d2160c04b8051025616cc0998251066e1f8c32d869318f2172c012809c8267021419b8fce810b0cdc04240e9958628641a18918805b00b41da80e8810b0ad404b8051010a04aa096c89b068504ae1968b22814f0cb40534083865a020a090c32d02e9047e1968650805b0cb401640ed865a03b208bc32d0db9045619687d482230cb4104410f865a217a085c32d1c350406196887e81ff0cb41d440fb865a21d207cc32d062d03d6196899881e30cb441e40ef865a28a2075c32d136503a61968a0a81c70cb448540e1865a24ea06dc32d11b50356196896881a70cb44bb40c7865a263a062c32d161903061968a3e817b0cb459940bb865a2ad205cc32d162102d61968ae081670cb44fa40a9865a24f2051c32d1291025e1968b30812b0cb44764093872e0362040c1a5005501ee2bc81a3095101e62ae802a80eb082c05940738f823f22038c1a7005501961968adc80c305cc4a140018002053a02fc001012d016e000892080b3000431d4057800220da025c001105d011600086ac808700043f94041800239ba01fc001107500f600090fe8073000485c40358002412a018c0010ce900764218102803317fc08140178d2600e2009c183138900461fe8102801b461c44d8e8c80170f542dc85bb0842042a000c01300161a3c34a8659002200340008019054a005a00cc0130002117c3c0817d0d2e19e434786770cf61a545f480db00ca05da00bc00108be118422280130032005c60440198026000422f878108c205f400586790cee19ec06d829f00ca065402c8b6d1f562dd200bc00117fa2fdc5da829f0aa62f1a006c0110026000403586790cee05f48d0851d0f0200345fe8be9054a0352008c019003a14b400c80130f020004008800b0d2a1a3c32c801d002e1184018820301ee07d411b803518122e345ee8c0317fa2fdc5f4805d05ee03bc2578951077a3ce40718bf0806b19dc000806b0cf200d2018c44500261e0400586950d1e196400086970cf219dc33d867d0062036c01f803d17ea2dd45e98b87173a2fcc32584af02920bdc02e81dd02de075a01fc0130002002c5ef8c05171e2fac5d28bff01de12bc0ee829f15be2f2201ec001001600f45e7829f054a067a01ec6770cf202f406d82f70c9200fc075803d1712177c0ab8207160500fe0008ba1173e2e6c25783db0bbe0a940d6860a807b017432482f700021a5c33d867d01d607740ab8bf916ee12cc0b78159029100c6009800b18122e345ee8c0317fa2fdc5d182f709660174077895103ba02d200ec0130f02002c34a868f0cb2000434b86790cee19ec33e8103001a30245c68bdd18062ff417b84b3088e2fdc2148ead12de2e8c1e381670201006628c80118032004c337801d19f63bf400881030026002c34786950cba1a5c33c86770cf600348748c0917ba300c5fb849f0c9604ca00ec01300160004222846108be2fcc5fe8bd517fe2e245fd8bf9018a192417b805d03d603bc07a848702de2d9200cc42f19f5004e0008013054a0064000800b0d1e1a54330846108be004c0c9801d065a1a5c33c866f0cee19ec33e846301b62f745da803101da04d464282cb093e25945b4403180320004005868f0d2a198400e86790cee004c0c9866f08c2117c23180db17ba) (ReplayFast.packedGroup 6 0x4e0118063001231cc0b28233029237140b68d228013000403180090026059c6918165000a14cc0a480170d19004e011800100c600246e28165004a348c002852f0a66004c8d0820d0422033c016c0b70d190096083800514f90026000852f00020594004853323410026000816501ee0024017853300f900260118ced11e6356402e816514da07cc71d81f51ca2088407b894b110e36540ec8233035e00940048299053a394c6f58e2b181a06447df803b05ea1b3c04786c91caa387432280e70c4a17ac47788a0804b008c4798d5902ca29b40f98e3b05fe088407b894b110e365408281f51ca207640128deb054644a4606845f01be3912012cfd710610046000908f00c600140128b0f1586004401683f5119a068430f897922ce2c1400c8023161e28ac4e48629161500b60008ac313b6470c016401195862c3c580801102c645dc585402593b6249c0028ce7004900d60088cf0805b14dc45e40298002008c297894e804b0004012817a804f0dfc00040258046000450c820f0b2e14dc011800100c608cc0a487911381001e01183eb000d007628e801c804745ac0004013815a276a005c00d18e2000e00680031c91001e03182330702052468a400382ea3912000c00300023d4c00340038006001a000c001000d000e001800a801f40c48fc8422801b00340b9810318e500360c38c7680070d3c8b58f5321e6067404b82b500ce04d2000c00b001a003c0018000801f053402c4001817202d406080010152003c096400d8016000400681970026011400180a9018202e405a8d21001f04740074013801600941c982b5001a065c04b89350175003604e800b800a004c0058097025600340278e29019a188c08b400d818200040548063001604ac00080b3016a003c6788df3001a004412880428027002c04b812b00020b0c07080f1006e018c0598119000a042c032812d06a233c4062825707ea03fc1fb86230ae2161c24f400b8282004c27e80510015004e00080a9002602d2005c0b5017a025c00080a901821884030804f11ae0ad41c98afb073a02e41da853b041602c2003c141000a001c04585310162244c05a400782820d24002800f000a05040de802300160504013802900de001a014c0e1006e14c438a80b0804f009c05c80a902be0df41b3839d06860302013c0b1004e03bc03a8926804f00140138cf91431009e42d80b100e6244c48c400b837a002c32281410692025c0138c8f025600a4313853d033900a61a88613056a0b141c9839d07660302013c00501f603d40af837d11024482007c1230169002e0028141021e008a003cc8f025500162948005000606f2002c00700060014292852b0016013409f8527004e03cc007402790b6258c020400b800a001c21084eb0a221a6400580490bb5003e4b1818e8017001c002842109d614ac2928ae510b608cc86885270162018c0138dcd1896003c0c0851d1ba1001600384eb0016001457283cd034613da013c85b046602c40138c1d02ea3472013c0eb00d2029a002c0051092001a002c003000e002c86880af0a56149442d82330a4e018c013802902c2015c2db80050816142c01a802d119601f406480cb11e2063c31e8d1b113a03e2016c097016222143b4800f031e05fc0ba8305233a30743078c4505920482002c52b000e018c00590d1000602bc27585110d32176c058825103260012005c00709d6250c001800b026200b4057852b00da149442d8233000e04240b080290226149c03184eb0a1a00d40ac80390a32467401f818f135a305432d403f9bb6375c2a58d768073216c11981611dae15ec01c818f1b9a0e6c08f4039816226b4128841306a205fc4cd90ab13b500d62758505027100b6005813100da001c29580b10a4e08d4003861f0aea14944bf8ed70af602a477780b8801714ac0038063028a000c275800b0061001e0318529000e15d42bb856f000613ac095802d007200d40948053032e00fa01cc02d09d600e4879402d800e15d40018577025615bc0168197006a012c29580538162216c0dd81b90236020a025c693024a43cc0a98053058100d62bb80030aea025401a80da805b001c2ba85770256012c0168095006b038c12a8034805b001c2b785750006012c095802d010a095404689db00be060c247404b8006031a016c0070aea000c2bb812b0ade00b40518961006b017c870402d872a28b41cc839d056a45fc01640078a52149401a84eb0062001c089804b0a4e14ac3888035069e025c05880030256216c088817102ee01062cf804101a5012e29380b3000600d4003804b01a6036c29580b1024e42a4038806912c101c60df80871041001e27585290a2204ac1fa8007006216bc0c480b2800f14a4003852900061494275851107ea149c29580b102420454038810102ea05c2038c0030a4a034c29581150b3d017e293813a809713ac0a14043826e02c2020c0ef18c2031201ac12b0002026a003c001000e018c05185310a4a03b4011ccf901a9001e0458001812e001c01180350722068c02085730c46029409e8001102d01060018133000d008e0018393056a017c095800700e2008c04b81971d2a16cc30b846503fe02ea011c4e90169001e00180350ae6017c09580070c4602944c6806303aa089411c91511282119433482b52112025a003c05f000e)) (q (ReplayFast.packedGroup 4 0xbe7728000805b008c386402b80460882012c5370001007e0118344803b008c11940158d1a0002009c0230759000e00085330005003e2f986530c7d000e00085370005002629780008007008c0008013000614bc1194003800600047208013000a0024729816b18e64684880801b001a051c317868c801b000403b86910d19000e0098005001a348c7568c7300663ab463981af0012000c28c83e1002a33b486e81cb0386003a00ac0010046037481d877b0d7e0b0c365809108fe40c4847828e802700042978dc50026008c0008063001a348c0028e530d1a1a741f5818b003203f432f4013800200340098dc518e603940068d2300660024001851d23d63562009d1a10059003600280011ca6003400480630292004c34686910a2a0054720916702d6051c639862f0142199a00ac9430de9004e0008e53001a018c28c90e90026032c0e6868d18e61a4c0b580791c8201fc0974013888600143cc400d9c8a018c729800d02de011c720850f12da1cc40a481090af2007a007c12f02b900260118001001200941868063003a371429780050026071c0b282210f32005400b81c918e6394c001868d02d6146428a84430d223904015800f017e4542012c00918e6005c28e8002803b005c031800918e605b40448d230156007200bc5330001) (q (ReplayFast.packedGroup 3 0x2c01280172342001403180150d2600442808036802300bc0128017000a018c0a4801d000e00643c88d24801b008c28e8025002e0fb41b4824b0886032c008807d0662006c00685c08023005c1f68443004a00ac28c801f0021008e28a8030803f005c001817502ee390c00b800302ea008c28c851d000a009480680d7019600ac169802f0aaa007c0318e571b92356c69287910b3200cc0d785a2803f00bc0358025002e001403181270dfa1bd402a86010332007c159402380d6005c005401181a2004200ec01d00c6197c0118d14805300b4014400780c6001401280068047008c1b840018186000201bc02311a1) (ReplayFast.packedGroup 2 0x9c004800b1d2e002c149800300020abc74d802f06ca00f460a810d0a3a205c009800e8007145c1b4400180160004001817d1d2d000e00280172342005442b80368003005c0058025000600040178063000a001c0a4816913b62b0c0108035005100062db80010532016a005c017001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31342 : (runProg 6 (evenMask 217) (s31342,get4 s31342 0) p31342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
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
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h84 h91 h93 h94 h104 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s31342 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4583,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z751 71),(R (R Z5597 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1730,(R Z6666 u116 116),Z1730,Z1730⟩,⟨Z2674,(R Z7588 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4834 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,(R (R (R Z5704 u63 63) u117 117) u127 127),Z917,Z917⟩,⟨Z1925,(R Z6861 u116 116),Z1925,Z1925⟩,⟨Z3071,(R Z7834 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z389 1),Z5000,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),(R (R Z5842 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R Z7025 u116 116),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3472⟩,⟨⟨Z583,Z5305,Z583,Z583⟩,⟨(R u84 Z1431 84),Z6182,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2425 u63 63),Z7331,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4670 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z795,Z5632,Z795,Z795⟩,⟨Z1758,Z6741,Z1758,Z1758⟩,⟨(R u126 Z2816 126),(R Z7668 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z291,Z4860,Z291,Z291⟩,⟨(R u84 Z1007 84),(R Z5739 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1972 u104 104),Z6889,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 Z3303 126)⟩,⟨⟨Z457,(R Z5038 u117 117),Z457,Z457⟩,⟨(R Z1203 u20 20),(R (R Z5861 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2233 107),Z7112,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3546⟩,⟨⟨Z629,Z5356,Z629,Z629⟩,⟨(R (R (R Z1579 u27 27) u29 29) u63 63),(R Z6330 u104 104),(R (R (R Z1579 u27 27) u29 29) u63 63),(R (R (R Z1579 u27 27) u29 29) u63 63)⟩,⟨(R u108 Z2481 108),Z7398,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z4115⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4727 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z823 1),Z5655,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1808 107),(R Z6777 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2876 u127 127),(R (R Z7743 u28 28) u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4891,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5772,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u71 Z2016 71),Z6925,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3353⟩,⟨⟨Z485,Z5197,Z485,Z485⟩,⟨(R u84 Z1227 84),Z5978,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2285 108),(R Z7197 u104 104),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3651⟩,⟨⟨Z679,Z5380,Z679,Z679⟩,⟨Z1640,Z6422,Z1640,Z1640⟩,⟨(R Z2556 u117 117),(R Z7446 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4290⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4778,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z892 84),Z5687,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u108 Z1859 108),Z6822,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7798 u104 104),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4940,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1118,(R (R Z5788 u63 63) u127 127),Z1118,Z1118⟩,⟨Z2054,(R Z6980 u116 116),Z2054,Z2054⟩,Z3412⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R (R Z5267 u63 63) u127 127),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u91 Z1375 91),Z6058,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2345 u125 125),(R Z7267 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3820⟩,⟨⟨(R u7 Z714 7),Z5405,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),(R Z6538 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,(R Z7488 u116 116),Z2620,Z2620⟩,(R Z4498 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z768,Z5605,Z768,Z768⟩,⟨Z1738,(R Z6710 u116 116),Z1738,Z1738⟩,⟨Z2683,(R (R Z7592 u28 28) u104 104),Z2683,Z2683⟩⟩,⟨⟨Z262,Z4838,Z262,Z262⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5713 u117 117),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6867 u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z7852 u116 116),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5008 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),(R Z5848 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2164 108),Z7038,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3491⟩,⟨⟨(R u108 Z587 108),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1436,Z6206,Z1436,Z1436⟩,⟨Z2429,(R Z7338 u104 104),Z2429,Z2429⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4686,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z800,Z5636,Z800,Z800⟩,⟨Z1762,Z6748,Z1762,Z1762⟩,⟨Z2826,(R Z7676 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R Z295 u69 69),Z4865,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1017 84),(R (R Z5746 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1976 u104 104),Z6893,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z3315 u127 127)⟩,⟨⟨Z467,(R Z5043 u117 117),Z467,Z467⟩,⟨(R u84 Z1209 84),(R (R Z5867 u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7156 u116 116),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3610⟩,⟨⟨(R u93 Z641 93),Z5363,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u91 Z1585 91),Z6354,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2493 108),(R Z7406 u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z4207⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4738,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),(R Z5659 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,Z6786,Z1821,Z1821⟩,⟨Z2885,(R (R Z7752 u28 28) u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4897 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,Z5776,Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R Z6936 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3372⟩,⟨⟨Z489,Z5206,Z489,Z489⟩,⟨Z1288,Z5994,Z1288,Z1288⟩,⟨Z2295,(R Z7205 u28 28),Z2295,Z2295⟩,Z3691⟩,⟨⟨Z691,Z5392,Z691,Z691⟩,⟨Z1650,Z6446,Z1650,Z1650⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7451 u28 28) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4787,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z899,(R (R Z5692 u63 63) u127 127),Z899,Z899⟩,⟨Z1893,Z6832,Z1893,Z1893⟩,⟨(R u57 Z2945 57),(R Z7809 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4948 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1126 u94 94),(R (R Z5827 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),(R Z6993 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3425⟩,⟨⟨Z548,Z5275,Z548,Z548⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R Z6094 u116 116),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨(R u126 Z2380 126),(R Z7276 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3825⟩,⟨⟨(R u7 Z722 7),Z5410,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R (R Z6562 u28 28) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,Z7509,Z2655,Z2655⟩,(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4650,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z777,Z5611,Z777,Z777⟩,⟨Z1746,Z6719,Z1746,Z1746⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7605,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z269,Z4846,Z269,Z269⟩,⟨(R u84 Z950 84),Z5726,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1955,(R (R Z6876 u104 104) u116 116),Z1955,Z1955⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z436 u89 89),Z5016,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u71 Z1171 71),(R (R Z5852 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2187,(R Z7058 u28 28),Z2187,Z2187⟩,Z3503⟩,⟨⟨(R u108 Z591 108),Z5341,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u93 Z1487 93),Z6250,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u107 Z2438 107),(R Z7355 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z4058⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4698,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z806,Z5641,Z806,Z806⟩,⟨(R Z1787 u43 43),Z6757,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2849 u63 63),(R Z7707 u104 104),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z302 7),Z4881,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5750,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1986 7),Z6898,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3321⟩,⟨⟨Z473,(R Z5047 u117 117),Z473,Z473⟩,⟨Z1217,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1217,Z1217⟩,⟨(R u108 (R u107 Z2275 107) 108),Z7175,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3633⟩,⟨⟨Z653,(R Z5369 u117 117),Z653,Z653⟩,⟨Z1614,Z6374,Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z7416,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4745,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,Z5664,Z864,Z864⟩,⟨Z1828,(R Z6796 u28 28),Z1828,Z1828⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7760 u28 28) u104 104),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z329 71),Z4901,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5780,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2038,Z6953,Z2038,Z2038⟩,Z3378⟩,⟨⟨(R Z514 u27 27),Z5241,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6010 u104 104),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7238 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3752⟩,⟨⟨(R Z701 u94 94),Z5397,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1654 u94 94),Z6498,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2605,(R Z7469 u104 104),Z2605,Z2605⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4794,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z904 84),Z5696,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1902,(R Z6841 u28 28),Z1902,Z1902⟩,⟨(R u121 Z2952 121),Z7820,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4979,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z7003,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3441⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z5292,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z6126,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R u126 Z2388 126),Z7293,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3895⟩,⟨⟨(R u71 Z736 71),Z5415,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),(R Z6594 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7541 u104 104),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4662,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z783,(R (R Z5616 u63 63) u127 127),Z783,Z783⟩,⟨Z1754,(R Z6726 u104 104),Z1754,Z1754⟩,⟨(R u126 Z2809 126),(R Z7632 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z287,Z4853,Z287,Z287⟩,⟨(R u84 Z999 84),Z5732,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1960,Z6885,Z1960,Z1960⟩,(R u126 Z3207 126)⟩,⟨⟨Z446,(R (R Z5020 u63 63) u127 127),Z446,Z446⟩,⟨Z1182,(R Z5857 u117 117),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7075,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3521⟩,⟨⟨(R Z620 u29 29),Z5350,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z6306,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2463,Z7377,Z2463,Z2463⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4711 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z810,(R Z5648 u117 117),Z810,Z810⟩,⟨Z1794,Z6767,Z1794,Z1794⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7732 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4886,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1044 u29 29),(R (R Z5767 u63 63) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1993 7),(R Z6907 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3327⟩,⟨⟨Z481,(R (R (R Z5053 u63 63) u117 117) u127 127),Z481,Z481⟩,⟨Z1223,Z5962,Z1223,Z1223⟩,⟨(R u108 Z2279 108),Z7187,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3644⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5376,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6406,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),(R Z7439 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4263⟩⟩,⟨⟨⟨Z88,Z4749,Z88,Z88⟩,⟨(R Z885 u20 20),(R (R Z5671 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1837,(R Z6808 u28 28),Z1837,Z1837⟩,⟨(R Z2926 u116 116),(R (R Z7768 u28 28) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4933 u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1106,(R Z5784 u117 117),Z1106,Z1106⟩,⟨Z2047,Z6974,Z2047,Z2047⟩,Z3385⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5251,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R (R Z1339 u89 89) u94 94),Z6030,(R (R Z1339 u89 89) u94 94),(R (R Z1339 u89 89) u94 94)⟩,⟨Z2336,(R (R Z7252 u28 28) u104 104),Z2336,Z2336⟩,Z3757⟩,⟨⟨Z705,Z5401,Z705,Z705⟩,⟨Z1659,(R Z6514 u104 104),Z1659,Z1659⟩,⟨Z2611,(R Z7477 u116 116),Z2611,Z2611⟩,Z4486⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4826,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z908,Z5700,Z908,Z908⟩,⟨(R (R Z1921 u69 69) u117 117),Z6849,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7826 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4988,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),Z5838,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z7016,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3447⟩,⟨⟨Z577,(R (R Z5297 u63 63) u127 127),Z577,Z577⟩,⟨(R u91 Z1426 91),(R Z6150 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u126 Z2394 126),Z7306,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3986⟩,⟨⟨(R u71 Z745 71),Z5590,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,(R Z6634 u104 104),Z1723,Z1723⟩,⟨Z2668,(R (R Z7559 u104 104) u116 116),Z2668,Z2668⟩,Z4570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4585 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z758,Z5600,Z758,Z758⟩,⟨Z1734,(R (R Z6682 u104 104) u116 116),Z1734,Z1734⟩,⟨Z2677,(R Z7589 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4835,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z938 u20 20) u27 27),Z5705,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1928,Z6863,Z1928,Z1928⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R Z7842 u116 116),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5001 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),Z5844,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2160 u44 44) u58 58) u170 170),Z7026,(R (R (R Z2160 u44 44) u58 58) u170 170),(R (R (R Z2160 u44 44) u58 58) u170 170)⟩,Z3475⟩,⟨⟨Z584,(R (R Z5306 u63 63) u127 127),Z584,Z584⟩,⟨Z1432,Z6190,Z1432,Z1432⟩,⟨(R (R Z2426 u43 43) u63 63),Z7335,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4671 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z796,Z5633,Z796,Z796⟩,⟨Z1759,Z6742,Z1759,Z1759⟩,⟨(R u126 Z2818 126),(R Z7671 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z292,Z4862,Z292,Z292⟩,⟨(R u84 Z1008 84),Z5740,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1973 u104 104),Z6890,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u126 Z3304 126)⟩,⟨⟨Z459,Z5039,Z459,Z459⟩,⟨(R Z1205 u20 20),(R (R Z5862 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R u107 Z2241 107) u123 123),(R (R Z7132 u28 28) u104 104),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3547⟩,⟨⟨(R u93 Z631 93),Z5357,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z6342 u116 116),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u108 Z2486 108),Z7399,(R u108 Z2486 108),(R u108 Z2486 108)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4730 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z840 65),Z5656,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z6780,Z1814,Z1814⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7746 u28 28) u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4892,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,(R (R Z5773 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z6926,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3355⟩,⟨⟨Z486,Z5201,Z486,Z486⟩,⟨Z1228,Z5982,Z1228,Z1228⟩,⟨(R u108 Z2287 108),(R Z7200 u116 116),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3663⟩,⟨⟨Z680,(R (R Z5381 u63 63) u127 127),Z680,Z680⟩,⟨Z1641,Z6426,Z1641,Z1641⟩,⟨Z2560,(R Z7447 u28 28),Z2560,Z2560⟩,Z4294⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4780 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z894 84),(R Z5689 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6823,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2939 57),Z7800,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4945,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1121,(R Z5819 u117 117),Z1121,Z1121⟩,⟨Z2055,Z6981,Z2055,Z2055⟩,Z3413⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z5270,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u91 Z1384 91),(R Z6062 u28 28),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2346 u125 125),(R Z7270 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3822⟩,⟨⟨(R u7 Z716 7),Z5406,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z6542 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,(R Z7491 u28 28),Z2623,Z2623⟩,(R Z4499 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4645 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z770,Z5606,Z770,Z770⟩,⟨Z1741,Z6713,Z1741,Z1741⟩,⟨(R Z2689 u20 20),(R Z7594 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z265,Z4839,Z265,Z265⟩,⟨(R u91 (R u84 Z945 84) 91),Z5714,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6869 u104 104),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u65 Z422 65),Z5010,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2173 108),(R Z7043 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3498⟩,⟨⟨(R u108 Z588 108),Z5310,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u84 Z1437 84),(R Z6214 u104 104),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2431,Z7346,Z2431,Z2431⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4689 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z803,(R (R Z5637 u63 63) u127 127),Z803,Z803⟩,⟨Z1763,Z6749,Z1763,Z1763⟩,⟨Z2832,(R (R Z7692 u28 28) u104 104),Z2832,Z2832⟩⟩,⟨⟨(R Z296 u69 69),Z4866,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5747 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1977,Z6894,Z1977,Z1977⟩,Z3317⟩,⟨⟨Z469,Z5044,Z469,Z469⟩,⟨Z1212,(R (R Z5868 u63 63) u127 127),Z1212,Z1212⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z7158 u104 104),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3611⟩,⟨⟨(R u93 Z644 93),Z5365,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6358,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u108 Z2499 108),(R Z7409 u116 116),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4739,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z853 65),Z5660,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,(R Z6788 u104 104),Z1822,Z1822⟩,⟨Z2888,(R Z7753 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z322 71),(R Z4898 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,Z5777,Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z6940,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3373⟩,⟨⟨Z490,(R (R Z5207 u63 63) u127 127),Z490,Z490⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5998,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2310,Z7216,Z2310,Z2310⟩,Z3692⟩,⟨⟨Z693,(R Z5393 u117 117),Z693,Z693⟩,⟨Z1651,Z6450,Z1651,Z1651⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7461,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4431⟩⟩,⟨⟨⟨Z141,Z4788,Z141,Z141⟩,⟨(R u84 Z901 84),Z5693,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1894,(R Z6834 u104 104),Z1894,Z1894⟩,⟨(R u57 Z2946 57),(R (R Z7810 u104 104) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4949,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1127 u94 94),(R (R Z5831 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6995 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3427⟩,⟨⟨Z551,(R (R Z5276 u63 63) u127 127),Z551,Z551⟩,⟨(R (R u91 Z1392 91) u123 123),Z6110,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u126 Z2382 126),(R Z7284 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3854⟩,⟨⟨(R u7 Z723 7),(R (R Z5411 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R Z6566 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R (R Z7526 u28 28) u104 104),Z2658,Z2658⟩,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4651,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z778,(R Z5613 u117 117),Z778,Z778⟩,⟨Z1749,(R Z6721 u28 28),Z1749,Z1749⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7613 u104 104),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z270,(R (R Z4848 u63 63) u127 127),Z270,Z270⟩,⟨(R u91 (R u84 Z952 84) 91),Z5729,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1956,(R Z6881 u116 116),Z1956,Z1956⟩,(R u126 Z3202 126)⟩,⟨⟨Z440,(R Z5017 u117 117),Z440,Z440⟩,⟨(R u71 Z1172 71),Z5854,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z7069,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3505⟩,⟨⟨(R u108 Z592 108),Z5344,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z6286 u116 116),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u107 Z2440 107),(R Z7356 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4702,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z807,(R (R Z5642 u63 63) u127 127),Z807,Z807⟩,⟨Z1788,(R Z6759 u104 104),Z1788,Z1788⟩,⟨(R Z2850 u63 63),(R Z7713 u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4882 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5751 u63 63) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1987 7),(R Z6899 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3322⟩,⟨⟨Z476,(R (R Z5050 u63 63) u127 127),Z476,Z476⟩,⟨(R u84 Z1219 84),(R (R Z5872 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z7178 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3635⟩,⟨⟨Z654,Z5371,Z654,Z654⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6382 u104 104),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2512 57),(R Z7418 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4243⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4746,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z873,(R Z5668 u117 117),Z873,Z873⟩,⟨Z1830,Z6800,Z1830,Z1830⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4903 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5781,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2041,(R Z6961 u28 28),Z2041,Z2041⟩,Z3380⟩,⟨⟨(R Z515 u43 43),Z5245,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1328,Z6018,Z1328,Z1328⟩,⟨Z2323,Z7240,Z2323,Z2323⟩,Z3753⟩,⟨⟨(R Z702 u94 94),Z5398,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1655 u94 94),Z6502,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2607 u116 116),Z7471,(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4796,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z905 84),(R (R Z5697 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1908,(R (R Z6843 u28 28) u104 104),Z1908,Z1908⟩,⟨(R u121 Z2961 121),(R Z7821 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4981,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),Z5835,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7010,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3443⟩,⟨⟨Z573,(R Z5294 u117 117),Z573,Z573⟩,⟨(R u91 Z1423 91),(R Z6130 u28 28),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u126 Z2390 126),Z7294,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3935⟩,⟨⟨(R u71 Z739 71),(R (R Z5416 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1706,Z6602,Z1706,Z1706⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7547 u104 104),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z785,(R Z5628 u117 117),Z785,Z785⟩,⟨Z1755,(R Z6729 u116 116),Z1755,Z1755⟩,⟨(R u126 Z2812 126),Z7636,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z288,(R Z4855 u117 117),Z288,Z288⟩,⟨(R u84 Z1001 84),(R Z5734 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1968,Z6886,Z1968,Z1968⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z452,Z5034,Z452,Z452⟩,⟨Z1184,(R Z5858 u117 117),Z1184,Z1184⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z7077 u104 104),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3524⟩,⟨⟨Z621,(R (R Z5351 u63 63) u127 127),Z621,Z621⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z6310 u28 28),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z7378 u104 104),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,Z4102⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z811,(R (R (R Z5649 u63 63) u117 117) u127 127),Z811,Z811⟩,⟨Z1797,(R Z6769 u28 28),Z1797,Z1797⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7736 u28 28) u104 104),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z310 7),Z4887,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1046,Z5768,Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z6919,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3328⟩,⟨⟨Z482,Z5054,Z482,Z482⟩,⟨Z1224,Z5966,Z1224,Z1224⟩,⟨(R u108 Z2281 108),Z7189,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3645⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5377,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1637,(R Z6410 u28 28),Z1637,Z1637⟩,⟨(R u121 Z2542 121),(R Z7442 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4266⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4750 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z887 u20 20),Z5681,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z1846 108),Z6811,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2927 u104 104) u116 116),Z7769,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z334,Z4935,Z334,Z334⟩,⟨Z1108,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1108,Z1108⟩,⟨Z2048,Z6975,Z2048,Z2048⟩,Z3386⟩,⟨⟨(R u91 Z522 91),Z5256,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1340 u94 94),Z6046,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2339,(R (R Z7255 u28 28) u116 116),Z2339,Z2339⟩,Z3799⟩,⟨⟨(R u7 Z707 7),(R (R Z5402 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z6522,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2612 u116 116),(R Z7480 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4490⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4828,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z909,(R (R Z5701 u63 63) u127 127),Z909,Z909⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6851 u104 104),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7830 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4989,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R Z5839 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R Z7017 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3469⟩,⟨⟨(R u108 Z579 108),(R Z5299 u117 117),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u91 Z1427 91),(R Z6162 u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2401,Z7308,Z2401,Z2401⟩,Z3998⟩,⟨⟨(R u71 Z746 71),Z5591,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,Z6642,Z1724,Z1724⟩,⟨Z2669,(R Z7566 u116 116),Z2669,Z2669⟩,(R Z4574 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4586 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z762,Z5602,Z762,Z762⟩,⟨Z1735,(R Z6686 u104 104),Z1735,Z1735⟩,⟨Z2678,(R Z7590 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4836,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5706 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,(R Z6864 u104 104),Z1931,Z1931⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z7846 u104 104) u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z398 1),Z5006,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R (R Z5846 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z7029 u104 104) u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3488⟩,⟨⟨(R u108 Z585 108),(R Z5307 u117 117),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1433,(R Z6194 u28 28),Z1433,Z1433⟩,⟨(R (R Z2427 u43 43) u63 63),Z7336,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4679 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z797,(R Z5634 u117 117),Z797,Z797⟩,⟨Z1760,(R Z6743 u104 104),Z1760,Z1760⟩,⟨(R Z2821 u117 117),(R Z7673 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z293,Z4863,Z293,Z293⟩,⟨(R u84 Z1010 84),Z5741,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1974 u104 104),(R Z6891 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u126 Z3305 126)⟩,⟨⟨Z461,Z5040,Z461,Z461⟩,⟨(R Z1207 u20 20),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z7135 u28 28) u116 116),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3550⟩,⟨⟨Z632,Z5361,Z632,Z632⟩,⟨(R u93 Z1581 93),Z6346,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 Z2487 108),(R Z7401 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4731 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),Z5657,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z6781,Z1818,Z1818⟩,⟨Z2878,(R (R Z7749 u28 28) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4893 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,Z5774,Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z6931,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3357⟩,⟨⟨Z487,Z5202,Z487,Z487⟩,⟨Z1232,Z5986,Z1232,Z1232⟩,⟨(R u108 Z2288 108),Z7201,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3689⟩,⟨⟨Z683,Z5390,Z683,Z683⟩,⟨Z1642,(R Z6430 u104 104),Z1642,Z1642⟩,⟨Z2576,(R (R Z7448 u28 28) u104 104),Z2576,Z2576⟩,Z4307⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4782,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z895,Z5690,Z895,Z895⟩,⟨Z1871,(R Z6827 u116 116),Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R Z7801 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4946,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1123 u94 94),Z5821,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2056,(R Z6982 u28 28),Z2056,Z2056⟩,Z3422⟩,⟨⟨Z546,(R Z5273 u117 117),Z546,Z546⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z6074,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨(R Z2347 u125 125),(R Z7273 u104 104),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3823⟩,⟨⟨(R u7 Z719 7),(R (R Z5407 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),(R Z6546 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z7506,Z2632,Z2632⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4646 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z771,(R (R Z5607 u63 63) u127 127),Z771,Z771⟩,⟨Z1743,Z6715,Z1743,Z1743⟩,⟨(R Z2691 u20 20),(R (R Z7595 u28 28) u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z267,Z4842,Z267,Z267⟩,⟨(R u84 Z947 84),Z5715,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6872 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R Z3119 u116 116) u123 123)⟩,⟨⟨(R u65 Z424 65),(R (R Z5011 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),Z5850,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2175 108),(R Z7048 u104 104),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3500⟩,⟨⟨Z589,(R (R Z5311 u63 63) u127 127),Z589,Z589⟩,⟨(R u84 Z1438 84),(R Z6226 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2432 107),Z7352,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z4043⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4690 u63 63) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z804,(R Z5639 u117 117),Z804,Z804⟩,⟨Z1764,(R Z6754 u28 28),Z1764,Z1764⟩,⟨Z2838,Z7698,Z2838,Z2838⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4867 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5748 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6895,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3318⟩,⟨⟨Z470,Z5045,Z470,Z470⟩,⟨(R u84 Z1213 84),(R Z5869 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z7161 u116 116),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3613⟩,⟨⟨(R Z647 u69 69),Z5366,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z6362 u28 28),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R Z2504 u104 104),(R Z7413 u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4740,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),Z5661,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1824,(R Z6791 u116 116),Z1824,Z1824⟩,⟨Z2897,(R (R Z7754 u28 28) u104 104),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z327 71),(R Z4899 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5778 u63 63) u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2035,(R Z6941 u104 104),Z2035,Z2035⟩,Z3375⟩,⟨⟨Z491,Z5237,Z491,Z491⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6002,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7217 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3696⟩,⟨⟨Z696,Z5395,Z696,Z696⟩,⟨Z1652,(R Z6486 u116 116),Z1652,Z1652⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7463 u104 104),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4447⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4791,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z902 84),(R Z5694 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1898,(R Z6837 u116 116),Z1898,Z1898⟩,⟨(R u57 Z2947 57),(R Z7817 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4950,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1128 u94 94),(R Z5832 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2115 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3428⟩,⟨⟨Z557,Z5290,Z557,Z557⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6114,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u126 Z2384 126),(R (R Z7285 u104 104) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3866⟩,⟨⟨(R u7 Z725 7),(R Z5413 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z6574,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2660 u116 116) u123 123),(R (R Z7529 u28 28) u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,(R (R Z4550 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4654,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z779,Z5614,Z779,Z779⟩,⟨Z1750,Z6724,Z1750,Z1750⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7616 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z271,Z4849,Z271,Z271⟩,⟨(R u84 Z997 84),Z5730,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1957,(R Z6883 u116 116),Z1957,Z1957⟩,(R u126 Z3204 126)⟩,⟨⟨Z443,Z5018,Z443,Z443⟩,⟨(R u71 Z1174 71),Z5855,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7072 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3506⟩,⟨⟨Z593,Z5345,Z593,Z593⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z6294,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2451 u127 127),(R (R Z7357 u28 28) u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4705 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z808,Z5645,Z808,Z808⟩,⟨(R Z1790 u43 43),(R Z6762 u116 116),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2857,(R Z7716 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z306 7),Z4883,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1023,(R (R Z5752 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z6900,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3323⟩,⟨⟨Z477,(R Z5051 u117 117),Z477,Z477⟩,⟨(R u84 Z1220 84),Z5954,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z7181,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3641⟩,⟨⟨Z657,(R (R Z5372 u63 63) u127 127),Z657,Z657⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6394 u116 116),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2518 57),(R Z7421 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4249 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4747 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z882,Z5669,Z882,Z882⟩,⟨Z1831,(R Z6804 u116 116),Z1831,Z1831⟩,⟨Z2908,(R (R Z7762 u28 28) u104 104),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z331 71),Z4921,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1103,(R (R Z5782 u63 63) u127 127),Z1103,Z1103⟩,⟨Z2042,Z6965,Z2042,Z2042⟩,Z3382⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R Z5246 u63 63) u127 127),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R (R Z1336 u89 89) u94 94),(R Z6022 u116 116),(R (R Z1336 u89 89) u94 94),(R (R Z1336 u89 89) u94 94)⟩,⟨Z2330,Z7241,Z2330,Z2330⟩,Z3754⟩,⟨⟨(R Z703 u94 94),(R Z5399 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1656 u94 94),Z6506,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2608 u116 116),(R Z7472 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4474⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4797,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z906 84),(R Z5698 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1919 u69 69),(R Z6845 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125),(R Z7824 u104 104),(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4985,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R (R Z5836 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7011 u104 104),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3445⟩,⟨⟨Z574,Z5295,Z574,Z574⟩,⟨(R u91 Z1424 91),Z6138,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u126 Z2391 126),(R Z7297 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3947⟩,⟨⟨(R u71 Z740 71),(R (R Z5417 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,(R Z6610 u104 104),Z1712,Z1712⟩,⟨(R Z2665 u123 123),Z7549,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4666,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z788,Z5630,Z788,Z788⟩,⟨Z1756,Z6733,Z1756,Z1756⟩,⟨(R u126 Z2813 126),(R (R Z7647 u28 28) u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z289,Z4856,Z289,Z289⟩,⟨(R u84 Z1002 84),Z5736,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1969,Z6887,Z1969,Z1969⟩,(R u126 Z3301 126)⟩,⟨⟨Z453,Z5036,Z453,Z453⟩,⟨Z1191,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1191,Z1191⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z7080 u116 116),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3525⟩,⟨⟨(R Z625 u29 29),Z5352,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1553,Z6318,Z1553,Z1553⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z7381 u116 116),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,(R Z4106 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4721,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z814 1),Z5650,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1799 107),Z6772,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2874 u117 117),(R Z7741 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4888 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u93 Z1051 93),(R Z5770 u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1996 7),Z6920,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3351⟩,⟨⟨Z483,(R (R Z5056 u63 63) u127 127),Z483,Z483⟩,⟨(R u84 Z1225 84),Z5970,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2283 108),(R Z7192 u28 28),(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3647⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5378 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1638,Z6414,Z1638,Z1638⟩,⟨(R u121 Z2547 121),Z7443,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4274⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4768,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z888 u20 20),Z5685,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1848,(R Z6813 u104 104),Z1848,Z1848⟩,⟨(R Z2928 u104 104),(R Z7777 u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4936 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1112,Z5786,Z1112,Z1112⟩,⟨Z2052,Z6976,Z2052,Z2052⟩,Z3388⟩,⟨⟨(R u107 Z526 107),(R (R Z5257 u63 63) u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u91 Z1372 91),Z6050,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2342 u125 125),(R Z7256 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3800⟩,⟨⟨(R u7 Z710 7),Z5403,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z6526 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R (R Z7481 u104 104) u116 116),Z2613,Z2613⟩,Z4491⟩⟩,⟨⟨⟨Z189,Z4832,Z189,Z189⟩,⟨Z910,(R Z5702 u117 117),Z910,Z910⟩,⟨(R (R Z1923 u69 69) u117 117),Z6856,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7831,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4990 u63 63) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1145 7),Z5840,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,(R Z7020 u116 116),Z2136,Z2136⟩,Z3470⟩,⟨⟨(R u108 Z581 108),Z5301,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u91 (R u84 Z1428 84) 91),Z6166,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨Z2403,Z7321,Z2403,Z2403⟩,Z4002⟩,⟨⟨(R u71 Z748 71),(R Z5594 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1726,(R Z6646 u116 116),Z1726,Z1726⟩,⟨Z2671,(R Z7568 u28 28),Z2671,Z2671⟩,Z4577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4587 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z765,(R Z5604 u117 117),Z765,Z765⟩,⟨Z1736,(R Z6702 u116 116),Z1736,Z1736⟩,⟨Z2680,(R Z7591 u28 28),Z2680,Z2680⟩⟩,⟨⟨Z247,(R (R Z4837 u63 63) u127 127),Z247,Z247⟩,⟨(R (R Z941 u20 20) u27 27),(R (R Z5707 u63 63) u127 127),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1937,Z6866,Z1937,Z1937⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R Z7848 u104 104) u116 116),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z415 65),Z5007,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R Z5847 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z7036 u116 116),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,Z3489⟩,⟨⟨Z586,(R Z5308 u117 117),Z586,Z586⟩,⟨(R u84 Z1435 84),Z6202,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2428 107),Z7337,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4683,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z799,Z5635,Z799,Z799⟩,⟨Z1761,(R Z6746 u116 116),Z1761,Z1761⟩,⟨Z2825,Z7675,Z2825,Z2825⟩⟩,⟨⟨(R Z294 u69 69),(R Z4864 u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1013 84),(R (R Z5742 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1975,Z6892,Z1975,Z1975⟩,(R u126 Z3306 126)⟩,⟨⟨Z462,(R (R Z5041 u63 63) u127 127),Z462,Z462⟩,⟨(R Z1208 u20 20),Z5866,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z7153 u104 104),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3551⟩,⟨⟨(R u93 Z635 93),(R (R Z5362 u63 63) u127 127),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u91 Z1584 91),Z6350,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2490,Z7404,Z2490,Z2490⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),Z5658,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,(R Z6783 u28 28),Z1819,Z1819⟩,⟨Z2884,(R Z7751 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z320 71),Z4895,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,(R Z5775 u117 117),Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z6932,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3359⟩,⟨⟨Z488,(R Z5204 u117 117),Z488,Z488⟩,⟨(R u57 Z1245 57),(R Z5990 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2294 108),Z7204,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3690⟩,⟨⟨Z689,Z5391,Z689,Z689⟩,⟨Z1649,(R Z6442 u116 116),Z1649,Z1649⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7450 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4783 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z5691,Z897,Z897⟩,⟨Z1879,Z6831,Z1879,Z1879⟩,⟨(R u57 Z2941 57),(R Z7803 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4947,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1124 u94 94),(R (R Z5822 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,Z6986,Z2083,Z2083⟩,Z3424⟩,⟨⟨Z547,Z5274,Z547,Z547⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z6082 u104 104),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R u126 Z2377 126),Z7275,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3824⟩,⟨⟨(R u7 Z720 7),Z5409,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R (R Z6550 u28 28) u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,(R Z7507 u104 104),Z2651,Z2651⟩,(R (R Z4510 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4647 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z774,Z5609,Z774,Z774⟩,⟨Z1744,Z6716,Z1744,Z1744⟩,⟨Z2735,(R Z7596 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z268,Z4843,Z268,Z268⟩,⟨(R u91 (R u84 Z948 84) 91),(R (R Z5716 u63 63) u127 127),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6875 u104 104),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z428 65),Z5015,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R (R Z5851 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2177 108),(R Z7051 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3501⟩,⟨⟨(R u108 Z590 108),(R (R Z5312 u63 63) u127 127),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u84 Z1440 84),Z6230,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u107 Z2434 107),(R Z7354 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R Z4691 u63 63) u127 127),Z35,Z35⟩,⟨Z805,Z5640,Z805,Z805⟩,⟨Z1765,Z6756,Z1765,Z1765⟩,⟨(R Z2847 u63 63),Z7705,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R Z298 u69 69),Z4877,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1984 7),(R Z6896 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3319⟩,⟨⟨Z472,(R (R Z5046 u63 63) u127 127),Z472,Z472⟩,⟨(R u84 Z1215 84),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R (R Z7165 u104 104) u116 116),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3632⟩,⟨⟨Z652,Z5367,Z652,Z652⟩,⟨Z1606,Z6366,Z1606,Z1606⟩,⟨Z2507,Z7415,Z2507,Z2507⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4744,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z859 u89 89),(R (R Z5662 u63 63) u127 127),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1825,Z6794,Z1825,Z1825⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7757 u28 28) u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5779 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2036,Z6947,Z2036,Z2036⟩,Z3376⟩,⟨⟨Z492,Z5239,Z492,Z492⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6006,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7226,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3750⟩,⟨⟨(R Z699 u94 94),(R (R Z5396 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1653 u94 94),(R Z6494 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2596,(R Z7466 u116 116),Z2596,Z2596⟩,Z4463⟩⟩,⟨⟨⟨Z163,Z4793,Z163,Z163⟩,⟨(R u84 Z903 84),Z5695,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1899,(R Z6840 u28 28),Z1899,Z1899⟩,⟨(R u121 Z2951 121),(R Z7818 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4951 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,(R Z5833 u117 117),Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3430⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z5291 u63 63) u127 127),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z1421 91),Z6118,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u126 Z2386 126),(R Z7292 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3868⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R Z6582 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2661 u116 116) u123 123),Z7539,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4659 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z780,Z5615,Z780,Z780⟩,⟨Z1752,Z6725,Z1752,Z1752⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7625 u104 104) u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z272,Z4852,Z272,Z272⟩,⟨(R u84 Z998 84),(R (R Z5731 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1959,Z6884,Z1959,Z1959⟩,(R u126 Z3205 126)⟩,⟨⟨Z444,Z5019,Z444,Z444⟩,⟨(R u71 Z1175 71),(R (R Z5856 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7074,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3519⟩,⟨⟨Z599,Z5346,Z599,Z599⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6298,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2454,Z7370,Z2454,Z2454⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4707 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z809,(R (R Z5646 u63 63) u127 127),Z809,Z809⟩,⟨(R Z1791 u43 43),Z6764,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2858,(R (R Z7725 u104 104) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z308 7),Z4884,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1030,Z5766,Z1030,Z1030⟩,⟨(R u7 Z1992 7),Z6902,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3326⟩,⟨⟨Z478,(R Z5052 u117 117),Z478,Z478⟩,⟨(R u84 Z1221 84),Z5958,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z7182,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3642⟩,⟨⟨Z663,Z5375,Z663,Z663⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6398,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2535 121),Z7428,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4748,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z884,Z5670,Z884,Z884⟩,⟨Z1834,Z6805,Z1834,Z1834⟩,⟨(R (R Z2925 u104 104) u116 116),(R (R Z7766 u28 28) u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4931,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1105,(R Z5783 u117 117),Z1105,Z1105⟩,⟨Z2044,(R Z6972 u28 28),Z2044,Z2044⟩,Z3384⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z5250,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R (R Z1337 u89 89) u94 94),Z6026,(R (R Z1337 u89 89) u94 94),(R (R Z1337 u89 89) u94 94)⟩,⟨Z2332,Z7247,Z2332,Z2332⟩,Z3756⟩,⟨⟨(R Z704 u94 94),Z5400,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1658 u94 94),Z6510,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2610 u116 116),(R Z7474 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4482⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4798 u63 63) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z907,Z5699,Z907,Z907⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z6846 u28 28) u116 116),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7825 u104 104) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4986,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),(R (R Z5837 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7014 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3446⟩,⟨⟨(R u108 Z576 108),Z5296,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6142,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u126 Z2393 126),(R Z7302 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3974⟩,⟨⟨(R u71 Z742 71),Z5588,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,(R Z6622 u116 116),Z1720,Z1720⟩,⟨Z2667,(R Z7550 u116 116),Z2667,Z2667⟩,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4667,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z794,(R (R Z5631 u63 63) u127 127),Z794,Z794⟩,⟨Z1757,(R Z6738 u28 28),Z1757,Z1757⟩,⟨(R u126 Z2815 126),Z7661,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z290,(R (R Z4858 u63 63) u127 127),Z290,Z290⟩,⟨(R u84 Z1004 84),(R (R Z5737 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1971 u104 104),Z6888,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 Z3302 126)⟩,⟨⟨Z456,Z5037,Z456,Z456⟩,⟨Z1197,Z5860,Z1197,Z1197⟩,⟨(R u107 Z2230 107),(R Z7097 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3545⟩,⟨⟨(R u93 Z628 93),Z5355,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1574 u27 27) u29 29),Z6322,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z7383 u104 104),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z817 1),(R (R Z5652 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1805 107),Z6773,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7742 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4889,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u93 Z1054 93),Z5771,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1997 7),(R Z6922 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3352⟩,⟨⟨Z484,Z5195,Z484,Z484⟩,⟨(R u84 Z1226 84),Z5974,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2284 108),Z7195,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3649⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5379,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1639,Z6418,Z1639,Z1639⟩,⟨(R u121 Z2548 121),(R Z7445 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4286⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4776,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z891 84),(R (R Z5686 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u108 Z1853 108),(R Z6816 u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7780 u116 116),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4939,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,(R (R Z5787 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2053,(R Z6977 u104 104),Z2053,Z2053⟩,Z3390⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z5264 u117 117),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R u91 Z1373 91),Z6054,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2344 u125 125),Z7265,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3818⟩,⟨⟨(R u7 Z713 7),(R Z5404 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z6530,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,(R Z7482 u104 104),Z2619,Z2619⟩,Z4494⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4833,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z915,(R Z5703 u117 117),Z915,Z915⟩,⟨Z1924,(R Z6858 u104 104),Z1924,Z1924⟩,⟨(R u57 Z3020 57),(R Z7832 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,(R Z4998 u117 117),Z387,Z387⟩,⟨(R u7 Z1146 7),Z5841,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z7022 u104 104),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3471⟩,⟨⟨(R u108 Z582 108),(R (R Z5302 u63 63) u127 127),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z6178,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R Z2423 u43 43),(R Z7322 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z4006⟩,⟨⟨(R u71 Z749 71),Z5596,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,Z6650,Z1729,Z1729⟩,⟨Z2672,(R Z7578 u28 28),Z2672,Z2672⟩,Z4579⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31342 ok31342)
