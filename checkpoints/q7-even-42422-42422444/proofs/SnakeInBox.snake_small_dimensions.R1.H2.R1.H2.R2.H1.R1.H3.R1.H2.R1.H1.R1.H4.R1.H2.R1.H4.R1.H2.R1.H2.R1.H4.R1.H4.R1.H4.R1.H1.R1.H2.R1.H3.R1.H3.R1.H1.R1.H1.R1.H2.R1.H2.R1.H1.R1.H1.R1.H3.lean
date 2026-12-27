import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s39290 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94565113888779) (lf 90117) (lf 90117)) (node (lf 123705863954589) (lf 7527091331768779194412) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015575691422) (lf 1130488178260787212) (lf 105015575691422) (lf 105015575691422)) (node (lf 1859683) (lf 972865487422292000) (lf 1859683) (lf 1859683))) (node (node (lf 221195) (lf 6715389545532692463640) (lf 221195) (lf 221195)) (node (lf 100617059377319) (lf 8412670159695316156468) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081294923) (lf 1103503965234642976) (lf 50033081294923) (lf 50033081294923)) (lf 60480320978986)) (node (node (lf 14161191059) (lf 8412471988117571960860) (lf 14161191059) (lf 14161191059)) (node (lf 26391299260428) (lf 8855473083357955145782) (lf 26391299260428) (lf 26391299260428)) (node (lf 15101173905) (lf 138002266128458) (lf 15101173905) (lf 15101173905)) (lf 8121024600)) (node (node (lf 50031738724379) (lf 6715425583125804515368) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187621) (lf 9150611997831264501844) (lf 3557187621) (lf 3557187621)) (node (lf 16711884953) (lf 720652913172807692) (lf 16711884953) (lf 16711884953)) (lf 3244315))) (node (node (node (lf 1204359) (lf 954863185621057590) (lf 1204359) (lf 1204359)) (node (lf 6644129827) (lf 918828889097732140) (lf 6644129827) (lf 6644129827)) (node (lf 13624729795) (lf 1130494775867523092) (lf 13624729795) (lf 13624729795)) (node (lf 57181383442468) (lf 8781650069469870669862) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 918828891648401540) (lf 8855247886883911794712) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26940786663433) (lf 8486529193584326639668) (lf 26940786663433) (lf 26940786663433)) (node (lf 113263389532354) (lf 1130511269750145062) (lf 113263389532354) (lf 113263389532354)) (lf 7449960527)) (node (node (lf 86321931657349) (lf 8486313007608072929308) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449485359) (lf 9150566947541339553850) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 720650709317632008) (lf 14295916691) (lf 14295916691)) (lf 1941725)) (node (node (lf 981871590655615122) (lf 8486322021404397453352) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 135252682399910) (lf 9150621008329054142554) (lf 135252682399910) (lf 135252682399910)) (node (lf 9224371956933029675210) (lf 765699900402040854) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260715))) (node (node (node (lf 4630814725) (lf 119855827992666) (lf 4630814725) (lf 4630814725)) (node (lf 95119098552483) (lf 1026915280154820652) (lf 95119098552483) (lf 95119098552483)) (node (lf 15369543875) (lf 138001863180310) (lf 15369543875) (lf 15369543875)) (node (lf 495453140528414790) (lf 8191237178713918963774) (lf 495453140528414790) (lf 495453140528414790))) (node (node (lf 1302663) (lf 8265060162915189489688) (lf 1302663) (lf 1302663)) (node (lf 92919941079177) (lf 837769593363054646) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906480325) (lf 1103489672657010736) (lf 15906480325) (lf 15906480325)) (lf 7584153648)) (node (node (lf 3691192343) (lf 8412634117704157593628) (lf 3691192343) (lf 3691192343)) (node (lf 16040583343) (lf 954875278302806092) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237781) (lf 8191147077034557440008) (lf 121510599237781) (lf 121510599237781)) (lf 3252619)) (node (node (lf 121506572230805) (lf 8855392010868080934952) (lf 121506572230805) (lf 121506572230805)) (node (lf 335897) (lf 9150621013826612281444) (lf 335897) (lf 335897)) (node (lf 1826911) (lf 891809487940616214) (lf 1826911) (lf 1826911)) (lf 3260747))) (node (node (node (lf 1122439) (lf 702645111867277336) (lf 1122439) (lf 1122439)) (node (lf 6641602578041397330052) (lf 819754095341912116) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13893165251) (lf 1130511268944838682) (lf 13893165251) (lf 13893165251)) (node (lf 66527500755045) (lf 999907975907491910) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456909) (lf 8412724187497681911832) (lf 11879456909) (lf 11879456909)) (node (lf 90068884532267569981440010) (lf 8265123229802647207990) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1958095) (lf 1130534361105285182) (lf 1958095) (lf 1958095)) (lf 2023651)) (node (node (lf 48930482233353) (lf 8855464061865049227292) (lf 48930482233353) (lf 48930482233353)) (node (lf 97318390276241) (lf 9150621000632472748108) (lf 97318390276241) (lf 97318390276241)) (node (lf 5973385241) (lf 7231790286609372577804) (lf 5973385241) (lf 5973385241)) (lf 3293453)) (node (node (lf 6375596055) (lf 9150611973642008690728) (lf 6375596055) (lf 6375596055)) (node (lf 1126004372998013082) (lf 1130496974085505032) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843297) (lf 7969714100451206758426) (lf 1843297) (lf 1843297)) (lf 819738704125280280)))) (node (node (node (node (lf 548871) (lf 981883683873701940) (lf 548871) (lf 548871)) (node (lf 123705863938193) (lf 8412535047308448284716) (lf 123705863938193) (lf 123705863938193)) (node (lf 4228259873) (lf 1130496974353940492) (lf 4228259873) (lf 4228259873)) (node (lf 7181459491) (lf 1071944679627227168) (lf 7181459491) (lf 7181459491))) (node (node (lf 42333143932933) (lf 8264916047727113371672) (lf 42333143932933) (lf 42333143932933)) (node (lf 127005875298467) (lf 9150539922645040398388) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 1130494776941264932) (lf 58829979623499) (lf 58829979623499)) (lf 16175177933)) (node (node (lf 46732801122323) (lf 7527046286976412385308) (lf 46732801122323) (lf 46732801122323)) (node (lf 130303739125925) (lf 9150666024534118629430) (lf 130303739125925) (lf 130303739125925)) (node (lf 1974417) (lf 1103512765085892696) (lf 1974417) (lf 1974417)) (lf 136905708437720)) (node (node (lf 85232590957989897477251082) (lf 8264952085320225423400) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16376045732) (lf 1080980466318524500) (lf 16376045732) (lf 16376045732)) (node (lf 52232909840411) (lf 8781623033578455236620) (lf 52232909840411) (lf 52232909840411)) (lf 3244321))) (node (node (node (lf 1597587) (lf 981886982408585274) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 8486457131592242069548) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 1130512368053829652) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260036) (lf 8191327239711350259754) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 385041) (lf 7822239225953552613400) (lf 385041) (lf 385041)) (node (lf 57727112241161) (lf 1035926877456089140) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 1130525563401519142) (lf 1679437) (lf 1679437)) (lf 132507192058031)) (node (node (lf 117108257235077) (lf 7822239228152575868956) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228243495) (lf 1026922976736215098) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 74773770190856) (lf 1744981) (lf 1744981)) (lf 901182)) (node (node (lf 1286173) (lf 8486340035802906968104) (lf 1286173) (lf 1286173)) (node (lf 450613) (lf 8486529217773582450784) (lf 450613) (lf 450613)) (node (lf 9224371956382669815962) (lf 891800691847462934) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277107))) (node (node (node (lf 13221568645) (lf 1035951068658057312) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565667) (lf 8855473077860397006892) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295867589) (lf 134704670638102) (lf 14295867589) (lf 14295867589)) (node (lf 127008828350631) (lf 891817186803892286) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695903) (lf 8043735262827291246616) (lf 1695903) (lf 1695903)) (node (lf 96768366002340) (lf 8265060179407863906358) (lf 96768366002340) (lf 96768366002340)) (node (lf 121509793800333) (lf 1103500667773452336) (lf 121509793800333) (lf 121509793800333)) (lf 16175177905)) (node (node (lf 13745439023113) (lf 8265096193911231774748) (lf 13745439023113) (lf 13745439023113)) (node (lf 3288719401) (lf 8855419052257054507084) (lf 3288719401) (lf 3288719401)) (node (lf 9002984002601856041108) (lf 8191246156226359771144) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3318163)) (node (node (lf 990879889489084556) (lf 8486484150990983086120) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1531963) (lf 1080990361923174502) (lf 1531963) (lf 1531963)) (node (lf 6510338127) (lf 891817184522125334) (lf 6510338127) (lf 6510338127)) (lf 3228009))) (node (node (node (lf 79790579942186610048679940) (lf 6715371531134182948888) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 837768493851426868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630405) (lf 1130525562596212762) (lf 1630405) (lf 1630405)) (node (lf 66527500754985) (lf 8781650089261079969866) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187977) (lf 9150593950447406153752) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 8855419040162426601526) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14966972615) (lf 1103503967650562116) (lf 14966972615) (lf 14966972615)) (lf 1859795)) (node (node (lf 119307817394325) (lf 9150620974244193681436) (lf 119307817394325) (lf 119307817394325)) (node (lf 797232803100295312) (lf 8265123246295321624660) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 66526963769429) (lf 8191020978444014092300) (lf 66526963769429) (lf 66526963769429)) (lf 3260687)) (node (node (lf 14966595743) (lf 1080956277062713384) (lf 14966595743) (lf 14966595743)) (node (lf 4228341807) (lf 1130511267736879112) (lf 4228341807) (lf 4228341807)) (node (lf 6510329888) (lf 8191102054232423186464) (lf 6510329888) (lf 6510329888)) (lf 1035911486239457304)))) (node (node (node (node (lf 286739) (lf 1026919677798285323) (lf 286739) (lf 286739)) (node (lf 1008894837821472912) (lf 9150404810258172526636) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4765294659) (lf 1130514566540247052) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 7969849215037097885734) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 6715425574329711493144) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486322021408760414342) (lf 981883681927544884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291179273090748661770) (lf 1130512369127571492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906480301)) (node (node (lf 46732801187861) (lf 8486276978811053899804) (lf 46732801187861) (lf 46732801187861)) (node (lf 1062946280693907620) (lf 8043735281518988918842) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 696403) (lf 1130534363252768862) (lf 696403) (lf 696403)) (lf 2105595)) (node (node (lf 120407194837147) (lf 8855247895680004816936) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309031) (lf 8486511200076538052698) (lf 4228309031) (lf 4228309031)) (node (lf 51683154018330) (lf 7969687075554907602964) (lf 51683154018330) (lf 51683154018330)) (lf 3162407))) (node (node (node (lf 872488965) (lf 1026932871938015243) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 8265123224305089069100) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 137999044263958) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820014244) (lf 855780693203468336) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 385055) (lf 8486322012608304431128) (lf 385055) (lf 385055)) (node (lf 7046766629) (lf 1116991671688314932) (lf 7046766629) (lf 7046766629)) (node (lf 42336164282380) (lf 1130507971483648042) (lf 42336164282380) (lf 42336164282380)) (lf 131957436039342)) (node (node (lf 117110136348821) (lf 8486322014807327686684) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 8855473085556978401338) (lf 11879702695) (lf 11879702695)) (node (lf 48384216547348) (lf 8191075019440519381000) (lf 48384216547348) (lf 48384216547348)) (lf 17249018081)) (node (node (lf 18143888187405) (lf 7822338313941447966760) (lf 18143888187405) (lf 18143888187405)) (node (lf 450585) (lf 1035951066711900256) (lf 450585) (lf 450585)) (node (lf 14832853149) (lf 1071944679626637334) (lf 14832853149) (lf 14832853149)) (lf 3162439))) (node (node (node (lf 11074183301) (lf 1117018060974129252) (lf 11074183301) (lf 11074183301)) (node (lf 125905692598437) (lf 9150666019036560490540) (lf 125905692598437) (lf 125905692598437)) (node (lf 15369543813) (lf 16845176854) (lf 15369543813) (lf 15369543813)) (node (lf 135805189808295) (lf 8781623061066245931070) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1140957193) (lf 954846691000483864) (lf 1140957193) (lf 1140957193)) (node (lf 96768365985928) (lf 9150503894947532996662) (lf 96768365985928) (lf 96768365985928)) (node (lf 6375989323) (lf 1130511271360757822) (lf 6375989323) (lf 6375989323)) (lf 811059)) (node (node (lf 48930482233367) (lf 9150539909450900865052) (lf 48930482233367) (lf 48930482233367)) (node (lf 7583703085) (lf 8855446073854818779212) (lf 7583703085) (lf 7583703085)) (node (lf 6376071191) (lf 666609712141336588) (lf 6376071191) (lf 6376071191)) (lf 3227913)) (node (node (lf 2214846491) (lf 8412724196293774934056) (lf 2214846491) (lf 2214846491)) (node (lf 32439015923739) (lf 1130480481410842632) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195727) (lf 1071961172301299734) (lf 123710025195727) (lf 123710025195727)) (lf 3285391))) (node (node (node (lf 9740061028098951421958) (lf 8043537104443686584344) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 56628540153895) (lf 8265060178308352278580) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630345) (lf 1130494776672829472) (lf 1630345) (lf 1630345)) (node (lf 66528037642281) (lf 1071978764487688286) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1204243) (lf 8855473066865280729112) (lf 1204243) (lf 1204243)) (node (lf 102266259726498) (lf 1008906379203444790) (lf 102266259726498) (lf 102266259726498)) (node (lf 15101190349) (lf 1130534361507938372) (lf 15101190349) (lf 15101190349)) (lf 2007253)) (node (node (lf 972865490711117960) (lf 6715389554328785485864) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1080961229026295952) (lf 8412724220483030745172) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 15101272277) (lf 792710503452557324) (lf 15101272277) (lf 15101272277)) (lf 3195157)) (node (node (lf 999903581619609754) (lf 7527082324569524437036) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 516127) (lf 1130522262853320712) (lf 516127) (lf 516127)) (node (lf 123710025179297) (lf 792721502327144480) (lf 123710025179297) (lf 123710025179297)) (lf 85770967531548)))) (node (node (node (node (lf 1106053) (lf 1080962874132037639) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 9150422824656682041388) (lf 2885984291) (lf 2885984291)) (node (lf 6644392003) (lf 137998641578004) (lf 6644392003) (lf 6644392003)) (node (lf 57731139264581) (lf 7969885243834116915238) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 112710479093893) (lf 8264952076524132401176) (lf 112710479093893) (lf 112710479093893)) (node (lf 2751782949) (lf 8486511179185817124916) (lf 2751782949) (lf 2751782949)) (node (lf 120410416455883) (lf 1130534359360454692) (lf 120410416455883) (lf 120410416455883)) (lf 7584211051)) (node (node (lf 117108257235091) (lf 7527082315773431414812) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 9150539925943575281722) (lf 1433647) (lf 1433647)) (node (lf 745555) (lf 7969624018563054534664) (lf 745555) (lf 745555)) (lf 2105581)) (node (node (lf 102815008776339) (lf 7822239234749645635624) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307680279) (lf 1026940568922259546) (lf 34638307680279) (lf 34638307680279)) (node (lf 121510733373595) (lf 720660604922314774) (lf 121510733373595) (lf 121510733373595)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 1008922873824018516) (lf 1409392645) (lf 1409392645)) (node (lf 55528894308389) (lf 1008900881645305900) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940561512599404548) (lf 138000118136854) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029942616103) (lf 972874283515314224) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187975) (lf 7822257240352062128152) (lf 1187975) (lf 1187975)) (node (lf 57727649128457) (lf 8043618185729653817398) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906480331) (lf 1130525563669954602) (lf 15906480331) (lf 15906480331)) (lf 62129856913457)) (node (node (lf 7822230220957885309074) (lf 7527109337371195686940) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819226795) (lf 9150666026733141884986) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237843) (lf 8191102041038283653128) (lf 121510599237843) (lf 121510599237843)) (lf 3187075)) (node (node (lf 17594132365324) (lf 8265096200508301541416) (lf 17594132365324) (lf 17594132365324)) (node (lf 434201) (lf 1117015860944126048) (lf 434201) (lf 434201)) (node (lf 14832804045) (lf 91266444738582) (lf 14832804045) (lf 14832804045)) (lf 3293511))) (node (node (node (lf 73735) (lf 6198808653873847435288) (lf 73735) (lf 73735)) (node (lf 99517413499013) (lf 8043600170231632674868) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182341) (lf 1130494776270176282) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108012517094375590) (lf 8781623064364780814404) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3288473609) (lf 8486484142194890063896) (lf 3288473609) (lf 3288473609)) (node (lf 58827831877675) (lf 8486457137089800208438) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1103503967247908926) (lf 7449862223) (lf 7449862223)) (lf 2056437)) (node (node (lf 18143619751945) (lf 1008892085552283676) (lf 18143619751945) (lf 18143619751945)) (node (lf 91882494582086001678942224) (lf 8855464088253328293964) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51682952757270) (lf 6124985642184786214924) (lf 51682952757270) (lf 51682952757270)) (lf 3178765)) (node (node (lf 2080595991) (lf 9150593959243499175976) (lf 2080595991) (lf 2080595991)) (node (lf 32438948806682) (lf 1130488177992351752) (lf 32438948806682) (lf 32438948806682)) (node (lf 123160269373598) (lf 118754235842582) (lf 123160269373598) (lf 123160269373598)) (lf 3187075))) (node (node (node (lf 11342585993) (lf 756688307395821592) (lf 11342585993) (lf 11342585993)) (node (lf 88859811120685952419553286) (lf 8855355988668131672116) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564237449) (lf 1130511269347491872) (lf 14564237449) (lf 14564237449)) (lf 61030076801067)) (node (node (lf 1812127763) (lf 6641584557038233780252) (lf 1812127763) (lf 1812127763)) (node (lf 24741897609229) (lf 1026920777712959542) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843405) (lf 1130525565549002822) (lf 1843405) (lf 1843405)) (lf 16577781943)) (node (node (lf 972865490711117960) (lf 8486276985408123666472) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3959873587) (lf 9150593983432754987092) (lf 3959873587) (lf 3959873587)) (node (lf 136903762026649) (lf 7969687071156861091852) (lf 136903762026649) (lf 136903762026649)) (lf 3277079)) (node (node (lf 6509830173) (lf 8412526040109193527340) (lf 6509830173) (lf 6509830173)) (node (lf 860289795624386718) (lf 1130534357481406472) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101272225) (lf 8191210140623480274976) (lf 15101272225) (lf 15101272225)) (lf 918828887084204043))))) (node (node (node (node (node (lf 155653) (lf 1116987274648551468) (lf 155653) (lf 155653)) (node (lf 123705863954585) (lf 7822239236948668891180) (lf 123705863954585) (lf 123705863954585)) (node (lf 860289795624386718) (lf 1130491476795719692) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6913040483) (lf 8781623044573571514400) (lf 6913040483) (lf 6913040483))) (node (node (lf 352267) (lf 6862963498122637312024) (lf 352267) (lf 352267)) (node (lf 127005338443943) (lf 8486457135990288580660) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829174317131) (lf 1130525562998865952) (lf 58829174317131) (lf 58829174317131)) (lf 60480320782378)) (node (node (lf 14161240211) (lf 756690506419077148) (lf 14161240211) (lf 14161240211)) (node (lf 97318390292645) (lf 9150620988537844842550) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174915729) (lf 1130534361910591562) (lf 16174915729) (lf 16174915729)) (lf 1153058410315284696)) (node (node (lf 50031738740763) (lf 7527082322370501181480) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187605) (lf 1035944469642133588) (lf 3557187605) (lf 3557187605)) (node (lf 1117015867454554264) (lf 792710507210866700) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3277083))) (node (node (node (lf 1335431) (lf 1008906381149601846) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 9150503889449974857772) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1130496974890811412) (lf 14161600707) (lf 14161600707)) (node (lf 55531914428452) (lf 7969849217236121141290) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 918828892453732493) (lf 9150395792063801491480) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 57727649128487) (lf 1026919678201331764) (lf 57727649128487) (lf 57727649128487)) (node (lf 119860593524939) (lf 1130512369261789222) (lf 119860593524939) (lf 119860593524939)) (lf 7449960495)) (node (node (lf 99516339658901) (lf 810733701947621404) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 1008908578226700346) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 855758700152012808) (lf 14698569923) (lf 14698569923)) (lf 1153058959936815324)) (node (node (lf 981886983952629915) (lf 819747498272145448) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16510337207) (lf 1080983764853407834) (lf 16510337207) (lf 16510337207)) (node (lf 9224371956933029675162) (lf 792721498568917014) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309867))) (node (node (node (lf 9463472261) (lf 1117012562409111559) (lf 9463472261) (lf 9463472261)) (node (lf 99517145063587) (lf 8855464070661142249516) (lf 99517145063587) (lf 99517145063587)) (node (lf 117111747289283) (lf 134703462531094) (lf 117111747289283) (lf 117111747289283)) (node (lf 495453140528414758) (lf 8781532989073698357310) (lf 495453140528414758) (lf 495453140528414758))) (node (node (lf 1433735) (lf 8412634115505134338072) (lf 1433735) (lf 1433735)) (node (lf 97318121824393) (lf 9150422830154240180278) (lf 97318121824393) (lf 97318121824393)) (node (lf 13758931085) (lf 1130511270421233712) (lf 13758931085) (lf 13758931085)) (lf 16175194349)) (node (node (lf 84022336846697872777953286) (lf 8486421093999130017820) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8781505959783715651750) (lf 8855392030659290234956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307415701) (lf 792708308187611144) (lf 119311307415701) (lf 119311307415701)) (lf 3260675)) (node (node (lf 88521223348365) (lf 9150539916047970631720) (lf 88521223348365) (lf 88521223348365)) (node (lf 991273) (lf 1080989262411546724) (lf 991273) (lf 991273)) (node (lf 6510338139) (lf 96764002959382) (lf 6510338139) (lf 6510338139)) (lf 3342667))) (node (node (node (lf 1368199) (lf 8855139800492854706200) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855906) (lf 8855256909476329340980) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503777987) (lf 1130512368456482842) (lf 15503777987) (lf 15503777987)) (node (lf 57731273498665) (lf 8781650087062056714310) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187981) (lf 8486511163792654336024) (lf 1187981) (lf 1187981)) (node (lf 102816082665643) (lf 8412697182392592056374) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 1103490773510832196) (lf 13893198023) (lf 13893198023)) (lf 2023635)) (node (node (lf 5972959257) (lf 9150611967044938924060) (lf 5972959257) (lf 5972959257)) (node (lf 132503030833321) (lf 1080976068272013388) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120967257) (lf 7305577262904345001996) (lf 8120967257) (lf 8120967257)) (lf 3162383)) (node (node (lf 6375858207) (lf 1035920280386322472) (lf 6375858207) (lf 6375858207)) (node (lf 137451504222362) (lf 1130500272620437512) (lf 137451504222362) (lf 137451504222362)) (node (lf 53332690018337) (lf 792718203792261146) (lf 53332690018337) (lf 53332690018337)) (lf 981868290710913048)))) (node (node (node (node (lf 155659) (lf 1008905279020367879) (lf 155659) (lf 155659)) (node (lf 725166411895472272) (lf 8486322023603420708908) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 401441) (lf 1130500272888872972) (lf 401441) (lf 401441)) (node (lf 15504023779) (lf 7010555472807673069606) (lf 15504023779) (lf 15504023779))) (node (node (lf 42334217805837) (lf 8412490000317058220056) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005875364007) (lf 8265123228703135580212) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 1130496975964553252) (lf 58829979639883) (lf 58829979639883)) (lf 16175177901)) (node (node (lf 29139004497941) (lf 7822194192156302082076) (lf 29139004497941) (lf 29139004497941)) (node (lf 130303739125901) (lf 8043699252721969889338) (lf 130303739125901) (lf 130303739125901)) (node (lf 16175079569) (lf 1130534362850115672) (lf 16175079569) (lf 16175079569)) (lf 140754200461528)) (node (node (lf 85232590957989897410068490) (lf 8412526037910170271784) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16376045716) (lf 1117009263874359380) (lf 16376045716) (lf 16376045716)) (node (lf 50033349713947) (lf 720657306387398676) (lf 50033349713947) (lf 50033349713947)) (lf 3277089))) (node (node (node (lf 1597603) (lf 102261695397895) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 954857686116761644) (lf 15235080355) (lf 15235080355)) (node (lf 8338874188302428700867) (lf 1130514567077117972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099008066820260004) (lf 7305766433879904206896) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 647185) (lf 8043600154838469885976) (lf 647185) (lf 647185)) (node (lf 3288670245) (lf 8855473082258443518004) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 137999850209318) (lf 42336231399437) (lf 42336231399437)) (lf 131957436235982)) (node (node (lf 117110136316053) (lf 8043600157037493141532) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 8855464078357723643962) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369429) (lf 7969687068957837836296) (lf 48933972369429) (lf 48933972369429)) (lf 770110)) (node (node (lf 18143888236565) (lf 837761896781660200) (lf 18143888236565) (lf 18143888236565)) (node (lf 3691421721) (lf 1026943867457142880) (lf 3691421721) (lf 3691421721)) (node (lf 15101305051) (lf 972865486348091414) (lf 15101305051) (lf 15101305051)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 123154362876000) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436579) (lf 9150620983040286703660) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369609413) (lf 138003205521430) (lf 15369609413) (lf 15369609413)) (node (lf 135805726941383) (lf 7969903271426765963326) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695919) (lf 8265096191712208519192) (lf 1695919) (lf 1695919)) (node (lf 792726454291169416) (lf 8412634131997808754742) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854107422429315212) (lf 1130525564072607792) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17248952497)) (node (node (lf 1677910037) (lf 8412670146501176623132) (lf 1677910037) (lf 1677910037)) (node (lf 3288703017) (lf 9150566957436944203852) (lf 3288703017) (lf 3288703017)) (node (lf 9003002017000365523092) (lf 8781541966586139164680) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3350935)) (node (node (lf 990878240020267148) (lf 981877084857778216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 34638576115755) (lf 1117019159479009382) (lf 34638576115755) (lf 34638576115755)) (node (lf 778331) (lf 972881979022753814) (lf 778331) (lf 778331)) (lf 3309929))) (node (node (node (lf 9739988966106397196292) (lf 6862945483724127797272) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113757855876) (lf 9150422829054728552500) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564253893) (lf 137999044902938) (lf 14564253893) (lf 14564253893)) (node (lf 66528037642341) (lf 999917871512141912) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879587985) (lf 8486529178191163850776) (lf 11879587985) (lf 11879587985)) (node (lf 95669055742114) (lf 9150566945342316298294) (lf 95669055742114) (lf 95669055742114)) (node (lf 16040714439) (lf 1130525565414785092) (lf 16040714439) (lf 16040714439)) (lf 1126035163149254866)) (node (node (lf 119307280490633) (lf 1080949679992946716) (lf 119307280490633) (lf 119307280490633)) (node (lf 1080961229026328744) (lf 981901274113589332) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53332287332377) (lf 666609717644263436) (lf 53332287332377) (lf 53332287332377)) (lf 3293455)) (node (node (lf 12819095707) (lf 1116985074618548264) (lf 12819095707) (lf 12819095707)) (node (lf 516155) (lf 1130512367248523272) (lf 516155) (lf 516155)) (node (lf 53332622901280) (lf 7010528447911373914144) (lf 53332622901280) (lf 53332622901280)) (lf 1116976279532273688)))) (node (node (node (node (lf 548883) (lf 1035926879402246196) (lf 548883) (lf 548883)) (node (lf 1008894837687255184) (lf 7822257251347178405932) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5033730115) (lf 1130525561656688652) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 8191210143922015158310) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293082253) (lf 6862999526919656341528) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486322024707362447494) (lf 8855419039062914973748) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 99740291233317385855918090) (lf 1130514568150859812) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1080994217999302828)) (node (node (lf 83417800140907063963435012) (lf 774704904928591900) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1062946280693907596) (lf 8265096210403906191418) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 134706147213416) (lf 6107603027) (lf 6107603027)) (lf 2056429)) (node (node (lf 102814874558611) (lf 9150395800859894513704) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309015) (lf 1008926170412744794) (lf 4228309015) (lf 4228309015)) (node (lf 50033282596890) (lf 7969714097152671875092) (lf 50033282596890) (lf 50033282596890)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 112157300195339) (lf 1409359877) (lf 1409359877)) (node (lf 55528088969251) (lf 8486484153190006341676) (lf 55528088969251) (lf 55528088969251)) (node (lf 46734412128261) (lf 137999446966294) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 8781505959779352690736) (lf 1892455) (lf 1892455))) (node (node (lf 647199) (lf 819738702179123224) (lf 647199) (lf 647199)) (node (lf 57727112224777) (lf 9150666023434607001652) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167939596) (lf 1130511270018580522) (lf 5167939596) (lf 5167939596)) (lf 1080995317645164718)) (node (node (lf 117110136283269) (lf 819740901202378780) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819243183) (lf 9150620990736868098106) (lf 12819243183) (lf 12819243183)) (node (lf 396363501956268052) (lf 720650714149552136) (lf 396363501956268052) (lf 396363501956268052)) (lf 17248952545)) (node (node (lf 17594132414484) (lf 8265060171711282511912) (lf 17594132414484) (lf 17594132414484)) (node (lf 991287) (lf 8855473106447699329120) (lf 991287) (lf 991287)) (node (lf 15101305045) (lf 891803990382395414) (lf 15101305045) (lf 15101305045)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 1117019160485757030) (lf 13221666949) (lf 13221666949)) (node (lf 99517145063557) (lf 6863008549512073887796) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377247941) (lf 138004682096662) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846534) (lf 999903577860980798) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 2214731789) (lf 8855392002071987912728) (lf 2214731789) (lf 2214731789)) (node (lf 1400875) (lf 8043735279319965663286) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 1130512370872401982) (lf 7449731147) (lf 7449731147)) (lf 679987)) (node (node (lf 1677910025) (lf 981870487788011548) (lf 1677910025) (lf 1677910025)) (node (lf 62125695672337) (lf 9150593979034708475980) (lf 62125695672337) (lf 62125695672337)) (node (lf 5973270551) (lf 5682263784414951669772) (lf 5973270551) (lf 5973270551)) (lf 3260681)) (node (node (lf 2214846487) (lf 8486511172588747358248) (lf 2214846487) (lf 2214846487)) (node (lf 34088820293674) (lf 1130484879457419272) (lf 34088820293674) (lf 34088820293674)) (node (lf 123710025195679) (lf 108858631045142) (lf 123710025195679) (lf 123710025195679)) (lf 3309935))) (node (node (node (lf 10268778629) (lf 8264898033328603856920) (lf 10268778629) (lf 10268778629)) (node (lf 88858040197222780681601030) (lf 8412634130898297126964) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564253833) (lf 1130496975696117792) (lf 14564253833) (lf 14564253833)) (lf 13282196222757368004648)) (node (node (lf 1543675923) (lf 9150620972045170425880) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 8855446061760190873654) (lf 1417261) (lf 1417261)) (node (lf 1843407) (lf 1130514570432561222) (lf 1843407) (lf 1843407)) (lf 2007221)) (node (node (lf 118757994471572) (lf 7822194198753371848744) (lf 118757994471572) (lf 118757994471572)) (node (lf 1080961228892078224) (lf 8486511196778003169364) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 123709622493337) (lf 1071933684510277644) (lf 123709622493337) (lf 123709622493337)) (lf 3162391)) (node (node (lf 1318945) (lf 7822230229749414133804) (lf 1318945) (lf 1318945)) (node (lf 4228341815) (lf 1103503963624030216) (lf 4228341815) (lf 4228341815)) (node (lf 15101321377) (lf 8781442900588476366880) (lf 15101321377) (lf 15101321377)) (lf 819747500218302504)))) (node (node (node (node (lf 1204357) (lf 1080962875676033076) (lf 1204357) (lf 1204357)) (node (lf 3422855203) (lf 8265060173910305767468) (lf 3422855203) (lf 3422855203)) (node (lf 13624713411) (lf 1130488178797658132) (lf 13624713411) (lf 13624713411)) (node (lf 57731139264549) (lf 8191246172719034187814) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 112711552966797) (lf 8412526029114077249560) (lf 112711552966797) (lf 112711552966797)) (node (lf 22542605918217) (lf 1008905279691817012) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221763) (lf 1130496976098770982) (lf 120410282221763) (lf 120410282221763)) (lf 7584211047)) (node (node (lf 99516339626131) (lf 7822230220953321111580) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 8265123232001670463546) (lf 3288719403) (lf 3288719403)) (node (lf 679955) (lf 666607513118081032) (lf 679955) (lf 679955)) (lf 2105565)) (node (node (lf 120409073901723) (lf 8043600163634562908200) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307581975) (lf 9150612001129799385178) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 855768595756695574) (lf 122610245066907) (lf 122610245066907)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 1117009264881107028) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 8855446056262632734764) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940565911115702276) (lf 138000520839190) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 57731273252903) (lf 8781623053369664536624) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302673) (lf 8264979098121896673304) (lf 1302673) (lf 1302673)) (node (lf 7046766601) (lf 8264979114614571089974) (lf 7046766601) (lf 7046766601)) (node (lf 13758980237) (lf 138000118644778) (lf 13758980237) (lf 13758980237)) (lf 7584202856)) (node (node (lf 7822230218758660702340) (lf 8043618171436002656284) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452267) (lf 8265096220299510841420) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530437) (lf 747672311913824264) (lf 119311307530437) (lf 119311307530437)) (lf 3195139)) (node (node (lf 88521223397525) (lf 8412670153098246389800) (lf 88521223397525) (lf 88521223397525)) (node (lf 991285) (lf 9150666047623862812768) (lf 991285) (lf 991285)) (node (lf 14832803997) (lf 1071947978161569814) (lf 14832803997) (lf 14832803997)) (lf 3342663))) (node (node (node (lf 188423) (lf 6641530511643681980440) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 8264961099116549947444) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 1130496975293464602) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720617126) (lf 8191327255104513048646) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3288604689) (lf 981868288764755992) (lf 3288604689) (lf 3288604689)) (node (lf 90067113590792198824411146) (lf 954863183674900534) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695947) (lf 1130525565012131902) (lf 1695947) (lf 1695947)) (lf 2007267)) (node (node (lf 2214797333) (lf 9150593952646429409308) (lf 2214797333) (lf 2214797333)) (node (lf 97318524526761) (lf 9150611993433217990732) (lf 97318524526761) (lf 97318524526761)) (node (lf 1777753) (lf 6272559594774731063308) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 4228112411) (lf 8486529186987256873000) (lf 4228112411) (lf 4228112411)) (node (lf 105015911211163) (lf 1130491476527284232) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926708908190) (lf 1071975465952673814) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3219847))) (node (node (node (lf 11342651529) (lf 8855193843688383250456) (lf 11342651529) (lf 11342651529)) (node (lf 88859811120685952352403462) (lf 9150503893848021368884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1777801) (lf 1130512368859136032) (lf 1777801) (lf 1777801)) (lf 61030076604459)) (node (node (lf 3422773267) (lf 6715371533333206204444) (lf 3422773267) (lf 3422773267)) (node (lf 26391299309604) (lf 8855464076158700388406) (lf 26391299309604) (lf 26391299309604)) (node (lf 1974477) (lf 138001997692998) (lf 1974477) (lf 1974477)) (lf 136356019617974)) (node (node (lf 1269787) (lf 774711501998358568) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 8486529211176512684116) (lf 3959840787) (lf 3959840787)) (node (lf 16711950553) (lf 6051252709085342334988) (lf 16711950553) (lf 16711950553)) (lf 3293463)) (node (node (lf 6509830169) (lf 8486313016404165951532) (lf 6509830169) (lf 6509830169)) (node (lf 105015844192430) (lf 1103463281961631756) (lf 105015844192430) (lf 105015844192430)) (node (lf 141302345441441) (lf 855771897110446112) (lf 141302345441441) (lf 141302345441441)) (lf 1008900883591462956))))) (node (node (node (node (node (lf 286725) (lf 819754097288069172) (lf 286725) (lf 286725)) (node (lf 88521223381137) (lf 8043600165833586163756) (lf 88521223381137) (lf 88521223381137)) (node (lf 516145) (lf 1130493675819008012) (lf 516145) (lf 516145)) (node (lf 7181475939) (lf 999887085186564128) (lf 7181475939) (lf 7181475939))) (node (node (lf 614411) (lf 7527046284777389129752) (lf 614411) (lf 614411)) (node (lf 127005875314855) (lf 954862084163272756) (lf 127005875314855) (lf 127005875314855)) (node (lf 50032947060803) (lf 137999447556128) (lf 50032947060803) (lf 50032947060803)) (lf 58830449360938)) (node (node (lf 115459056894099) (lf 9150341751067296202780) (lf 115459056894099) (lf 115459056894099)) (node (lf 97318390292621) (lf 1080963973644107830) (lf 97318390292621) (lf 97318390292621)) (node (lf 1974497) (lf 1103503968992739416) (lf 1974497) (lf 1974497)) (lf 140754200477940)) (node (node (lf 85231410240267290920763402) (lf 7822230227550390878248) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3557072917) (lf 8855473099850629562452) (lf 3557072917) (lf 3557072917)) (node (lf 1794139) (lf 8781442889593360089100) (lf 1794139) (lf 1794139)) (lf 3178785))) (node (node (node (lf 1597575) (lf 1035927978913873974) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 8265096202707324796972) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 1130500273425743892) (lf 15235342531) (lf 15235342531)) (node (lf 57181383196708) (lf 8191210146121038413866) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 918828892453707908) (lf 6863008534118911098904) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 2751782921) (lf 8855464075059188760628) (lf 2751782921) (lf 2751782921)) (node (lf 119860459299010) (lf 1130514568285077542) (lf 119860459299010) (lf 119860459299010)) (lf 110620845065368920025317422)) (node (node (lf 117108525703317) (lf 9150395794262824747036) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 9150593969139103825978) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 972852292208476168) (lf 14698569875) (lf 14698569875)) (lf 7449862207)) (node (node (lf 981886983818403986) (lf 8855256902879259574312) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16510279846) (lf 1117012562409242714) (lf 16510279846) (lf 16510279846)) (node (lf 9224371956933029609626) (lf 855771894291628054) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326251))) (node (node (node (lf 10000343173) (lf 1117012563415990362) (lf 10000343173) (lf 10000343173)) (node (lf 125905424130211) (lf 9150611975841031946284) (lf 125905424130211) (lf 125905424130211)) (node (lf 125907840311491) (lf 138001997414422) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526599) (lf 7969885257028256448574) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695879) (lf 8855355973274968883224) (lf 1695879) (lf 1695879)) (node (lf 97318121808009) (lf 7822338321638029361206) (lf 97318121808009) (lf 97318121808009)) (node (lf 14832738445) (lf 1130512369932877872) (lf 14832738445) (lf 14832738445)) (lf 17248952559)) (node (node (lf 1253401) (lf 918820093004709916) (lf 1253401) (lf 1253401)) (node (lf 1450033) (lf 9150539935839179931724) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 8781442887394336833544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3285391)) (node (node (lf 121506572181645) (lf 8265123222106065813544) (lf 121506572181645) (lf 121506572181645)) (node (lf 991257) (lf 1117018059967381604) (lf 991257) (lf 991257)) (node (lf 6510338139) (lf 1071953475719790614) (lf 6510338139) (lf 6510338139)) (lf 3318163))) (node (node (node (lf 1630343) (lf 9150287705672744402968) (lf 1630343) (lf 1630343)) (node (lf 8412490009117514285188) (lf 9150404814656219037748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503843527) (lf 1130514567479771162) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642343) (lf 8191327257303536304202) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805715081) (lf 1008889886529028120) (lf 10805715081) (lf 10805715081)) (node (lf 102815948431523) (lf 8486484158687564480566) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 1130514570298343492) (lf 14966972619) (lf 14966972619)) (lf 2056419)) (node (node (lf 5972893705) (lf 1035913683316555804) (lf 5972893705) (lf 5972893705)) (node (lf 132503030833297) (lf 1117004865827848268) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288921) (lf 7453151215494289850380) (lf 6510288921) (lf 6510288921)) (lf 3211535)) (node (node (lf 10805829787) (lf 8855473075661373751336) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 1130507969201946632) (lf 1564735) (lf 1564735)) (node (lf 6510329944) (lf 8191327230915257237530) (lf 6510329944) (lf 6510329944)) (lf 1008889888475185176)))) (node (node (node (node (lf 286731) (lf 1008905281637974068) (lf 286731) (lf 286731)) (node (lf 1008894837821505688) (lf 819749697295401004) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4161142816) (lf 1130507969470382092) (lf 4161142816) (lf 4161142816)) (node (lf 15369789635) (lf 792724800862027814) (lf 15369789635) (lf 15369789635))) (node (node (lf 80999653353768227677749252) (lf 8855211858086892765208) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6715398561535624495238) (lf 8412697181293080428596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 58829979607107) (lf 1130500274499485732) (lf 58829979607107) (lf 58829979607107)) (lf 15906676941)) (node (node (lf 46731190542357) (lf 8043555121041219354652) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390243469) (lf 918836585679126586) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069697327248) (lf 138003608305758) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 2056411)) (node (node (lf 87421711769747) (lf 8486313014205142695976) (lf 87421711769747) (lf 87421711769747)) (node (lf 134152566636692) (lf 9150666041026793046100) (lf 134152566636692) (lf 134152566636692)) (node (lf 51683154083914) (lf 972858889278242836) (lf 51683154083914) (lf 51683154083914)) (lf 3195173))) (node (node (node (lf 873787397950718084) (lf 102263641948218) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235113123) (lf 8855392013067104190508) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 1130525562193559572) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 7969849220534656024624) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 385035) (lf 8264961083723387158552) (lf 385035) (lf 385035)) (node (lf 26940786647049) (lf 9150620987438333214772) (lf 26940786647049) (lf 26940786647049)) (node (lf 5167988804) (lf 1130534359494672422) (lf 5167988804) (lf 5167988804)) (lf 131957436235950)) (node (node (lf 99516339626117) (lf 8264961085922410414108) (lf 99516339626117) (lf 99516339626117)) (node (lf 7449600047) (lf 9150611983537613340730) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 7010483398720960593928) (lf 46734814781461) (lf 46734814781461)) (lf 7382745150)) (node (node (lf 18143888236557) (lf 8855274917277769089064) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120623157) (lf 8855464099248444571744) (lf 8120623157) (lf 8120623157)) (node (lf 14832853205) (lf 999887084514967574) (lf 14832853205) (lf 14832853205)) (lf 3178821))) (node (node (node (lf 11074117765) (lf 1117015861950873696) (lf 11074117765) (lf 11074117765)) (node (lf 99517413531813) (lf 1080958476085968940) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369674949) (lf 134705073340438) (lf 15369674949) (lf 15369674949)) (node (lf 135805726941351) (lf 8191327250706466537534) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 927837191354318982) (lf 8412670144302153367576) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 92919873962120) (lf 8486421108292781178934) (lf 92919873962120) (lf 92919873962120)) (node (lf 1695823) (lf 138000521297968) (lf 1695823) (lf 1695823)) (lf 1153054011731837104)) (node (node (lf 18143619768329) (lf 8486457122796149047324) (lf 18143619768329) (lf 18143619768329)) (node (lf 26941055115281) (lf 8412724216084984234060) (lf 26941055115281) (lf 26941055115281)) (node (lf 9003002018649834291348) (lf 8191327221019652587528) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3178761)) (node (node (lf 990879889489035404) (lf 8855419032465845207080) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 34638576115739) (lf 9150666050922397696102) (lf 34638576115739) (lf 34638576115739)) (node (lf 6376087631) (lf 999903577189629974) (lf 6376087631) (lf 6376087631)) (lf 3342697))) (node (node (node (lf 9740061023700435124228) (lf 7527028270378879615000) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1368103) (lf 7822338320538517733428) (lf 1368103) (lf 1368103)) (node (lf 13356277897) (lf 1130534358689366042) (lf 13356277897) (lf 13356277897)) (node (lf 62129454227497) (lf 8781650096957661364312) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1319057) (lf 8855464059666025971736) (lf 1319057) (lf 1319057)) (node (lf 102266259734699) (lf 8412724203990356328502) (lf 102266259734699) (lf 102266259734699)) (node (lf 16040845519) (lf 134703328591940) (lf 16040845519) (lf 16040845519)) (lf 2040053)) (node (node (lf 119307817394313) (lf 1116978477548781596) (lf 119307817394313) (lf 119307817394313)) (node (lf 8855234388183685070992) (lf 8855419056655101018196) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526426865689) (lf 8781316788803793485836) (lf 66526426865689) (lf 66526426865689)) (lf 3326223)) (node (node (lf 14966579355) (lf 9150666016837537234984) (lf 14966579355) (lf 14966579355)) (node (lf 4228309039) (lf 1130514566271811592) (lf 4228309039) (lf 4228309039)) (node (lf 6510280736) (lf 7969786161343779700768) (lf 6510280736) (lf 6510280736)) (lf 810733703893778460)))) (node (node (node (node (lf 548899) (lf 98965107064884) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 8043618180232095678508) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 137998105378828) (lf 5033746499) (lf 5033746499)) (node (lf 1035953273856082082) (lf 855775195645329446) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 112710479126669) (lf 7527082313574408159256) (lf 112710479126669) (lf 112710479126669)) (node (lf 8486322024707295297670) (lf 9150566944242804670516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 1130525563267301412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1957999)) (node (node (lf 86321931657363) (lf 9150359765465805717532) (lf 86321931657363) (lf 86321931657363)) (node (lf 1062944631225090188) (lf 8412670162993851039802) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933443) (lf 138004682096744) (lf 5704933443) (lf 5704933443)) (lf 2056413)) (node (node (lf 120407060603027) (lf 6863008542915004121128) (lf 120407060603027) (lf 120407060603027)) (node (lf 3691307031) (lf 8855446081551400173658) (lf 3691307031) (lf 3691307031)) (node (lf 423388398255423514) (lf 8191246162823429537812) (lf 423388398255423514) (lf 423388398255423514)) (lf 3227943))) (node (node (node (lf 2483101701) (lf 1080976068271767563) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275619) (lf 981879283881033772) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042021381) (lf 137999715434518) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273482279) (lf 7969885249331675054128) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 647215) (lf 8855256894083166552088) (lf 647215) (lf 647215)) (node (lf 3288670217) (lf 7527109351664846848054) (lf 3288670217) (lf 3288670217)) (node (lf 13758980293) (lf 1130512369530224682) (lf 13758980293) (lf 13758980293)) (lf 131407076245678)) (node (node (lf 6641530511650192507012) (lf 8855256896282189807644) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 1080966172667363386) (lf 16040468655) (lf 16040468655)) (node (lf 46734747664404) (lf 6494001586253917896712) (lf 46734747664404) (lf 46734747664404)) (lf 141303889133792)) (node (node (lf 17594132414476) (lf 8855355982071061905448) (lf 17594132414476) (lf 17594132414476)) (node (lf 8120623145) (lf 9150621011627589025888) (lf 8120623145) (lf 8120623145)) (node (lf 15101305037) (lf 972868784883023894) (lf 15101305037) (lf 15101305037)) (lf 3227975))) (node (node (node (lf 13221798021) (lf 136348502524010) (lf 13221798021) (lf 13221798021)) (node (lf 125906229469349) (lf 7527091336166825705524) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747289221) (lf 1130491477735243802) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846502) (lf 8781650082664010203198) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288473613) (lf 9150539907251877609496) (lf 3288473613) (lf 3288473613)) (node (lf 32438747504683) (lf 8265096208204882935862) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 1130514569895690302) (lf 6375989319) (lf 6375989319)) (lf 6577340466)) (node (node (lf 48929945346057) (lf 9150566931048665137180) (lf 48929945346057) (lf 48929945346057)) (node (lf 7583703081) (lf 8486529206778466173004) (lf 7583703081) (lf 7583703081)) (node (lf 6375923735) (lf 5903624713299868942348) (lf 6375923735) (lf 6375923735)) (lf 3293449)) (node (node (lf 4228128799) (lf 1008898682622050344) (lf 4228128799) (lf 4228128799)) (node (lf 34088820293658) (lf 134699301388296) (lf 34088820293658) (lf 34088820293658)) (node (lf 123160269373646) (lf 1071965570347876374) (lf 123160269373646) (lf 123160269373646)) (lf 3342703))) (node (node (node (lf 11342520453) (lf 8412471985918548705304) (lf 11342520453) (lf 11342520453)) (node (lf 88859811084653856798556166) (lf 8486421107193269551156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1777861) (lf 1130500274231050272) (lf 1777861) (lf 1777861)) (lf 13282196226605860044840)) (node (node (lf 1812111379) (lf 1116976278525526040) (lf 1812111379) (lf 1812111379)) (node (lf 26941055131685) (lf 9150593966940080570422) (lf 26941055131685) (lf 26941055131685)) (node (lf 1974479) (lf 1103500669249847366) (lf 1974479) (lf 1974479)) (lf 16712130791)) (node (node (lf 118757524668552) (lf 8043555127638289121320) (lf 118757524668552) (lf 118757524668552)) (node (lf 3691421747) (lf 1008922871877861460) (lf 3691421747) (lf 3691421747)) (node (lf 16711885013) (lf 6272586616372495335436) (lf 16711885013) (lf 16711885013)) (lf 3211543)) (node (node (lf 2214830105) (lf 8043591158634331406380) (lf 2214830105) (lf 2214830105)) (node (lf 105015911309487) (lf 1130525561388253192) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345490593) (lf 7305766425083811184672) (lf 141302345490593) (lf 141302345490593)) (lf 1008898684568207400)))) (node (node (node (node (lf 1335429) (lf 1080962874132037643) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 8412634126500250615852) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 1130491477332590612) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 8191327237512327004198) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 774704907479523460) (lf 8486313005409049673752) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 57727112241189) (lf 8855446060660679245876) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416439491) (lf 1130500274633703462) (lf 120410416439491) (lf 120410416439491)) (lf 7449960551)) (node (node (lf 117108525670547) (lf 8264952078723155656732) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 8486484160886587736122) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 5903624711100845686792) (lf 14698586323) (lf 14698586323)) (lf 2007277)) (node (node (lf 120409073868947) (lf 8264961092519480180776) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802505322663) (lf 1035947768177016922) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245001371) (lf 1071941381091704854) (lf 122610245001371) (lf 122610245001371)) (lf 3195179))) (node (node (node (lf 2483200005) (lf 1008926172358901850) (lf 2483200005) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 9150593961442522431532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758931139) (lf 138001460477974) (lf 13758931139) (lf 13758931139)) (node (lf 61029808365607) (lf 8781650074967428808752) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1433745) (lf 9150422813661565763608) (lf 1433745) (lf 1433745)) (node (lf 3837138962656239321096) (lf 8412553067204515938358) (lf 3837138962656239321096) (lf 3837138962656239321096)) (node (lf 112713566560397) (lf 1130534359763107882) (lf 112713566560397) (lf 112713566560397)) (lf 62129789796400)) (node (node (lf 7822230220957683957892) (lf 837755299711893532) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 8412670172889455689804) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530389) (lf 8781397851398063046664) (lf 119311307530389) (lf 119311307530389)) (lf 3219847)) (node (node (lf 88521223397517) (lf 8486457129393218813992) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120606761) (lf 1035953265735155812) (lf 8120606761) (lf 8120606761)) (node (lf 14832738461) (lf 855777391849848854) (lf 14832738461) (lf 14832738461)) (lf 3195211))) (node (node (node (lf 319495) (lf 8412417942723020161048) (lf 319495) (lf 319495)) (node (lf 125905692565637) (lf 8412535051706494795828) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 1130500273828397082) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 972886378143219782) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9731940489) (lf 8855419023669752184856) (lf 9731940489) (lf 9731940489)) (node (lf 90068884478223274941366282) (lf 8855392018564662329398) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695943) (lf 138001460822078) (lf 1695943) (lf 1695943)) (lf 2007251)) (node (node (lf 1677893641) (lf 8486529180390187106332) (lf 1677893641) (lf 1677893641)) (node (lf 132503030849709) (lf 1035940071595622476) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288981) (lf 6493920523659648335884) (lf 6510288981) (lf 6510288981)) (lf 3244301)) (node (node (lf 6375596059) (lf 1026913081131565096) (lf 6375596059) (lf 6375596059)) (node (lf 137451705688234) (lf 1130493675550572552) (lf 137451705688234) (lf 137451705688234)) (node (lf 123160269275294) (lf 1071978764487606294) (lf 123160269275294) (lf 123160269275294)) (lf 756688309341978648))) (node (node (node (lf 6198790635083801870468) (lf 9150341748868272947224) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100616656707747) (lf 8043735278220454035508) (lf 100616656707747) (lf 100616656707747)) (node (lf 118760544960648) (lf 1130514567882424352) (lf 118760544960648) (lf 118760544960648)) (lf 58830516477995)) (node (node (lf 5570256915) (lf 6862945485923151052828) (lf 5570256915) (lf 5570256915)) (node (lf 26391299309580) (lf 9150611981338590085174) (lf 26391299309580) (lf 26391299309580)) (node (lf 1679505) (lf 1130534361642156102) (lf 1679505) (lf 1679505)) (lf 2039929)) (node (node (lf 32437539397651) (lf 8855211866882985787432) (lf 32437539397651) (lf 32437539397651)) (node (lf 92484965266054652776169490) (lf 1026937270387376212) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15101272217) (lf 7969714092754625363980) (lf 15101272217) (lf 15101272217)) (lf 3162395)) (node (node (lf 87046200935750735069642768) (lf 810742498040643628) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015844192414) (lf 1130484879725854732) (lf 105015844192414) (lf 105015844192414)) (node (lf 17248821409) (lf 891800694129475616) (lf 17248821409) (lf 17248821409)) (lf 1026915279751708683))))) (node (node (node (node (node (lf 548869) (lf 918833289090400308) (lf 548869) (lf 548869)) (node (lf 123705863938201) (lf 8264961094718503436332) (lf 123705863938201) (lf 123705863938201)) (node (lf 516129) (lf 1130494775330652172) (lf 516129) (lf 516129)) (node (lf 7181492323) (lf 8781650066171335786528) (lf 7181492323) (lf 7181492323))) (node (node (lf 1155085) (lf 8043555118842196099096) (lf 1155085) (lf 1155085)) (node (lf 100617059360931) (lf 8855392017465150701620) (lf 100617059360931) (lf 100617059360931)) (node (lf 58829040083011) (lf 1130534359092019232) (lf 58829040083011) (lf 58829040083011)) (lf 16175177957)) (node (node (lf 1220629) (lf 6641602571436743295004) (lf 1220629) (lf 1220629)) (node (lf 95119232770189) (lf 1116992771199942710) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843345) (lf 134704670769240) (lf 1843345) (lf 1843345)) (lf 1153058410315284696)) (node (node (lf 85232590831888008332066826) (lf 8043591156435308150824) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 29140413874196) (lf 9150621005030519259220) (lf 29140413874196) (lf 29140413874196)) (node (lf 52232909905947) (lf 8191327223218675843084) (lf 52232909905947) (lf 52232909905947)) (lf 3211553))) (node (node (node (lf 1335443) (lf 1116992772206690358) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 8412670155297269645356) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 1130507970007253012) (lf 14161633475) (lf 14161633475)) (node (lf 130307497435301) (lf 8781505956480817807402) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 253969) (lf 7527091320773662916632) (lf 253969) (lf 253969)) (node (lf 7046766631) (lf 9150611980239078457396) (lf 7046766631) (lf 7046766631)) (node (lf 119860593516738) (lf 1103500667102363686) (lf 119860593516738) (lf 119860593516738)) (lf 132507192058063)) (node (node (lf 99516071190661) (lf 6863008536317934354460) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449468971) (lf 8486529196882861523002) (lf 7449468971) (lf 7449468971)) (node (lf 981901281160872082) (lf 999873890375352328) (lf 981901281160872082) (lf 981901281160872082)) (lf 901214)) (node (node (lf 981886983952621714) (lf 9150404808059149271080) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 135252682399910) (lf 9150666044325327929434) (lf 135252682399910) (lf 135252682399910)) (node (lf 9224362949183415074970) (lf 882793492458504214) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178801))) (node (node (node (lf 11074084997) (lf 1117012562409111563) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499043) (lf 1035922479409578028) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182403) (lf 138002265882646) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526567) (lf 8191246185913173721150) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433759) (lf 9150503878454858579992) (lf 1433759) (lf 1433759)) (node (lf 792726454291169416) (lf 8043699250522946633782) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15906480269) (lf 1130514568956166192) (lf 15906480269) (lf 15906480269)) (lf 16175194289)) (node (node (lf 18143619768341) (lf 9150503880653881835548) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695688749) (lf 8265123241897275113548) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002018649834406036) (lf 7969849198544423469064) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293443)) (node (node (lf 990879889489084564) (lf 8412697174696010661928) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8120508441) (lf 9150666049822886068324) (lf 8120508441) (lf 8120508441)) (node (lf 794719) (lf 882809985133166614) (lf 794719) (lf 794719)) (lf 3211625))) (node (node (node (lf 1122313) (lf 6641584554839210524696) (lf 1122313) (lf 1122313)) (node (lf 8412526037914533249156) (lf 8043618184630142189620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035941177349128326) (lf 1130522264061280282) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454243881) (lf 8781623067663315697738) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11879456905) (lf 8855446045267516456984) (lf 11879456905) (lf 11879456905)) (node (lf 102816082649251) (lf 981884781439172662) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 1103500669115629636) (lf 16040714443) (lf 16040714443)) (lf 2056403)) (node (node (lf 88520954912905) (lf 8855473069064303984668) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030800529) (lf 9150666036628746534988) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120901657) (lf 7969660049559096819724) (lf 8120901657) (lf 8120901657)) (lf 3244303)) (node (node (lf 12819112095) (lf 9150620980841263448104) (lf 12819112095) (lf 12819112095)) (node (lf 4228341815) (lf 1103489669972656136) (lf 4228341815) (lf 4228341815)) (node (lf 53332622901280) (lf 7010510433512864399392) (lf 53332622901280) (lf 53332622901280)) (lf 1026904286984699928)))) (node (node (node (node (lf 548875) (lf 1026919680147488820) (lf 548875) (lf 548875)) (node (lf 1008894837821505680) (lf 8855256905078282829868) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1597507) (lf 1130512367516958732) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 8781442903887011250214) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000833945388945089052676) (lf 9150359763266782461976) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8486285992611741450374) (lf 8486484157588052852788) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99739700883462732043010058) (lf 1130507971080994852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906676909)) (node (node (lf 46732801155093) (lf 8412490002516081475612) (lf 46732801155093) (lf 46732801155093)) (node (lf 792728653582860428) (lf 9150503897146556252218) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 1103512765488545886) (lf 1728595) (lf 1728595)) (lf 2056379)) (node (node (lf 102815008792731) (lf 810740299017388072) (lf 102815008792731) (lf 102815008792731)) (node (lf 1499191) (lf 8412724223781565628506) (lf 1499191) (lf 1499191)) (node (lf 51683154083866) (lf 999880487445118996) (lf 51683154083866) (lf 51683154083866)) (lf 3227941))) (node (node (node (lf 1089541) (lf 1008918475777507404) (lf 1089541) (lf 1089541)) (node (lf 1017906985415508131) (lf 9150539918246993887276) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 46734412128323) (lf 1130534358286712852) (lf 46734412128323) (lf 46734412128323)) (node (lf 9003074083391570215076) (lf 8191210149419573297200) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647179) (lf 8412535036313332006936) (lf 647179) (lf 647179)) (node (lf 2751766537) (lf 1080962874132480052) (lf 2751766537) (lf 2751766537)) (node (lf 5167988748) (lf 1130500274902138922) (lf 5167988748) (lf 5167988748)) (lf 1080995317645164718)) (node (node (lf 117108525670533) (lf 8412535038512355262492) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879702699) (lf 1035930175990972474) (lf 11879702699) (lf 11879702699)) (node (lf 48384216547396) (lf 7969714090555602108424) (lf 48384216547396) (lf 48384216547396)) (lf 17249018097)) (node (node (lf 15944730714125) (lf 9150422822457658785832) (lf 15944730714125) (lf 15944730714125)) (node (lf 450601) (lf 9150612004428334268512) (lf 450601) (lf 450601)) (node (lf 14832853197) (lf 87967909806102) (lf 14832853197) (lf 14832853197)) (lf 3195205))) (node (node (node (lf 13221601413) (lf 1080989262411497483) (lf 13221601413) (lf 13221601413)) (node (lf 95119098552453) (lf 1116987273641803820) (lf 95119098552453) (lf 95119098552453)) (node (lf 14295801989) (lf 138003608223766) (lf 14295801989) (lf 14295801989)) (node (lf 131407143297191) (lf 972881980096708670) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187857) (lf 8486457120597125791768) (lf 1187857) (lf 1187857)) (node (lf 96768366002312) (lf 918834386655871030) (lf 96768366002312) (lf 96768366002312)) (node (lf 5302214727) (lf 1130534360165761072) (lf 5302214727) (lf 5302214727)) (lf 811091)) (node (node (lf 2214797335) (lf 954848890023739420) (lf 2214797335) (lf 2214797335)) (node (lf 62125695672361) (lf 1008918473831350348) (lf 62125695672361) (lf 62125695672361)) (node (lf 6376071239) (lf 8781623031379431981064) (lf 6376071239) (lf 6376071239)) (lf 3211529)) (node (node (lf 1302559) (lf 9150566937645734903848) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 1117024657037197418) (lf 34638576050203) (lf 34638576050203)) (node (lf 778319) (lf 104460584468502) (lf 778319) (lf 778319)) (lf 3211631))) (node (node (node (lf 9740061028098481635332) (lf 7822176175558769311768) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 30239321546787) (lf 8043699249423435006004) (lf 30239321546787) (lf 30239321546787)) (node (lf 1777863) (lf 1130493677161185312) (lf 1777863) (lf 1777863)) (node (lf 66527500738601) (lf 1071975465952804952) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1450129) (lf 9150611964845915668504) (lf 1450129) (lf 1450129)) (node (lf 102266125508770) (lf 8486511180285328752694) (lf 102266125508770) (lf 102266125508770)) (node (lf 1695949) (lf 1103512763743715396) (lf 1695949) (lf 1695949)) (lf 2007269)) (node (node (lf 87971199090824) (lf 9150666010240467468316) (lf 87971199090824) (lf 87971199090824)) (node (lf 1080961229026328720) (lf 9150566961834990714964) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769369) (lf 720652908340887564) (lf 66526963769369) (lf 66526963769369)) (lf 3178773)) (node (node (lf 14966841503) (lf 6715425585324827770924) (lf 14966841503) (lf 14966841503)) (node (lf 516151) (lf 1103500665089097736) (lf 516151) (lf 516151)) (node (lf 15101321433) (lf 8191147090228696973344) (lf 15101321433) (lf 15101321433)) (lf 819740903148535836)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98963160465419) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 837764095804915756) (lf 2617548835) (lf 2617548835)) (node (lf 5570650179) (lf 1130534357749841932) (lf 5570650179) (lf 5570650179)) (node (lf 1876069) (lf 8781505954281794551846) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049477) (lf 7822230218754297856024) (lf 95118293049477) (lf 95118293049477)) (node (lf 1384489) (lf 8412724202890844700724) (lf 1384489) (lf 1384489)) (node (lf 113813212455107) (lf 137999715991588) (lf 113813212455107) (lf 113813212455107)) (lf 62129856929895)) (node (node (lf 99516071190675) (lf 6715425576528734748700) (lf 99516071190675) (lf 99516071190675)) (node (lf 1062946280693858444) (lf 8855392020763685584954) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704933395) (lf 5460866824533992112136) (lf 5704933395) (lf 5704933395)) (lf 2105589)) (node (node (lf 120409073885339) (lf 7527091329569755938856) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307680295) (lf 9150593986731289870426) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510733439179) (lf 8191327227616722354196) (lf 121510733439179) (lf 121510733439179)) (lf 3260711))) (node (node (node (lf 4630585349) (lf 1117004866834595916) (lf 4630585349) (lf 4630585349)) (node (lf 55528357437477) (lf 9150566939844758159404) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953868503918561476612) (lf 137999849668630) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029942616135) (lf 8191327243009885143088) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81605370723245044590002182) (lf 9150404799263056248856) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7046832169) (lf 7822257256844736544822) (lf 7046832169) (lf 7046832169)) (node (lf 14832738507) (lf 1130514568553513002) (lf 14832738507) (lf 14832738507)) (lf 1974385)) (node (node (lf 7822122132367603810436) (lf 9150404801462079504412) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 1116994970223198266) (lf 11745452199) (lf 11745452199)) (node (lf 48384216432660) (lf 7305658325498614562824) (lf 48384216432660) (lf 48384216432660)) (lf 3162371)) (node (node (lf 15944663597068) (lf 9150503887250951602216) (lf 15944663597068) (lf 15944663597068)) (node (lf 434217) (lf 1080987063388291168) (lf 434217) (lf 434217)) (node (lf 15101304989) (lf 999890383049900054) (lf 15101304989) (lf 15101304989)) (lf 3260743))) (node (node (node (lf 7231862348606289805445) (lf 1117024658043895920) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905424130181) (lf 7822239241346715402292) (lf 125905424130181) (lf 125905424130181)) (node (lf 125907840311429) (lf 1130493676758532122) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071983720075411622) (lf 1071961172301643838) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 2214731785) (lf 8265123213309972791320) (lf 2214731785) (lf 2214731785)) (node (lf 58827026571307) (lf 8412670160794827784246) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 1130522266477199422) (lf 7449731143) (lf 7449731143)) (lf 2023669)) (node (node (lf 5972893719) (lf 8412724189696705167388) (lf 5972893719) (lf 5972893719)) (node (lf 62125695639569) (lf 1026932872340865100) (lf 62125695639569) (lf 62125695639569)) (node (lf 51682952757318) (lf 6051198665889813790732) (lf 51682952757318) (lf 51682952757318)) (lf 3326217)) (node (node (lf 6375612447) (lf 8855446054063609479208) (lf 6375612447) (lf 6375612447)) (node (lf 34088820228122) (lf 137997836271624) (lf 34088820228122) (lf 34088820228122)) (node (lf 1008928926708908190) (lf 999917870841004054) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3252619))) (node (node (node (lf 10268844169) (lf 8486258962213521129496) (lf 10268844169) (lf 10268844169)) (node (lf 88859811120682653817520134) (lf 918833287144243252) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613961) (lf 1130507970812559392) (lf 1613961) (lf 1613961)) (lf 61030076801099)) (node (node (lf 3422724115) (lf 9150666008041444212760) (lf 3422724115) (lf 3422724115)) (node (lf 26941055131661) (lf 8486529194683838267446) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079631) (lf 1103503967784779846) (lf 16175079631) (lf 16175079631)) (lf 16712130743)) (node (node (lf 118757994471560) (lf 8412490009113151242280) (lf 118757994471560) (lf 118757994471560)) (node (lf 3959857203) (lf 8855446078252865290324) (lf 3959857203) (lf 3959857203)) (node (lf 14564368537) (lf 6493947545257412608012) (lf 14564368537) (lf 14564368537)) (lf 3227927)) (node (node (lf 53328528777241) (lf 8264952087519248678956) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911309471) (lf 137997836943368) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101304993) (lf 7969849211738563002400) (lf 15101304993) (lf 15101304993)) (lf 1116985075625295912)))) (node (node (node (node (lf 1597573) (lf 1116991672695062580) (lf 1597573) (lf 1597573)) (node (lf 3422904355) (lf 8486421102795223040044) (lf 3422904355) (lf 3422904355)) (node (lf 15235326147) (lf 1130493676355878932) (lf 15235326147) (lf 15235326147)) (node (lf 57181383442500) (lf 999890383721447462) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 918820095555379332) (lf 810731502924365848) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288670247) (lf 9150593965840568942644) (lf 3288670247) (lf 3288670247)) (node (lf 981897982156300482) (lf 1130507971215212582) (lf 981897982156300482) (lf 981897982156300482)) (lf 61030076833871)) (node (node (lf 117110136283283) (lf 8412526031313100505116) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 981886980462428218) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 7969660047360073564168) (lf 14295916739) (lf 14295916739)) (lf 2007261)) (node (node (lf 837756402579759250) (lf 8412535045109425029160) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12752183462) (lf 8855473103149164445786) (lf 12752183462) (lf 12752183462)) (node (lf 120410684874907) (lf 747685501624123414) (lf 120410684874907) (lf 120410684874907)) (lf 3244331))) (node (node (node (lf 4630683653) (lf 1035947770123173978) (lf 4630683653) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 8486529189186280128556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295802051) (lf 134703328296982) (lf 14295802051) (lf 14295802051)) (node (lf 61029808136231) (lf 1071953475720249392) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695889) (lf 7822338305145354944536) (lf 1695889) (lf 1695889)) (node (lf 97318121824421) (lf 8486340043499488362550) (lf 97318121824421) (lf 97318121824421)) (node (lf 130305886871693) (lf 1130507971886301232) (lf 130305886871693) (lf 130305886871693)) (lf 7584202800)) (node (node (lf 7822230220957885309060) (lf 9150422815860589019164) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452263) (lf 8486457149184428113996) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 7969786148149640167432) (lf 117112149942421) (lf 117112149942421)) (lf 3227907)) (node (node (lf 86322065875085) (lf 954855487093506088) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120606745) (lf 8855473108646722584676) (lf 8120606745) (lf 8120606745)) (node (lf 8265136760400524181660) (lf 855780690384781334) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3244363))) (node (node (node (lf 581639) (lf 8486204919017992585240) (lf 581639) (lf 581639)) (node (lf 125906229436549) (lf 8486322028001467220020) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736546106338197510) (lf 1130507970409906202) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454243941) (lf 8781623065464292442182) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805715085) (lf 9150566928849641881624) (lf 10805715085) (lf 10805715085)) (node (lf 90068884532267570048622602) (lf 9150539923744552026166) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1827023) (lf 1103512763341062206) (lf 1827023) (lf 1827023)) (lf 2056439)) (node (node (lf 2214797321) (lf 1026906484061798428) (lf 2214797321) (lf 2214797321)) (node (lf 132503030849705) (lf 8855473095452583051340) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120901717) (lf 7010429357724455305228) (lf 8120901717) (lf 8120901717)) (lf 3260685)) (node (node (lf 4228112407) (lf 8855464068462118993960) (lf 4228112407) (lf 4228112407)) (node (lf 137451705688218) (lf 1130494775062216712) (lf 137451705688218) (lf 137451705688218)) (node (lf 122610177917086) (lf 7010483408616565243930) (lf 122610177917086) (lf 122610177917086)) (lf 810731504870522904))) (node (node (node (lf 106507) (lf 6641602569237720039448) (lf 106507) (lf 106507)) (node (lf 127004935774371) (lf 8265096207105371308084) (lf 127004935774371) (lf 127004935774371)) (node (lf 1663051) (lf 1130522264463933472) (lf 1663051) (lf 1663051)) (lf 60480320979018)) (node (node (lf 10403094675) (lf 8264898035527627112476) (lf 10403094675) (lf 10403094675)) (node (lf 24741830492172) (lf 1035927976967716918) (lf 24741830492172) (lf 24741830492172)) (node (lf 16175079629) (lf 1130525565817438282) (lf 16175079629) (lf 16175079629)) (lf 8121032793)) (node (node (lf 50029725442067) (lf 9150359772062875484200) (lf 50029725442067) (lf 50029725442067)) (node (lf 1482805) (lf 8855464092651374805076) (lf 1482805) (lf 1482805)) (node (lf 136904298930329) (lf 8191075021639542636556) (lf 136904298930329) (lf 136904298930329)) (lf 3195163)) (node (node (lf 88521357631641) (lf 9150395803058917769260) (lf 88521357631641) (lf 88521357631641)) (node (lf 105015844126878) (lf 137998104707084) (lf 105015844126878) (lf 105015844126878)) (node (lf 9445746397716005191840) (lf 8191327234213792120864) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 1035922479140667399))))))
set_option maxRecDepth 524288 in
private def p39290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac38684a7004e3d0c19e877518b6076400e8063013a03340d481ef03ce1e0a793c01d13c61a6c4f480e31e9d26a638782d90d3a26a24bcc97b0d3a25e23c1cc73195e316c65c8cb701b60c8404080f9001313642c480088eeb1c3c3c147458e261c3c3a28f291e6e0cf43ba83110f0708a417847758e1e0fec3a287831e5232641828cbd04320e3c629805b1ebe321c793814f1eda050c3ba873d0e76020c7b98f75008200d4678847717f13dd63868017081e12946818413082a33c42348cfc9ee7086404184c3097633c468180410826005a7b8c70f1edf07ac1ff4f6d81e203e47a18c6c9ed70ce41ff4f6983ce3d9e1d284029ecb0e3c1fd4f63871e053c0a14f299e46079c7944f378e1e3cda79ccf390f213ca67948c869ec31c3c7a84f5583b2050a7a9c1bd1e993d1e23286529e531e0c3a2830d1e513d163ec87909d7f018403e4783982e1d147848f5f190e034c199807f0e263d5465e83150f063d4c06081ef03d634446298c6d035a3d140a2814d028e3afa7a2c0f900b63c647938f47016e0c8c65682bf051a0e3c0a187731e8a1dd27a9c7451eba3c2275fcc2f17f2014475f47838e8a3c241998f53182e1d147848f5f190e009c7a18c6d035a3d5465e8713062a088c656832300ba00ac0698f2700fe1c3406481ef094e34446298d031e3203e42c487829eb71f6c3bf4f55982e1d147848f5f190e034c793833300fe0bcc387870d06060bc464c8027005600ec7a18c6d035a02343ac87390efa0ffc06481ef094e34446298d0301f216240c34f098e261c3c189831706721f02486c0bb1e111f0611282f08e8b09ac65e890d1eaa3d7c66782f7182e037c1358cbd1eaa3d7c667890d05ee305c17a8c99009a02740de8c6d035224341358cbd1eaa3d7c66782f7182e0bd464c804d013a028438687450976340c2c48ea51a211ec63ec87b08e8b333c17b8c170e8a12ec6814783830e02dc3bf87db0ec91d1666782f7182e070c61780f501063d6a004c1870efe1e0c39e87450eca1f0405b8009091d3d6e254870d1d4a130c6888cf11e3207747ad4f5f83ce3d763878f5786660ffa7aac90d04d632f40418c871e4e3d5405d81ef03d634446298c6d1e32053c78e80f91eae034c06b8c1717f2010c05084a90976130c6818cf10b123d6e2098187091e3d663c187d10f813d5e07c805b01061c3c3868f47016e0b5416b8185163e1df42e287390f0a07f27a3c0f91e8d3cce799876a9eab321c2058f530666333a7a9c70f07fd3d4619e83fe9e9f13ec0504f4d8e1e1c340d14f158dbe018c1d28f149e971ce43a680689e9303e405b8f478ec61d947a2c7390e7a1e143bf81fd0b86061a7a1c1eb1e053d063a880709e7f1de43e887969e7b050c0348f3b8ee63ce63ec874c921b2434791c70f1e7124363868f23017607bc0f581e71a22314c63680f9121a340c75e855519f93ce61ff833d1e6f3c041fd4f358976128a799c2731e631d243cc4f2f8c0a19fa796c3ff067a0e92795c799016e1d243b54f298816333a135c70f06720bb2131c263003a09aa791c1cf0e1e3c8c1ff4f2783a6314a792c21d04e53c8e0e7870d01963c8c2ef8d109e4707846294f21816e1e9c78fc7d90ec524366368c871e3a3c6404087150e1a162448681870392071c3c1804b01421d1425487c1091e104c2618cf09e3b06a40d581ad185e305c78dc04b01393c6638684d509a23c5e67e8ebd1a053c5638780c10186100a789c70d1e23172c4ba4f0f80c60cf4786c22305193c2e031833d04460a3a784c0bd07fd3c1e00f802b04c13c1638a86e70db211342a24f038e1e1c340d34f018dbe0e921fec70f07f70ff406383fa9dff1c3c1a086b51dfb03241ff4efb8d3a1ca277cc6f1089216e42a2422b84561baa77bc6ed0aea1c0a77ac07b059d07de0fb85e69de7048c778c6f307153bbe0f78edb07fd3bb637b8ed09dd71bdc3844ee98dda1cbc3814ee7877627e2384c6ed0e113b96113802c9dc717043954ee183f63b7e2b285e69dbb0f943954ed982463b6276dc0cb0bb93b66376838a9daf04940e34ed58de204ac1c54ed38dda1bd43824ed18dda1c0a1efc70f07bd3b3e01380290c293b362de809504120722765c1410ab13b2619b82ea9d8f1bbc31487210a893b1611283e29d870f7c1f182251d830ce41754ebf80c2039c162807c9d7b138c21084a696b32d6475dcebb0cbe19ac5b04ebb96ce19845af4b5996b62d643328b548e171cc438543e38e1e0f8a75cc7b71d6f1f443bc4eb5818a00b2113c2270dd5365e27680cc9b2b04042934d8f9b2e363c2a98d949d6707a42eb4eb18dea1c22109c0b90182083a106c21301760832757c57b0e153ab6376870a9d57031c1074ea981d60dba753c117048e00b22fec3350d6517de2fe85f70e453a8e37982550c61176620d8ea28bab176406485d49d4b07a42f984df0bb53a8e25a84db093d3a8612f824b00593a7e2de87229d3b12242c64e9b86760bb274cc5b50e453a5e14283a49d2b12242c94e938dba04b41c54e918202040c0e34e8f89e6141c0664e8d82060682745c6e90dc61964329833f05193a262b1855f16ed3a1e28f852100593a162bb88a09d070d443604e8186f20f9c1e94e7f84520cdc14a4e7d8b8639ee28c858c9cf30ecc1e18563133939de1d98e7587862692739c35105f5) (ReplayFast.packedGroup 6 0x1e0e06f878292fb130c050497b868a3c047888745201625ec34c8f8312f9403662d867b18c9402e1a28f1100120a7c15b8caa9e231c3c1a08f1107fd3e263868ea49e233c0438681ef03ce3e2478882b708163212800c2b71a193c0638783fb20023c02804c6e50dbe401e32c86b4a00b1384066500386360c7464d5001868a3e1477fc70f07f60a1477f4fff808a3fd27eec4d509a23f727fec2ad19113fee06e8fae9ff303fc7a14f1b81763c6a7fbcff71ff22ff40d58c009ff306c40d68c1a9fef307462a81af18053fd603080e900f93f4e7e98c3103a230ca7f9c0dd00f93fc63868ebd1fae3114018814d00d13fbe3868cb71d7a32d27f6c70d09463f5c2548031011d3fae02e8f2504f218fc65a4fe98fae1e527f3cc3918462f847f2c14902853f8e06c80d517a13f863eb87509f9f01741508fce9fbf1c3426984d71fbb329475e8ca29fb71c342aa85df19513f661ca8afe9faf1c3475e84a30976303a5e4c63717913f5606d80d917b53f4e0e981d918a93f46582869b15fd3f3e01980689ed31c3c36f8f689f9b329431f8cf29f971f6c3ad4f219e420d627e4c63f0c7233ea7e3c70d18b2319431f8ebd18c53f16651863719553f0e0718fc1809a02727dfc24105913ef6041805d043a3e6c16e87931f771f6c3ce4fb98caa2e727dbc47117d93dfe7bf87949f6b01747cd4fb383a206b405b808f1f631d8c3ec87589f5f010c04e4fad8e1e1a645974fab8e2a010c02281ca9e931a645244f3589b63cd23a5c4d309ae33ca3a4c7bb016e1d2c3b647398f221e6439c87490e9a1ee47a447418e823ea63b380b69f4f02dc3b187670e721d043a687b51e933d240364fa5816e117c3b38fa38fae1ed27d0c05d00be328a7cfc21505e13e6e10e82749e6b1c3479a4f8580123cda7bdc02705e13dde7a98c749ec31c3426984d71e9f331c75e8cc48e7b3a9463a40098e1e0cf47cf87451e9e3ddc004833d0e1e3e34784833d0e1e0fec1ff838f03de07ac39e8f6118151cf61938083052e3e6c17b80d51f123dec26c805b016e1d8c3b387390e821e9c3bb83590e7a1ae47c24f979d7a33e27a7c0091e1209ac3a28c091f2e3d3a7cfc1cf07fd3dde0048f0904d60cf43a2870f1eee30247c68f4e9f231ddc0a14f8b81e203e47a18c5a9e9f32bc06a807f06420cf43878c7307fe073c0f781eb187232e47a78c5a9eef1d140048f09067a018c3878083064e3e447cb83fb07fe0e3c05d81cf03de07ac7cd8f8909b2035417b8f7b00b60c9c04180b70ece1d043bb8f7702861cf407c8c689eef05140a5814f183a3ddc7c5473d80b61c340a1801101f2155439e8f9d98c63af46324f9b98062ffc6098c0101b6016c0a784d91f3303e47bc4f97867a3e563878f8c9f2701a400181429f231d14004833d0e1e302c7b08f8d83ce0ffa7bbc04500f93dd626d80cc9ec30c9c041833d0e1e31d41ff80d3039e07bc0f58c3b199631747a7c14f09b206b4793400980120cf43ba87450e1e3d3c7b081cf03de07ac0f383fb071e3dd41608f771866102c61d4f779eee1364661805b1f1a31d462e8caf17c6053c07c832701ae3de27c7cf81016d3e36661832108163e2e02d8c5517b603e406c81531ef33de405b4f878fae1dda7bbcf8919953dd67bb87750446018c1478f871ee93e262058c829f0f1c44389870d0dca1b7c36686531d7a102c6398c8518fa1ae433d89e89f0b31440a78c849f071c4c38886cc9f031ddc7bfc7d70ecd3dde3ba8223009a018c14b828f1eee3dd27bec40b18a93dee2058c329ef31da475b81429eef0a5c37286df0ca63ddc15a82b717ed3dde38986e50db201f4231847308da00b40b98629022e099a7baccc30dca1b7c63a8c5d195e30ec665832700b603e40a784d902861ddc3a08767016e035c5f184710ca53db615a8bd89ec73d6463481e118613d660ec81dd189d3d26003845e9e5319ec6234cc38102020c62d4009867a1c3c00483fe948f1a744fd478383863c6a1fec7d90ee500260048713067a1dd418880630e8a1c5437286df0176073c0f781eb03ce0ff4041832719861e0c14b828f148e010c03e809d038e045401684630ca5330e6468c3518ae31bc64a80db09b2307c0a78f26983f06a40d5809d0096307a3c1c745067a1dd41fe83270106079c0f581ef039e02ec38983110e1a1b9436c878318ea317461d8ccb09b23c7c5f18043014212ec2618cc70c5e330c33d8589173218746664f2780b63d2278fc05b006a035c0a68efd80d202dc4d4cf1f0e991e0e3a2833d0eea0ff410c81e703d607bc0e7871306220bd4386840b1866320c02d873d18fa3af42aa8c7a87fb079c0f581ef039e1c3c6578c5b187232e46398321010203e402d84d901b602dc3b387410eee3d8c1fd40098e260cf43ba83110e8a1c3400e802700563d0c1fe8f61017603240e781ef03ce028404e84a7095206a43c180271e86020c19389a900120aac62e8ccb198e03e426c85890cf6124c7ac81868e7b0c9c041870d09a619ec51a82dd0f3a1cf43b280b701b631542c48c828013323462b8c6f192a324c07c80db0011291e15582af17c526a661d82ab18690ff638783fd04fa0fea4bcca4d0d36291a3c1c78318710ff600e8713067a1dd418887450e1e0ff414489791e4e26a461c8f4f014212a477e8f289e9f1c3c05d83fe9e53)) (q (ReplayFast.packedGroup 6 0x31c82f80b70ec61f643a6900f183200cc0ac8069052e0a6c61a90291f81417e041807f187241768298bfea0b71c3426884d5188e3af462240ad83ca07ac06380590e1a1c3c1cd901118ee035c0a680690e9a1d3c3ec87db0ec61d6c82d80ad063a0c8c65f8cb11e46414c17882f3181a009c04681a90349416e0f581e518ee035c0f68cdb039e0164386855519a63af466a808509a202da82cccbf073630ea814d02918693e1e191821d01061da43cb80b704f618cc34f86b51e323442646c0f903b2020c1e7839b030a410c7c387808f831c3c64687c1195d415e82b8c6c989708946255057879e32f282ac4a7198d1eee3d587baa0a71c3c18282ec9f633ec405b50518eca02da16ac0d701a231c416a8c06a09f32bc1e78cbea09b11047504c4b8e1e0c0c1774c1b8292306a0a8c1511895412e028822304c1405e37286df202d41261e78184a08b01640689044a08f02ec1b45045811a01ac7f0875ca08703e40a15041879e0b6a81fc519207b170c2c7503b80c63c327abc1eb1ead3d1e04182da8d4f1a9c37286df1e8d404e38a870d0e1e0cc41b480bb01c2068c78180ff03993fb619883689efb1c4c3878317062a3db619782f098cf1c3c7ca47618ed61d8405b84d109aa3fb463e4c1b82b230ca0a3c147204a1b7c38783a3074a07ac7a847a38ab617fa0a3c14718ce31747b68f7d0f46306c0a382971ffd3df66338c5d0f46306c0a38f7d02ce3db27becc671efa3172633c7a3183640940a382970dbe404c030804501ce01f40b58c670745404e8098bd8a0731ed422f50378dbe0e82633cc670e1e0ccc1ff81ef186215446345013a02631aa81ac7c50ec140ce62b903181c20c341b450138576051a3d1c147076e1e8a7e0c0e1061a3f023d1c1070db20e2c3d1814720260f0c55850138e1a2a4436c86df0e221c1c2bf85d520251e8e08386d920620e2c3d15031876e051a7cac229066e0bc23d1c1470db21b7c388889f078e3e523a3c7a3002e1f143a3502f8e4a314a816c331051931fe05b89a9935201aa0b0c01b008607340d2415182a230cc0b08bd682a305540a88bda9897312c63f814d17e1409677f9024a0571b1c3584f0d86623c32814c715018e02ec0f28369061a0732813c6950ca940960a3870f07f61b6438686df0e220f0c1d783c1160e2b9c45987070afe17542e58cdaa0471dac05b50219ebe3c22796c519142f172c2c74147942e1c3c1fd86df1e5a1c340a389cb03d607bc809c5cb18d13dc62e5872a94d30ddc1ea4a178e1e051c4d586df1e220e8c4d14147828e1dd450b8a691ee2404c80ed01d18ed407e2538cd4a03b102c65f50139ee230f402d8cbf0e1a1c3c0f281a703463d4c013802901fe06a46068c2700fe035401c808d0eb61f6c3b2901305e2032c18c833b094e338466a84d3016e3a940f08cdaa0271b6436f871306260e8c1c58a0d075227f2805c2f119612c8e386870f163e2cdc5918b29165e17143308d0c9ee31b7c780c3a31dff1c3c1f5901c94d31dd462e8a17080a317a50bc7751ee23c0462e4775828e1c3c50b900b1ede051c50b870f07f6051c50b86df074a1c3c80583ff03de31a461881cf1ebe315415f82c31dfe1dd462b8bd90e8a316c66184d9064e3c7a50bc6df0746285c8098363141a0fac5348c3ca027285c1f586df0746285c36c8711187a29a4506901304a21c1466e8af9160e19ac58250138db20e246478a6107020f52534c6d90dbe1c441ca83a90766327c15f83891f29285e36c86df0e1e285c1b1835b20260e8c56083ef187a0e541d48c9f14d20afc1c450178caa196427586b0a0271c3c59a83fb07fe03240f586b10e8a408434d8285165d051e387901720163dbc809814720421b6437287130e1e0afc62b83890c56407c534502198621b7c3878c59074a0e545605017828e405a80ec3ef1581405e36c86df0e221c3c1d18ac107661c1459b5013828e405c809901ca03f08ec594501385e63c8c36f870f07462b041f78cbf202632c280ed01706f70dec62f501b85c21e7c3eb879520330fbc79250179f0a1b7c38783fb1dfe0e9280ac5c70e55404e17b8c0d08160b5463b4faf99aa134c6704f238e1e3c8a7cac70515613c8e17782ed004e031c781414787d6051a3c1c0ff034d1dc601b806c86f7101462e42d583ca3d4a0a3c3d507ae0dec1bc837705aa0bcc3b881471ee22f64791878318020be417b8c57058a3172791d00b1f2a315479181cf1862016c0a187790fa21e5c792840b18b20b0c62e47839862052c60d8783029e31520a3c2f318be2f9461e8ff1181a03747d7900f037a309c63b8147187a03747d781bd18ee074c8078c2700b6050c3b987790fb21f443b7879720263c9401e8c9f0582323a7f8c2f905ee323c1628cbe8ee31c343878ff118be30f480a8c7703ca069c7a980ff181a309c06881490ee1405661e80d7029a1dc6808805905e601a43a6874f0fb21f6c3c887711e4a327c8098c0d05f20bdc64782bf197d404e386870f201e309c08981a90346069405d801b0139403e386870f201d4046386870f006200cc6068c27201f03fc0df81a49fe30164041870f20163dc41ff80c9039e07bc0f38c3118d2315406b814d02861dcc3bc87d90fa21d343b480b709aa13447f88c649ee33dc4805c34106663e127c1c34107fd3c461bc83f307a9) (q (ReplayFast.packedGroup 6 0x324c1f4829705420b521f4c14d01ae073c79e83291e6e335216bc05900d50b568188cc6815f1c540f980ad039206a40a680d7039e032402c870d18b2020407c90430ee61de43bb87d90fa21f5c3a687690f0206140c380af194a128c25e905f194102be04081cf0dbe162465481ef074e327c77f83e9091602da056c0c9018e1c3436f870f03d607b40f280ad1f3e02bc16b83a705aa327c6548c71210231fc64d8f2305e20bcc013802b034a129c0d48ca5010a10248348c9d20ca414c3e88c070ebe023216bc0c9018e1c34633908b1f1e0b5c26884d909aa3c6435a86b10c9e3e4683b8cf29f1f020c03f80851812306e79a8cb685af319c0578f9f03ca07ac0e7805905ae32c463980d7029a3e3c05b876718361f5c0018f909f1f319c06480c7065a0c7c65e8c1da05632ba60dcf9f03ca319c639814d01ae07ac658908b015e073c05d80c700b21c3438787630ece1f643eb87590e9a1ddc0348143052e03c420481a5195e06a41b48c1d05e6023216bcf9f02a6306c0578f9f03d6073c02c82d7000640440a183251f1d0b5e60d908b015e3e7c0f581cf018e030402c870d0e1e0b5c0d2802701e2050c3b987790fb21f443a6876900d202dc14b8325064e0a3c670864f20e1306e0f2806701ae3f54068907b18e90b5e0f2806705ae306c0f582d7212206a484581e5039e016405b8763183a1f64822878505ee423463a5091864a0c6c65f42d78352422c0f581cf0192031c02c82d720f6307405b8325064e423e8158ce0983b02bc7cf81e5039e01643b187670fb21f5c3c28777028603cc60e908d8b8e07f260ecc03201e307283dc17b028e079406480c701ae300c79a907b18f90b5e0d4817b028e07940e7805901a2411417982d7016e1d8c3ec874d00d20a5c809508b83ca07b40f58cdb2113101c64140af9f3e07b40f580af0726336a843c0c9018e133c2698cf91a22421632786b4a10734441f6c67b19fd02be05681e503d6073c06480c700b21c3438780af05aa327c6388fdd210231fc64d8f2305e20bcc013802b034a129c0d48ca5010a0fb43ed875b011a301c829840919390fb63b283ed016d31fe05690811fba3e7c0f28c71029a07ac64f82d5039e0164041832518fd42060188033180e403c610507f80b2417e01b806a9fbb1c347ee40af9f3e079406480c70e1a1c3c633905f015e134426c84d51e323fbc35a86b10c9e33cc63d84a71fae05343638029006233140d282f70352411283ec32d197941ee33d906ca0f30e4c66a507789f6128a82fcf9f03d6417c1c990758e1a335475e90718aaa334a82fcc671f3e05ec0a381eb20be19ec831c3931961417e1c78f9f03d6417c83190710aaa41cc327839319a541ce1c98ce0a0e3032406380c1052a1ad41118c98a0c702146338f9f03ca07ac0e780c9018e41c435a808518ce15543278cd318f6418c65a507199c2321c65e9063864a3c7a82fc0c701820a5c1468293044615548178c9905663452817c64f19220acc67d4f9f83d630f40f28761880e30ca0acc633051d02b60f281ed03d6073c06480c700b202b40ac8c33187a313c06b832920b61d8482f80b70ece1f5c3ca8f9f053630d46258c39043a09ec31986b5205d3e7e063870f1e4a09cc7cf8c388ec307ac0ac8c3d03ca30cc2048c3a82b3079403381590ec2306e06b8fd518e91d860ac80ad03d61b7c13683a702f6051c0f281ed039e032406380590ec20a8414d8cbf199631d43e08f870fa241948344761815a07940f681cf01920164386870f20c60ca479e8c1b029a3074641900f01fe300c0d2807f035241ac3cc87c50ec141ae063870f1e4a09cc7cf8c729e7b01647c987c50f3209cc00880051e79056605681e503da073c06380590e1e0564831832920e241ac641814d1f261f143cc8f2504e63e7c65c4f9380b21d543bd8f92a0e305648318329015a07940e780c700b2035c0688c03201e414c60e8c73029203cc7928f3f028541ae0ac9063065202b40e780c9018e016483587d10ed21e5c1398279001a18cc05b86b520df136478c506b82b2418c056906b20ca41ba7bfcf7f04f141be0f280c9018e1c94836d02b190d41ae0ac9063015a07ac36f826d074e41a2831c0ad03d607940f681cf00b21c34387901118ee336c06b814d00d21d343a887d90fae1dcc3c4814301e2171c831415983d60aa466e80c703ca0a6c1548159015a07ac36f826d074e05ec0a381ed039e032402c90611f0e1f4483481e503da32148328d0ca0d31c3438783eb1571419e63e8ebd18f541963c58779039e0164386870f029a050c07885c320c706940d481fca0c3325c6258cba890f31cc6258c6e82b3035c64240ad83d605641cd80ad04df0aa466e415983ca07ac6198c3d02b2102482c415983da313c82d81eb187a0ca40f28c3301ae05ec0a381cf0192031c02c870d0e1e417c05b87630fb21d640ac8bff006209bc60d8c1901fe06940d4808f011a12a417984a31e46311c61c867b2056314a137c15917fe00c40f68c4f20b607ac61e832903ca30cc06b81cf00b2031c82f80b70eca1f6c39d87630fb21d343ac817b028e02ec386870f00d20a5c1378487034a06a4046902985e60da2243c1e518660324386802901e203fc25380171832311c24381b1011d05660f68c4f20b607ac61e832903ca30cc06b81cf00b2) (ReplayFast.packedGroup 6 0x1c3467f8ebd094e33e4207845ea0d31c340a884d920d10e661cc86d4a0d3135c0f48f9688333af467f441798ce330c0e7834918be33846588cdb208a30f405b80f90eca1f6c3bf87bd20ea19ec2c48495082e062c20c83d10da9407e0578c67196202b466180c900b21c3401a8219002e0b74207867b203d419e0a690428e971d2c67e84cf1a0541963b180b6a0c33cd466a407180b201c282ed091063e32c27cec70d09a213547ce505b81b21b1c63a50598192031c81550458e1a134426a8cd5206b3af46695033a0660cac1968c9ea06732b41948ce0a0173cd460b4f979f2e33fa801c40918e53f7e2c48cc69f3f02dc7c3c7630fb21d3403647a18e4a32c23b5c67b163e12541e88f8e872f0e5c36a47378cf62c7a057c7a1015e02b40e780c700b21c3c6188c37189e020439b905b0ed630e41788225186a0a6c7c38c5306563e7c7b480d901a2417461d4f9f8c7231427c3c0af015a30c43d08c4f01921c3c063876b18720bc461b8225186a0a6c82d87370102073c02c86b50d6218cc7ea8f69063a3e7a7b4cf2b04e91dae05787a1189e416c61b8737015a30c404081cf0192031c02c83231ed2314c35a86b10c663e1c13a87990f8a1dac05b8fd581b23e7e3638c3a9f0f0aa46284f69815e30dc19187a1189e416c0568c310102073c06380590e1a1c3c7c38c470b1219ec58f872507a230f47b48c3301ae02dc3b287db0f7a12547c7c41708321b527c3c737019201643868ebd094e3114207863f08be1ee43e28799054a09d23d0c0af03de30f40f487608e6f031c3878215043a0bc461c448782a63cf20a8c70d09a6135c83340af815e02b406384870692054462f8f6918a90d260f481ef18ed05461a482a5018e02bc243873706921b7c0a883a718ee0e5463f81cf00b21c343d082730f321f143bd904302aa155466b8cd31d7a33542c485c70bf22b823d0c0c9018e0c74195908f197d05461a480af0192031c3878f6907f60e3c0a8831d065641b463a415180b2073c033906b0f321f143bd904302a215542378c7a8e6f336c7b48c82890f0d2405780ad0dbe0f941d38eff0e6e1e2424387a107360ca40e780c9018e01647c387c50f3209e4319869d0d6a34427c3c0590ef63c660a990429943023481a8798992f1c3c3e0c3eb13291e861548d0c890f02041cd8329039e02ec063805900ce07a43e0815120861de43e887970f4241ac14b82a1053631d42438369043a0f3c646c2f305b51f0638685ef0ba91e2663481e918a91cde1cd85cb20d10d2605780ad018e1c3436f8c5918e23da40f483a7193e32a413b8589194a3af42aa8ca284ef0fbc83441fd81f202043c38184815f1c3c057838f07f609dc1cd834918fe02b462f80f9010207cc0f8814d01ae032402c870d0f1201ac3a687d90e6e005c20784a70baa33542f081fc8f1302ec0178031006e30343c58cd083fb02b462f808101ae073c02c806b0e9a1d443ec87d70e6e1e2400b81fd08261f046684c7f818e1c3c10a821d20151f0605d81ab035a309c606804b0f17130c04f4349829a035c0e781a9069207f43c487d70ea21e2a1a4c1f3015a1c3c1c783fb03e21c341a4478b8e2a07cc05681c903521c3c1c783fb0736317c0f885c1029a035c02c806b00e200d414b82a10f1641623c3c70d0efe1f6c3c383e983fa0d262f085d484ef1c3c057838f07f60e4c64f40af829a035c05681cf00b202bc13b8c590102410c3b987790fb21f443ac874d0ed20fa405b834919121a7e01a82af00d10d2606b80bb00b20d24034802f0062301c7e0809d193a0c1c8014349815a316404080d70176031c14b8349193a3f041b48c0705e600c463f43e98192031c38686e50dbe3f7c7ee8cad19521ad40f783a7193e41a477f848b194a3af432c4277829a035c05681cf191a0fa462e827718ae312c62d83231e7a0aa46354277829a035c05681cf0192031c02c829b042e3cf47c9832b0f8a31b43cc827687d3073c64683e9029a035c02c808120861dcc3bc87d90fa21d343b487970d3e302c3e08031053601a2646c14d01ae0a8418e8f3c8d3f01640a681cf20861de43e887970ee61f643a680d70192031c34f8c8d1e7a01a41958005006a1d7c13bc2770c661ad2646c29b0552418263fc1ad01191d7e65e8c4b19311a7e02c814d039e410c3bc87d10f421e5c3b4808101ae032405d80c7043a0c8c05b8f3d04f60a5c31983690d6a0bcc16e82db1f0e1a7c1e781ef19c10fa60a680d7039e031c02c83e90102410c3b987790fb21f443a687690f2e1d7c14b82a105360aa43e09031192d1f060e780c9018e1f0410e8323016e09ec7b0863305ab1ad466740af83e602b438a81c9015e0fa4040871503e602b40e48059029a073c1f490430ee61f643a687790fa21e5c3af829b05420a5c3bb87d70f0203e40d480c705aa061c0c285890f161f0466582d303de413a3c5c0c720a640c464a8c8b03de3234647475f829a035c0e780c9018e016479e8069063a0c8c1958005006a1f0413b90530c661ad465e43e9829a035c05681cf018e0fa479e831d064631748298c5a87d302b4063829705420a6c1f442d58352053406b80ad039e016438682d50fa21de43c5904303fa31942f08ebd0baa318c2aa8c6885ab053406b875305aa0b5a1f4d03318b90b5638a81f3015a072479a8035018e)))) (q (q (ReplayFast.packedGroup 6 0x1a7e02c8bff02be3f0434f8c3499f741ec20b4cb3835200bc846905905aa02b40578c671986073c02c8cb119c231dc19381ab035a02dc6138c0d0eca3f0478d87db191e0bcc39d879d203d32368358cbc983f0afc602c3a31e191eb68469059015e02b406480c701821c3484f84a702b2106c630478b8952128a247c14900d510de61c8bff186a3c6c119c219191900be05680af18ce330c84681cf00b2416482f80b70ece1f5c3bb8437213e00bc65e8cb720fa31cc8479093082a1d943ed87bd0e761d8c3ec87ad0e9a423416a80ad015e319c66180bb00b206a40d58fc11846322c02580350f16027c65984a9091e10e4036817f0466005a017d059086e427c05680af18ce330c84681cf00b2417c05b87650fb61e741e78c0505b60bcc0174c05a0b202b40578c67198642340e7805920be02dc3b187d90e9a117406380c1042a0014602829700d9301637286df0ca60a3a017c02f20b210dc84f83cf015a02bc6338cc3211a073c02c905920be02dc3b287db0efe1d8c3ec874d05aa02ec0638369052e0afc0368003006200d40c28c6f183e30123dac059016e1d9c3eb87b50eca1f6c3ce87630fb21d3401b841108be01b43198297051e085481482da805f416421b909f079e02b40578c67198642340e7805920be02dc3b287db0f7a1e743bf80bb03d200bc8518ceb189e344467f841301f219ec0c282df092206a417984a90116028c609402f83d2416421b909f079e02b40578c67198642340e7805920be02dc3b287db0efe1cec67d802f00a6015402790830e4a340c6298c99082a03e410c8016a107313c6168c1301f206bc0c24cfb83d2416421b909f079e02b40578c67198642340e7805920be02dc3b287db0f3a33ec10a82e120ab428c8414cfb83d2416421b909f079e33ec05680af18ce330c84681cf00b2417c05b87650fb61dfc060802d01e2062c84c9059086e427c1e781cf015a02bc6338cc3211a016482f80b70eca1f6c3bf80c119f600b4078818503521e2c3b387d70eee1ef43ce90a519fe304c20a90a699f7416421b909f015a02bc6338cc3211a073c02c905f016e1d9c3eb87770eca1f6c3ce877f08ba1b94373801f081e10ac84a83cf2146429467d81e9189e33fc07c867b0442062a67dc3cf015a02bc6338cc3039e016405b87650fb61e74386870f19f641546234cfb879e02b40578c671986073c02c80b70ece1f5c3bb87650fb61ef43ce877f01f206140d4878b19f6300c63e90a78cf60b7c045849099f7073c02c8cfaa14b073c02c8d1103d2321c67d8c52a1471c94850c55518a5427e0578c67015a42760a3900d18d9426e6088c170b12125633d84948f1702ec3c550998b12425e3928d02a12b1b9422e84370dce10ac00f80ad015e319c661908d039e016482c905f016e1d9c3eb8777017632f483e8c73211e130c04f81a9212741ac0fec0ad015e319c62d81cf00b207f2847c0af18ce31cc0568c5b039e016460481ad0e4a32e40fecc39029a410c1f381fca0fb07a4835c7251971417e192907c886f423482c80ad015e319c66181cf0192031c06080590e1a11fc25184a7096a3cd42548437197a32cc1968159016d10de207801f005200ac8469059015a02bc6338cc3039e031c0608059064a02dc21b81590e4a33c20acc7670fae1ed43b187d90e9a103c0158059006e01b422f829702b110de05680af18ce330c84681cf00b20c9405b87670fae1ed43b187d90e9a031c060843703d233ac83580370c6601b414b828e886f02b40578c67198642340e78059064a02dc3b187d90f5a1d343ac87150392417c63c8c03006e10dc047806b0a523fdc0a28136a0bf0c9484680ad015e319c661805920be31045ff8c31006e3eca82fc0ad015e319c661908d039e016419280b70ece1f5c3bb87630fb21d340a68c8520be3182846d05908ba02bc63380ad039e135c26a874b18da32f43a28d111e6a33840f48c17079e321c62981ad20ef05340fe5059a0b20b5283ac4a7196d105e1a48cdb03ce320a16ac0af0192031c20b82d5197e07bc0048c3b199642142aa8cc485ab02bc20b80c9018e1c3416a8f61199e1ac48428cc5099e41dc66342d5815e319c20b8caf064a02b462e83cf1986073c06480c700b21c3438780b70eca1f6c3ce82d5198a3af46639085199e415633d8b1f04430b842c58221043e1b52246c325079e004c00a818b091a0b8216ac0ad015e319c6618417195e0c940e78059016e1d9c3eb87b501921c3466682d508be103c20a905485ab032406386330c6e0b527c8c40718e933ee0a68c8581f20e4c0a14417815a02bc6338cc3039e032406384170d6a1ac4319864f0d6e41d418f8c8503d23e4467d908b1a1a1554628508b85723e9a67dc0ad015e319c661831f039e016405b87650fb61dfc0648c6319f232d46228cfb079e03e415c818b1e42162417b8fd719e53e46064870d211633e42688f90a117032438684d5099e41dc67f4c85a0ea0c7c06480c7082e1ac405786b50c9e18cc20580ad18ce330c0e7870d190a31ec15c8fa7099e41dc63e4fa780b23e9a83ac417015e032406386b50c9e102c1a4907518f6320c83dc555186541d62058349082e02bc06480c70d6a193c0f39071987a334c836c55519b541a62699068882f016405680af08160024633905d080a105a835c0c900b2) (q (ReplayFast.packedGroup 6 0x1a7c1f48745064e31cc61c8f8b029a0abc0c387810fae1ddc62042af815e319c34f9059018e032401783e90e8a0c9c6398c39029a0b540e780590e1e06a40d68c091f82322c01a82af00d21d343ec877318811a7e82c80af05aa00bc20c8185015a319c66181cf00b21c3405b87650fb61dfc3de8f170e8a1a7c0c3801301f2311461c8ebd092a311a34fc70d19223af416a8f1b015a02bc6338cc3039e016405b87650fb61ef43b187d90e9a061434f8c3318fa054c78e84948d3f1c3475e81a9015a02bc6338cc3039e016405b87650fb61ef43b187d90e9a061416a81ad0d3e053478e849518223f0480f8c929e3b0164035c00700d532460d4802f05aa02b40578c671986073c63d8c45035a303c7e0901f19213c6e0d480ad015e319c66181cf18e630e40d68c091f82407c6454f178eca1f6c3de879d0efe330c0e7870d1e2e06240c380130eda0f3c6698ce11d7a125466a4f17839e02ec38681a90eda32cc78b8cd318ee3af40d581ad19aa309c606867b0096124c254809e9e2f1c3438783cf04662c7c75e83ed8e4a0fb2659cc8719c23c741e782f30316004416d476d991a32c216fc76d016d061601782d5015a02bc6338cc3039e032406380590e1a06140f381e902fa0fa40ac8419016e1d943ed879d20b20b7c75e84810f0a1e1e3928cfe8f0b0f3c110c67b04411cfe6278589188d120668885890f590b7e67e872519f1061601780af039e0324063870d196607bc16f83e9030a1cfc1a48ebd210a3ebc1e7875120ee12023a8cc5309a6311a1a4c1ef005e02b40578c671986073c63d8c45069205343c3473f98ce32d4842849087d30fa4192832719a6421467043e998ce32c465a908520bd061616f8cb303de00bc05680af18ce330c0e780c9018e016438680b70eca1f6c3bf879d06923af484281fd07d2061400880f905c23ca462943e999660b7c0fe87630fb21e140f781cf0e1a0f3c1f48c7683fb1d9c3eb877703de02bc6338cb103fa31ca1a4cc45196a334c07c904885bf06041a480b5086e0b7c240d069190d0b7e0578c67005e124405a818103520b540568cc3019202ec02c81ab035a0b7c2698fd7188e30ac608814d1f823c6c64982f3006a086416d879f0fae1d4403542df835a02d40bf81810e1e1eb478e8c1709161204179830d161a0b7c64c8f730f3e19e63eb873e89233fbc2698cbc886f06a401782d5015a02bc6338cc30192031c02c86b5210a31ec6228cb5035a05341198c0f0f3e3f043eb902f1e810d2665981ef015e319c78b83490733417c84a4349996607bc78b8181035200bc16a80ad015e319c66181cf0176016438680b70ec61d943b387d90fb61f5c3a6877f0f3a1ef43bb8f2704663af41cc8c87069231f4246867b09220b7c254808b05e6028c6014399830206a40f7802f05aa02b40578c671986073c02c81ab035a10dc0a690430a323d9483d86790cf60e6466a507b829a02b40578c6719860164170800500d53d961c78ce10f5a3bfc33e8398886f30645ff8fc1086d08ce0d48c7b035606b46148c0f1f823c6c1198c909e4f02b40578c671986073c02c80b70ece1f5c3bb8c731872053483190429e2f06a401782d5015a02bc6338cc3039e032406386b5210a31ec6228cb519a606b41928c0f1f8240bc78f8c90996700bc16a80ad015e319c66181cf00b21c3c0ac841903e241643a28327016e1d9c3eb87771966313c7b28c82996732cc0578c67005e056405681f120b21d1419382d50832330c0e7870d0b123c9c75e8c7d1e2e311a793c02f015a02bc6338cc3039e31ec6228f17829a3c9a659c0ad015e319c66182d5005e10640e7805902b207c482c8745064e02dc3b287db0f3a1c340d481810b9632cc67c44198192031c386902b20de33e484384189967320c75e81ab035a33fc6168c130cf63c6c17982de8f5b1c3478b417d8e1a334c66d8ebd0b1233520accfef0b1232e2017c0ad015e319c66181cf00b24164846802f18da316c3d68327016d00be0179059015e319c386870f20f605f40ac8b1f196607bc6588ce120fa40a633d8cd499671c3483d817d0e1e056458f905908ba02b437286df03e21d1434e86531639056683d817d005e073c659815903de0d2483b8c3c82b341ec8469059015a02bc6338cc3039e01640ac9093016d0566659907b02b132ce83d905902fe32cc0f79093205141ee017908e82fb05f4017908d20b202b40578c671986073c02c90a3214a02dc84c907aa14b02b40578c671986073c02c87630eca1f643ed874d0efe061c00180f91866057c03550a382fa00bc8469059015a02bc6338cc3039e01640ac80b7212642660f7909599620c9c6705093815e319c056907b83e241ec3a24159805e073c38687630fb21e140ac81ef06920fa661e814d07d105663b387d70eee00bc05681cf00b21c3c0f88cfb02b23d960a68c419eca410a0acd08d015e032406380c10e1a313c2c48c47094e056420d8c40a0fb02b40578c67198642340e78059005e41646708cb1064e02dc06480c701821c342538159083633420bec02f02fa41f4847c1f303ce105c841c555187941f665981ef20b232cc3a280af18ce40a483dc327187241ae2aa8cb8a0530b5405781a9005e42340568c671986073c02c80b70ec61f643a68cfb035a1a7c2aa8c131f82325480fc2af1e3d) (ReplayFast.packedGroup 6 0x564358448b869202bc040805919fe161c18c8335067e0d0419d8ccb1952336c65c80d9043a0a840ed863519f21a7c245901a8d3f016405b87630fb211a43a6877119d518d62678f690c7634322c3c4e1069233fc0578081005e1ac43638ccb0306343465c8f5906360ae406c86b50c6601642408cf9210a32a410e8f9b1ed21e5424587d70f3e0b82240c0d9099e422a035c0590e1e319c1788ca9044a0ca40358c94869302040ee834906320cd419f8341090205f465f8c9f0b9a3372240c34906760cfc19a83190196161c2c481dd01021c3431a8ebd09463cd4253840f0d3e1db427d80590d5618cc3a08ca3198a0a84240474180b213543a087508edb03640688c0a8ea3016481c469f8b1207740408059055e32bc7f78c9b01a200c426a82a11f3d18d619d833f066a0c6402c8cb7198e329406c821d054234042e68cf308d2339401b806d0e9a1f643c88f9b04e618d41cb45cd81b2135431d908a8903087435586330b9a3da220cc2a11ed10d262c4802f0e1e120427086b108321c341a444818b1200bc38684e10d6208cc1a4c4a7004a0562119c02f09c21ac43638233019a018c032900883071c3c1788023030508ce66380ed03fb102463e41598e1a056425141838e261c3c17682f1019a08940fe40af815e060c06183410466336a0c1c02f0e1e060c1ff8cda83071c3c1e782331972008c17840af8302060c0408059015e120418c833506820cec1a48cb1208a32fc068803105ee3ec4046448189c200bc38686b10902128c2538503092300940664481815e1624017870f08330ffc66a40af8b121c3438783cf015e008c01280c3018a0bc483a4233805e1c4c38783cf19720cec17682f1044a138411943e9843a0a9479980b682b3140c06640af8b1200bc389870f079e02bc0ac833b05da0bc4112818519e61374119c6b1019a1b1c0fec0e3062d0616387833b05e200ac38684e7094d02be1e785890302060c040802f00b21c3422e84d5015e03b427080ad196e0abc25180d100620334254808f06323ec2057c4d508ba162404080590e1a13840568cb718e60abc25180d7006212a47d98319063e3072056c4e10dca1b7c633833b200d01ae05b829b006a3e1a017c0c7019202b401780d901a201ac62e8c011e6a40ac84f406b805e034406c80af0192031c386870f00d6079c0f481851fae07f411983e90832336c67f8d11079e1cda20cc3e903fa00bc06880c9030a3f5c03581e70e1a1c3c20c8b1f09021c94814448183fa1c3c3868419018e0324057802f01b20614119806b18a615442e38d0b0bf22c6a20cc3e900d6079c1e78c3d0832154466b441980d6079c0c283e9079e11bc66943e9818e0324057802f01b20614119806b03d2079c633876c84671ac484286c7198907f601780d1019206147eb806b03d2079c06c80c702fa07f42408787030a01ac0f480c7019202bc01780d901a207f42408c6702b2079c0be86df0cf63c020fec1fd0d61061603581e903ce00bc06880af18ce1c343878233030a1db420c83cf163e10dc33d83e905a910de8508d108833420c66d4185846601ac0f481e7005e034406c834907d20b542c4818519950fa6805872507a33cd460942d58f0e340a0c2c0af18ce00bc068806b03d20abc0f38349079e0b5407c8233015202b466180c7082a16246888c130cf6061464a82bf20610d2666d8c0d0b12418216ac73f1e6a2ffa157ccb91812162460d423380d607a401780d90192031c3588fd50d8e155466541fd8d8e302c6658f351fbd01ae01780d101ae02bc63380670e1a31cc6018f3518fa01ac643867b046631ec0fe83e5082e30cc2c4815311b611bc0bb41fd805e035c0688c031e6a31f40578c6718e601ac643867b0e1a1c3c63b81fd079e104c58f8c79090a130c5864233805e035c0688c031e6a31f420a81fd07ca33ea0fec02f01ae03446018f3518fa02bc6338c7300d6321c33d80d918ea02a40568cc301821b7c63b83cf186603e40c28c1f18dd061602c803504321d1c170406b805e035c06480c720b61ac2017c0af015a0324063870d005e01ac6318ebd210a427a035c02f05aa02b40578c671986073c06480c700b2061403581e703d20fa420c80b70eca1f6c3bf879d0f7a08cc842870d04663af43b681fd091a03e40c583cf07a233547c7849483fb314c0fe8ce08467311465a8cd303fb03e41e7818a80d7061401780ad015e319c66181cf0192031c02c870d0e1e0abc0f783e9086e01ac1a48ebd03fa08cc3bf87db0eca02dc3a88faf079e2c7c83b86a1190d08ce0c3818901f20f3c61e41fd818e0324057802f03de0fa40568c671986073c02c849103fa02da035c437055e07bc0c2802f015a02bc6338cc3039e032402c870d0e1e1a7c03582331d7a1d447d780f9079e2c7c0c586a10f02321c3eb814d0eee41cc821423398f61d2c0d68fd680d71a7c21b80c7019202bc01782af03de0fa40c282d5015a319c66181cf0176016438680b70ec61d943ec87db0e9a1dfc3ce87bd196608cc75e848d01f2062c1e78c7719aa05340358494891b30f4623848d092908ce66983cf04651a7e21b80c7019202bc01782af03de0fa463384911e4d10de06380c9015e00bc15781ef07d2319c8428cb50692334c1e78436855f061401780ad015e319c66181cf0192031c02c870f20b2))) (q (ReplayFast.packedGroup 6 0x76c22e80ad19e333c46574f4f8e1a3d3a80fc06d000a406280dc725195140660408059016e1d9c3eb879500120a84139838f04ed402e3da802f03053d7634c8b9c9e4f32fc6678725199533c6040805901f6424405b87650fb61dfc1698009209e062c07c8c3a8f6b020402c80b70ece1f5c3ca87650fb61dfc3b187d90e9a002464d8cb1054201b4001800503160f9c139476b9996155461d47378e1a2e8c34e8b9e81f700bc3b58063066203ec2668b0c81f703ec7938f5f1f123dfa07dc76b066200bc38783ff01f61dac1988c6700c600240178b0d0cfb137c27084850bb21c9439b45d989ba334a242c4e109ba33f207ec4dd196903ee3b5833101f61c3c7ae40fb8ed60cc407d8063005e2c3207dc76b18ce020402c80fb09c20e6405b80fd09be336a07ec7650fb61ef4270876b18ce137c15740fb8ed60cc46338009010200bc02c84e1073202dc3b287db0f7a03ec658869f0922402466a40fb8102016405b87650fb61dfc05f876b0662018c004870d0e1e12141e78b1f0f6a062c3928cf101fa03ec2ec90970cfa1b5267cc6770da91cde386870f19f232e46888ebd079e1cdc67f42af801202046888cb9055e33fc804c41509292c6e386870f0b8e2c6a242c72509093dfe0ed81dd19b53d7601783fe8ed700bc7ae876a907f3dfc05b478586463c923b5c009005e1c3480380ef0ed613340358faf107e40d23b5d007005e1c343b5878519b51dae80380ef0012020401780590e1a1c3c0ee900900d640cc34f80b70eca1f6c3de883f19a6019475e8cd5019a0cbc3b58cb0907f1a7c64f870d0dca1b7c387845d0c7e197441f8b9d163a033434c832f173e32c41ae82d9146540268038c9f0102016426d84dd09c2335466990330d3e105431f8fa4983f1c34266802f0bb6307c3a5500780123f7e36f83a704ed3f560778f989fa72c7c0c5867d01fa03ec36a4f9f8fb61ef27ccc32f01993e3e02c80b70ec61f643a6806d000a3da21b2c36501993e2e027809e9f0f326c2c38c069ee718ec68a4f6b981a161c6584f6581de33ea7b1c02f0e1e3e0a7acc70d1e513d0622e90089e671b9436f8319200d3ca67528c769e4f05ec7e94f1d8666124278dc70d094d3c5e78a80cc96631adc34d8b309e03279434e89e896631c3c7d68b309a1b0e6c685c67b158133ee031833101991cf6386873c99d71c347528c730b0e300a670ccbd0b0e305a637c6e50dbe31ba110c79d0441333619f815899670cfc8424325864a177a64ac0590c663da415082a919990c9627484ed19f908861e7832501020882648c04d014931e6150901898df0cd48034c418e1a139401785db183f13e42514c1d805e1c342ef4009905a002260dc02f0e1a1d7c65142ad8ec61f643a680590e1e0bc41128c89006a0ab40364c1389d22c3607780cc8537016431f829b1ed120b6017870d0f0b137c2ef475f89d2177a242c7670fae1e5465e8c67195a0f9481980590ebe0a6c10b82730736314a1f4c39b1e7902be22e84cf015d0f4618f83291939060e19d8182872f1c3401784ed0bbd02be0568cb680d70cd481540098e1a02bc2e583971d7a33e403583d1055e336c00481d119063d7c7c240099a220c9c26b8081005e016438780b70ece1f5c3bb83e919520cf400484031ebe0e3c6419067189d0fa619384d70102016410e83e90c7e1e147b442af87a202040ed82ae87a303441e842af9a220c9c3868ebd19f2135c02c80b70ec61f643ac82af19963cd426d878718250abe3868ebd1a2233e426b832700b202dc3b387d70f2a2c34688832719f20164654821d0c7e09ec1cd8c4e80d702bc2e58d110e1a0e5c75e8cf909ae020465c8c6719520cac31f82af090a336c0ed806a855f172c65c839701b20abc1978cca80d7319c654870d1d7a33e40358fa70f0b0a84665406b865e01aa1cbc0af0b96344401786e50dbe1c3c67f8397019e035c06c80d11906332c6098f5f19b6161c65c867b079e20b43c28331019a137467c86531a1a2cbe31b8b2e8f0b344465487850c7234323c2c6e50dbe1c3c32a8b2e8c7b18fc5974587865e414a1cbc0af0b96344467f84d3010205ec01780590e1e0e5c66d848519720c9c2c38ca9067a00242018f5f071e320c0af8f631f321cfa2c3c0af0b9634442428cb9064e3e141f4c081005e016438783331ebe100c641838f03a20fa2242c02f0e1e3daa1cbc0af0b963444269808100b2076c19680b70eca1f6c3ce839718ce1e1465c4397815e172c68884d30102076c02c832d016e1d943ed879d19520e5c65c867b079e087417043978b9632a40578d1109a602040ed8059065a02dc2c5848519960a841cb86b91a190e5e19680b70ece1f5c3ca870f1e420bcc17782151ed209cc31e8396890b1d943ed873b0ec61f643ac85cb01020164387832f20a60bb41788c1305e608540188587011a12140bf80168f0f0bdc3c34b0d805e0cc4248478b89fa03323c3c78b0b0d1d4605f837089231c3426d80ef0922129a3a0c4db094d1a7e3a28ce08c6b01646568ccf19e20a843b842af805e1c3c06780d1055e0bc40118f748b0f00c4048448b880a331a1a4c391194902be040802f00b21c3405783490916139c0c284a71972106c67580371e6a304c068815906320cd419f8ccb19520bdc10e82a105b601b47f0879e82b3139c38684a7004a) (q (ReplayFast.packedGroup 6 0x3234281867b18fa3d4c608429b899a032c00481470e1e31b462c8c65201a0214625858705e2315c600821501a20a6a0acc4cd0012051c02c8159010602dc3b387d70eee1d1433d8ca5188e1764615474580b2314c61785d91959056626680cb00b2019c0ac8c9b187202141cd80b71f023f9a39ec3a3205919f60ef8c53188e18d633d8c388bb30e6c7f24503990e3d4c60b4495997a18fc64d449389ca100a246c009090731b4201c72518d10fb636f83a305290e5e31d8c6a84df3d340d3802101fe033407080eb039908ce3d8874c80d7138403540fb801200bc386870f18be03ec6584159801200bc386870f18ca32dc07dcf7b034d004e0ef81e3189d004665b8c4b192500260178011019e004c0048f850682138478b40098026004406880d70156029c0678009010200bc02c870f06663d7c78e840318fa300c1c785871e2a033463984dd09c231ec3a290090f7e1f5c3bb8f191865004e00880d901ae004c0ac80fb005e0024009870d0dca1b7c119806306621244137869f161a335426e85d90cf633743298637173909be0178009002208cc198849101f6033c386870f079e2c7c67d84df07da00bc0088013019e08cc67d84df1a2200242798b1a846703ec01780090022034400980cf0e1a1b9436f9007181a1a7c64f8f3519aa19ec420823309ba033413789cb06be2e8c34d8fb88467327c34f870d0dca1b7c32e8cd30c7e2e7207dc01101b2004c06b80fb02b31cf479340fb8022034400980d719c233ac7b5900718ce1e8465c401389c201ac00880d9001232fc13b802f09c201ac00880d9002632fc1e7870f00121c340678829019a0cfc81b401181f600447c28f63002102be66384d11995004600880fb00121c3438780af02b241bc07a8233079e2c7c3508188846700440ac906f0e1a3ebc66d8ebd183d05660578011099a00bc1cb806319660cfc0ac823319a6133c66a4233899a1ac4017815900121c3438783cf04662c7c24180cd0a062c2a1cbc011099a00bc3869007208a0b6e2ef8cda815f004407d870d015e41bc07a82ad09ae134c1578ea5183e054475e840919a90abe3868f96855b1c3434f81899a223a940c3c409190d03d67b08cce815f004407d802f01ea02bc7f784d1072e32e2057c4d5015e310465c40f5899a060a009c183195d004607d80111f0a3d8c008ccf101f6002404080590e1a3ccc1568c6720ba02dc3b287db0efe1e743de86350ee20abc008869f19a63af466a867b092a124c00980150952061c16e81a905e60bdc60680e30145004633e905d1e6602041e7818b0312004407a80f903520b6c17982f705ea3f5c2468b1c855f1dc431a8f330102016467880fb055a319c82e80b70eca1f6c3de87630fb21d64004870d055e1a7c8048cd51e6a136c3c38c0c855f1dc431a8f330102016467880fb055a319c82e80b70eca1f6c3de879d0efe0024017870d079e062c0c48013002203d40d482db05e60bdc17a87b5163a1c942ef82ae963b30bc60b8c9900a230723dac081017e137c26d82af21361c9404e8c2f00a232623b8ccf1055a319c2028cb08c6b3ccc040805919e203ec1568c6720ba02dc3b287db0f3a1dfc19f86350ee2138435a8cb30c66334c8458cdc8ee30cfc0318009010200bc1e7818b00220b6c17b84e102b21ad406682330c66038c60a8cb30902303a31ac33f18ce138435a8cb30c6632d48458cba855b0ab4799808100b21ed481980b70ec61f643a68cf10ee20ab43da8635195a306c80d46359e661ed48198cf10542020402c80b70ec61f643a6901e855b3ccc04080590f6a40cc05b87670fae1e543b287db0f3a1dfc3b187d90e9a33c422e82ad0c6a0f3c64f869f054218fc7cd46358dbe1b9432e80fb00120204386870f163e062c0c48b1d002203d40d4869d05b630bc31a82f305ee014c60b8c1d81c60272156c6df0f6a1b9422e865d20663ccc678800901020164386870f055a327c658869f054218fc5ce8f69042a1a6439bc2ef05e63c82156c7b51e66020402c9033016e33c439b8cad19360ab460e901a855b032c156473780121ed436f86e508ba1974799808100b240cc05b87670fae1e54678870f05423dfc7e187370d6e3c84179827705de0e3c10a82728e6f1b7c372845d0cba00243868fd30c7e3d7439b4fd3810233c460e8d110b9a34527e1c45d0e1a1c3c65e8feb0c7e0fcc58e4f7f8f6a3ccc0408059206602dc3b287db0f7a33c438780cb09be3dfc7e982f09eff32f43d082ae8f6b3ccc67880fb010201643da8f7f212202dc3b187d90e9a3f0c3b8ccd3193e0a84234877119a13f0e0408059016e1d943ed879d0efe33c400483cf0316062400881a905b60bcc17b82f51f8631e602c80b70ece1f5c3ca8c789eff138407d802f1efe060c6584f7f9e66138467880fb063e402a799c1db03a23d647bf47b58f6a03ec8488cf10012020402c80b70eca1f6c3bf879d1e66327c1e7818b031200440d482db05e60bdc17a8fc3980e3f0c6444f338ece1f5c3ca805905423c947cd838f0c7609dc66e47b588ba33c427080ad1e6632c40ed87b49fa7085480c4cf181f633c47c28f6319e303ec678882d1e4d33c607d8cbf03b63f4c6338cf09fa703ec2708cbf03b60024040802f00b21c3438783d1016e1d943ed877f20523d3c0c18caf209e3f4a814c0fb197e) (ReplayFast.packedGroup 6 0x1d8c18e808500b202dc26684d105b5004e01780af002633343868ebd08fe0024017870f01ea1eb463181a70052129c27282ae81eb1c34017870f01fa0024017870d186203d42aa85df18d103d6004849318d9004e05780f5002613943b640f581f60f4438680af1d7a11fc004802f0e1e03d47a78c63194603640d382a101fe1e8207ac0fb015e1c34017870f01ea03f60d380290e8103d61e880f508fe002402c8c6d18ba31647e384d701b20a847c78739001a09d207ac70d1d7a0024017805909ce061478d802908363c0c6308c5d18c6316462d803701b20a84036874d0fb21e441cb8f9a815f00240a380af01ea319c33e80af01ea319c14d870d0e1e00bc0d380ff01f61244004814702b2417c07e805903121eb46238c2b196e00cc0a48083055a02dc8378cff1d4a10240a842ad80b226a20c4c0af01ea319c14d870d0e1e00bc0d380ff01f61244004814702b2417c02c8085055a02dc26884d303110ab6004814718ce060c02c87630fb21d34156867b0806308a156c7630fb21d3402c8403185d03d638680f503be07540098ea5186503d607d80af01fa40cc20c870d0e1e00bc0d380ff092203d43bc8f4e81eb02bc81980fb08321b7c1d3848106b203d426884d305590d6679182f3010a1c34387802f034e03fc0788f4d0352124402c80b70ec61d9c3ec87d70eb21d343bb8745090a0d648408c37184202340a48c0700d20c1c7fe4359810a016405b87670fae1e543b187d90f4e1d641798009028e0a841ac869704ee3da413c8489000a085c1cd8091186a0c1c5ff448580b230ec61285d919391206386870f005e069c07f80f1091a1da220cc00918da0a6c62e8c6518b20214269841903be30c220cc2a101b200240a380590e1e02dc3b387d70f2a30c41cd883f04e61a5c10a873681fb02bc07e8c67105a00240a38481030641ac33d8436830718d46294159998e32bc33d8cce81fb03f400984df0ed903f607d80af2066060c386870f005e069c07f80f1004e12440ac85df015e40cc07d818309221c34387802f034e009c07880ff02b2173405780fb2066060c242849108ba1d2c07e876b1e460bcc20c4485810a1206623855519fd1066150845d0dbe1b9432e8059086e3c8431f8fad07ce20fa07ec18309221c34387802f034e009c07880ff02b211743a5805901fa32342428cc7010608747e6841882b31c3c06582f102b1060e22e874b00121c346368c6518b2140c31f80850012317415080d900b20e4441f40af801200bc386870f09c212040578063067e32cc6318f4d034e033407f8786815f13843b684e1005e1c342ef80fb09c2060c0178f4d09221c3438781a7004203fc3ce833b07a201640578c9d1936420461b8c211952020c0a48fdd016e32ac3b182b91e9502be07d84e10902060c0178f4d09221c3438781a7004203fc3ce833b00520f4405782a10efe1e842338799188e1dc461547a1988a1dc46144799843a020c02c8633192a3e6c2688799189e30b43e2839b02923e4a057c0fb198e331404280af08cd1e7601780cd0f0f1c543c3477f98461dc461c40af995e02bc10e8c9483070f44004802f0e1a319462c85df001200bc0c18c5b010a317406c801318d23e7463c448189c200bc38a870d0e1e12047a681a7004203fc3bf833f019a1e1e07680e303991dfe27084810eda03ec248870d0e1e00bc0d380ff07a23d0419d80fd198e1de66528c4718560a843b8c39b02923cf23b6c02f0e1a177c0094491805e035c06c8f770ed903f620a84cf010a0f440178059016e1d8c3b287670fb21f6c3eb874d0e761e5407e84910b9b3f6c61b44918e1a1c3c01781a701fe03c402c821d002e00cc6128c1905420e6c79240fd8e1a1c3c01781a701fe32bc6118c3901fa326a240c4e101f600243868c5d18ca0c7c0428491067e1ad43198c6b0902140e0ea80131d4a3152248c0fb00123174017870d0bbe002462c8085063e004c63485cd18d5123e14b838f0519120e848905d195d100e019848e81fb05247e740fb8012051c017870d0e1e01ac07e8c5f0d3e069c01480fb0cf609be3a08cd481f703f407d832f196103f6035802f01fa100c633833104de1242201c0fd001200bc386870f0906100c75e84a718c600a40d34403890601ac81980fd005e1c34201826f0bbe140a3b4c05918a632f465681df07361d143bc87d10f2e3c941548d148a070cbc0098485091a0abe39282ae891b1c34387802f034e03fc0788009028e016404284d30cf6326c6118c3902920e6c0a187790fa21da405b80d701a231cc7a98c08890b004c386870f005e069c07f80f100b232f46888745010641bc3bc87d10ed2121405b4403801200bc6318c6d053601941978c130805120e07e870d005e177c03580fd001200bc386848d094e00a47818482891b01ac07e8009028e00bc246826f065e4154646448581ae0344281426f8e2a1c34387826e8537002484e40fd8012051c01780cb0536319c3b880fd09091dc606580c500d6319c248870d0e1e00bc0d3802707da1b9436f845d0ca512460048147005e31b4248900c8537002426f80cb028e00bc386870f053612143b881a7004e0bc407ec0fd0cf6124426e8cf28ee31374631429b819600bc2488009002601ac81980cb028e00bc386870f0536069c01380f101fe0bc40ac80d701a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1247fb84cb127624f4244893887db1c3422e4325867e1384074806303e20332110c02f18ce018c00486d90dca1b7c389833100d608845f28cd519621a7c161867b08e2334c3298cdd051e18dc1118477191e18ac668861d17790886035802f0662319c03180090db21b9436f87130e1e08845f68cb71a060b0c1e7847119e6194c680828f0c6e088c23b8c930c56339430e8b26844301ac192802f18ce330c386822107da117628285d487db039c161833106e108860ed8c6707320cc403180090db21c3437287130e1e2fe45f08bdb09a619ec1e78b1f105608843ed87650f661f3c05b80cf01a62f4422e8beb09061adc3528bf70c660fb4234822317d218a45ee861d1651120e0048c6717c20f3c33d83310e1e2cd45988bf709060a1414e44838e1e2cd436c86e50e2626ac1b6866d061a18ac594445d89a6002420a845d0d6e1a9431b8bf688bb1c3c4158b350d36117a192c45d064a41c2240c40718f911760358437a1121c9420bc407190d00ee2758cb2805f00bc01d837a805f1c340178cd5082e3a9466d86df0742162464f800917ca1b64386871108f6335c3838cdd0dfe2bac1ca8c3c882f00bc01d901c879b0cec35a417d87d605f216dc43716010abe004818883fb19ec0c3418583fa331a017c03b091600ec0c284050e1a3a940174185880a00ec7c8415188ee132a017c02f1995052638a87130626072407a83cf029205442c4840919050546386870f142a102417b8c0282931c343878c751816332c0d6858912750246004809117c503d68018cae812310245ed403b8e1e03d406381cf0292317c6328c59010a0174194806b213a31b4625858705da134c62b8c0105e600ec0a8809101a61c943c4415180122f64255847718c105260a88325029105460a480091f6e01ac819814901ea1c5436f83a7030a07a40a88c4b0b0e0724238808100121c345ef8bd717f22f6c5ee8bd100ba0e6c269803b035a034c4998fb3091224aa0a8c6df074e01ac0a4847102a10a7633d8efe830b01ac0a48471055d00463878cb700220bb414e8363192d05f6386870f15822ae42448ab48293020407a81cf01923e84637874b2066052466a8c9f0d3e334c63f8415187a03e40be867b19623dac6258c8f0076005c39d87db0eca02dc2aa80d3082d05f661e86df074e327c0648c6f0d3e334c31f86e50cba3f620a4c6df01ea032463786e50cba1c3c0a48ca51a063f341e6414981ea032463790330dbe1b9432e874b1f4202040e780c70e2a1c3c1d382db03d211740a482d31896161c17682f103920bcc10a81850902328c61b8c711f0e322420a80f9035a00ec069801702fa0232240c39b188a30cc61a8bff0c7e034c628829d1ed106160c28fc51f920616386870f157e2b940c0893082931b7c372865d0e1e05240c28ca3193632ac1e7867b165d117636f86e50cba1c54386870f195a314c67e839b1a2a18ec55f8ae520ae06042c381c912610b6e36f83a701ea032463782da879b0e9c623839b04df0fac55f4185873609bc1e78c3882931c3c0a483cf1a1505460048be1079e061207ac1510e1e0cbc1788023001203d45ec80e7019a01ac6368c5f0e4a137c63440f58e1e054419782f1004610640a882d3079a3dac6258c8f0076327c02e806b1f5e335404090330e1e0cbc178821519a6105461e80f903b2005c39d87db0eca02dc2aa80d301e90f363878151065e0bc40118419079910de34e8fd0883303bc201c4dd01990f363878151065e0bc4011839707990f4628c8e9c879b01ac16a806b0dbe0e9c16dc3cd05b609da1e6c6df0dca197438683cd195a328c6548cab0b1218dc57243cd8e1a0f345728fc9086e33f21e6c70f0b12162c6888fc915fe2afc33b83cd0da90e5e077835989be0332157c00917f206263928bf482fb19e43ae40919f6202420a8c6df074e01ac84e815103120abc66a8c9f0d3e30f433d839502f90c96004847117c905f622e870d15ce1d7c0be42af8e1a0abc68187250ebe33fa157c6df074e1174157829b87220a6a16dc5890e7e0e6c65442af879e1c343878ab91582162433d83251a2106260a8806b0dbe0e9c372865d0312335464f8cd30d3e30f431f867b1fb1062636f806b0dca19740a8909d074e1c3c1e78189194a311c6818fcd07362afa0c4c15100d6427436f83a703110ab61f7892683130f3c0c486df0dca1974137829b872630da137c70f0736311462981830c79062636f86e50cba1c3c5608abf0cf632b47b98cfc830b00243878bdf17ae34345fc415180d6427436f83a700122f846588cb7193630e41cd8471029332f438686e50dbe1c3c65a865d092a2afc5728aff079a162c67c414789d6033207dc67b16622cd2057c0e7019900be2c48fde8027405c35640098e1e00bc0048f51015e00240098f84815f002401786df0e1e0ccc7b340138e1e00bc7c18009801200bc386870f0026317c0d3802904de00240098c3d18be1c34387802f034e03fc613814901e2008401380fb092240440a38085015e327c6338cb1090619ec34f833f02a203f40f081d31e52336a07ec05901fa02da0a8c4cd099e32cc66940fd80b21d8c3b387d90fae1d343bb8069091e050a057c013187a02bc0f081d301eb3d6466d40af81f6004c65f8009187a317c386870f005e069c07f8c27029212447e7874d0fb2) (ReplayFast.packedGroup 6 0x1c342d0431f8dde18a216dc6ef0c610b56377862c855f1bbc317429d8de2153214dc6f10a9109de378854484431bc42a542178de60e3210ac6ed0e0907f638783e083131c3c1ee41878e1a16a201cc47f0071061637a8ee883071bcc1c4417d80c639fa004c00917e905b60048bf082c300245f6415980122f8a0a8c00917c1044e0048bda81f700245eb40f580122f4205bc00917b102460048be4811b00245fb407d8e6a1c8a035c1db00ba0e6c821404980ca119a01dc2a101b2121a01ccf37002100be3d587c280271f643be40118022004c2458cd4802700bc0bd86df07464094004870d0e1e01ac0f281a70042004c61e8be501ca00e46338cb10cf61a7c19f803b019a334c276906c807300bc03581e51ea6004c6068f4d0376309c01c8c3d00b6004465f870d0e1e069c01381a9010a1b7c1d186e50e221c4c64f8395053e012465882f106761a7c366865519ba1ae416d4049863a035479282f71941004e017801100d607947a986df074601f40098049012101f62028c3a80d7004480e8011080a3e42024c7150e260542009c08503ca3d340dd81a91ea600243868be317ae3f8c5e88bd3063e016c0ef8039002602343ad87db0eca02dc2688ea517e9004e00482f305ee3c8c5f04011805e05ec0088049052e1dd4161801280930044031802f0e1a1b7c387804903ca069c013873c809300446338063005e05ec36f87130746404c8128f0d205a0c54009801d201e3fcc23d8172802700446338012807b00a422d4011805e002436c870d0dbe1c3c1d3801103ca3d4c7a681a70376009c024803d00d630f45f28c9f181a309c65882c51fe20e2c6478f7d072a01f2035c70d0e1e07940d3802700923d4c0bd90250e2a1c4c009806b1d4a11dc26580f505a901f61c289ee80931c3c7b6403d805e00440bd86df074e4094024803d19a90126386870f03ca069c00d80271e9a06ec7a9817b204a1c5436c86e50dbe1c4c1c58013053601ac752847708e218a42658655191a099c07a8f7d1926340c6088fcd05f2282a009c00917da2f8433d806b17f10046017804902f61b7c1d390250012004461e8be519aa327c63b81d3010a01f414b82c5191e337410b803d05a63c8c1978f6b06c6034c00990330d3e3ebc31c8f6880fb00245f2811301ce018463b8c9f187a1b7c1d387150db21c34388870f00fa03ec2c3832f05e2009c78181a503da073466d816b19ae1c1c2ff83951cf2178c57a40fb82f61b7c1d39025007b32c433d806b0d3d004601786df074e1c5436c870d0e1e00f40898011058a0e2407d8587065e0bc401381a502b2073207dc02f0dbe0e9c03580fa82b301ec38a86d90dce11dc09d847b0a8903ee0bd902509021c3407a84f90baa323433d8416802300bc36f83a7007a039c07d82d3065e0dc427d801081f700bc36f83a7007a0184073811300fa01ac37286e701f608bc23b847108f605cc215814981fe00b207dc03d01ce05ec81280fb09f60522089c0450225052607a848081f71c34387837101f6031c3c141138e2a1c34387816081eb060c07a817c81f71c541b88373018e0c340e68f4c81eb0e6c64d867b19590046008876101230e4c0be4011994a0d240088d008093016c02e8c36807b05ec81280090e1e2fb40358bf90cf62f8419782f1004e3c0c0f68188805f00f41bd803d005e319c035909c807b00bc63380090db21c3436f87110e26012401e8be519aa32c407a8cbf01220b043828c8f06220e2417a80fb0b123e2466d40fb93ea0eec51b4091807a00bc02480f518ce32c466a86df074603ec34f867b012103ee65f8c671962018c389833f051a088c64783111f120bd41558f1319b503d60048be501ca319c03186d90dbe1c4438982c301f605246478315008601f40b6816719ae1c1c1c48c27070a337415886ff132500f6024802f0db21c3436f8711007a044c0ac818505821c142458ea50db20e241e784051996162407a415982260f3c01e80490dbe0e8c13b8f8909161c3c2c48159199640044ca4185807a00242028be2822700bc633803d080a32ba01ec1db009200bc6338cc300c61b7c38980eb00d60e6401e8113058603ec0a482f3062a010c03e8145074640b410a90410f3e1f5c3bb8185053a311c83c805b208506160ed8c5300b632120a4c2c301d63fb2089c0090e1a2fe475282ae807b0124075802f18ce018c00486d90e1a1b7c3878be1058603ec6458149008601f461c814502ce016c07c906320860e241d18c230ee600f41c287d914a629643b781810225052601780490012319c5f080fb058603ac1988713029105661c9873e82930c541b440fb8586018c36f8c0481eb1c343878b210776299a048c69f197e00245f286e50dbe1c4438984710d9a33743298cd30d722f22024c04904424072024c221030a08840488471005e0884048832501ea0f3c02480e918ce1c3438980fb02920b040c38436829302441e7804901d2319c03186d90e1a1b9436f87130dce3fcc23b842b08f6194c314814902b2061e18880a109f217520acc0630dce088c1338483005a3a9c08241498dbe1c4436c8703079e1c542ff8b2303fa056207dcc6702920f3c37286df0e1e0fb432980fb030e333a241c22304c903d663380f4864b00bc1108091067e138435883ed0649012638a870d0e261c3c02280431f56)) (q (ReplayFast.packedGroup 6 0x30c03280630c661acc633cc651c3e386c31b8e2098cb319473086391cc5319631d863f1ce131862c08c6098c70314061806500c61bd410a865b0e5e1ac2630cc5d12721f8262ec0630dee0e9262dc1fb1045316603180611bd234c41548e0498af0c0c1b44c5580c60e92629c06500c63146305865898430a946a247f58fea031406180c100c6085437b87f3080217741f78c20989f0c742c3454d8a9a09d242dc6e9045d1e961ef82f08d4b04ec09a85bb04ed140e00f802500563a1c14d448b90ca0eec42d43578b12062a1a9c4290dd50d36191827a85bb017c31f80850cf6087416e858704ea140c3cd8353091e1a9216ec34d05ba1e947dd848f20a20d5c352434d869e0d3424586a498970f041dc8992988f0f1445a4c4589ce10a42504c41916219844574c3d811606e2315c62b08f930ee2ba8ef89873181430f4c3783ce2c7a61acc2f0d9e19fa296c6cf0a5a188a619c7210392071c02580a09863182c18f44b3811612ca617c5c50b1930b634b8c2b8c0e19fa614c69101360c4a613c44108a200b201ec01b007930962b987c29847013c0524c218b8e304a39cc73900d9307e03d82d0983737441c88dba9833181c36a4c1786f20fcc5ee4c158c061b52609cdcd072a384a608c1411b5a057c6934c0f8af63b42606c6cf042e302e083853498131a1c3914c0780f605d2602c5770715300e34a8728980301ec0bb448b8916408a5ffc6050c412fe6244867e97ef19b43104bf58a2215842984bf18c0a0b645f6c4890d092fae345831297d30b641ec4763899e1d8a5f2c2d90d0106be0d78d7c97c70cdc114828e97c33cec0a14bdf8662088c15f828e97bb0b641e94bdb845a1baa5ecc6eb045a0f8a5ebc5dd017614325e9c5f10bb92f46077850c83c70ca40f18fa89793049c10b4b3581c20c140504b3181d6079c0664b2f81d607a406642e9865e0c0c11282e8965300a45858e87026d0a7e14f8d43054a383214fc2b7053e0ad469d4b278c0a188a0aacd6702aa3542591cdd31baa18e46d94b218c9e0a5258fc33901992c7607980f91aa52c6e02a802c961b086417c8f4696171844560c6f90dd52afe05f80bd0d612ae626b863708bd0db619882c306d92ad63408a6787ca0dce169818886d70dcc05e836a942b0b6434c8e2693eb16f404d81cc939715f42ff49ab9356272c4c9866d154d272e338866b131526ae55989910cde2a924d4c57f07b925f61c98db4927b180c310493b8a221574298493987de1caa495c66f0e0121062d98276907f1bdc416c72f042904fe07f819e827304fc00d813890571a64394482988920a723edc42d0a5d1f6613b87d78dd20c7a3eac51d1df11f4e19c84008fa3174425047cf8a3a09da3e6c2770dc63b423e5c72f0e451f2607180a08f8b17142f347c38b5a14741c547bf880e179a3dec19707c516562e585948f6b147411047b384b6085a3d8c44d05391ebe39987228f5b15c413b47ab88a60aba3d4c25b03051e9e2af85308f471a6434147a1832e0f7a1ebc3eb07ad1e761f283de8f3316c43c747958c1a0c7a3c8c5c70bc91e3e0cb83888f1b113476347898c1e00b22c8c5c50b211e1e307860d00591e1628e832486cb0d741b247838dae1c8a3bfc1f30f450826104820101991df6092838a8ef30d4417e477784aa060a3bac46904ed1dce11282ea8ee3021403f84ae8edf0214041876a8edb07e40da450b8a1603323b5c6050d09164e28985928ed301743dc8fa31e623ea400682748ecf006c13047658b5e0d22382c0ed0e091d8e20a874588be08cc036459b89d207943a2859b0412175a3b0c1e901da0d623afc03701b20ae4036475d8b6e07323adc043013d1d6619a86c70d5f1384357474b8d22132a3a2c59b1d191d0e1c981428e7f0f7410742278dd6089c016860d04d1192e0ef839b02851916322864b0dd51cf6199836e8e77109421186ea8e733ce413a406b873601ac79f82728e6f00d4037470b8dc20852365c4e900911b2636586c90e451c1e30186228e0b17cc107470387c60ffa373c33303de0e5a33cc1ef0cf11b660c1813e8d3f005422f467d863a18e435c86a48cf30d046cb463d872a105a31ac37707a513162dc838a838b038c0e284c5013d18c61a086b28c5f046c121802c8c5b18cc024462b89ba0122314c341028d1766225831e8b9b038c4be45a982ba01a22d3c41f083a1baa2d2c0691e76105a249c72f1d5908f611e84930f3d168e0728167008a3afa2d0c5f30421162e0a6841681fb018c07e458780ba3da22a6c05f0e71152e0e98f1e8a93049c7534547810a40222a2c70f1d85106603284188a070c8c7de44d38dda3aba036c05900d901a602c806880df0164037427380ba09ca16ec08305b9062e040818a88bf017c22f427b80ba09ea13ac05d04e909e602e82788287016c0a1408f80fe023a170c08305c112563eb87c889271f5c3c744918fb24192247c7ab0fa912363d587cc89171f143e944878f8a1f2a1bec7d106f9119e3ed8466890b1f6c3d744818fb61e321bec7a906f9005e3a1801688cf1cec00b443780ba1e1220bc0f900b63d521f6c06320590f8637a8ef687bb1bb438543998dda3ac21c6c6ef0c550a36031828c852b018c14a429180c60a42147c063051d0a4e031829287171bc42a343898e1a168a1bdc70d0b490d2638685a6864b) (q (ReplayFast.packedGroup 6 0x2fc0648eb5012e072c0e4812104213eae1d48ade9f430edc4ec4f9f875224da7cec3a915d53e6e4c983af14c93e5e1ba85190da93e4e1dd8b969f230fdc0c44f89876e24127c3c01900460c4c18a836304cd3e1621381031d6a129a7c1c5b9096a136c13b851f0a3a129a7c0c70f0e453dfe0fc81f511c137fe0fc8dfe9efb04740164f7b8d0a3dde300831e9ee7172c2c64cad805a04d46564f6d877223ba7b5c0c9080121860fc88609ed31a6468fc5cb0e4d052613b838b08360522672c3bb178932f66728d1f0ed632f279dc0c701923cea7b3c3b713d93d8e1e189849ec3007c1334f5d877223d27acc6ed0e621c8a7aac5370a5e0e142964f5395663c7c54f4a578766295a7a8c3b314b13d3e07681ff01993d360f383de9e97081409d4f4789b60c7c21484a69e830f1444d4643878a227a14cc2990c853cfe214841b063d33761978cdc9b1b08b46c64f3b85e200ac2534f398cca1c0279bc3e50f493cd62258c309e670fbc5304f2982221a1430086cf0da20e1c29a8231085a0aba793c3b314b53c961d98a629e471a1436785309e43398c5d24f1f986a2a5278ec76b19853c660bd83de9e2f182c7574f1583f206e2789c25105b53c3634d87269d4f3a9c5c44f03852a0b3277fc0ef06e13bde2e28ec983f217a2761c3f707453ac6167830305993abe37a86529d4f1a6c5c14e8d92d604445c44e7f8d321a745d94e798d321a745c24e718d321a745554e638a2630ba730cd950dd5389e4c483c3153d38860fc85e69c3f0edc1dd89ea9c370f0c4c54e13878623e23e5c6ed0f9533ae3368cea9c1b15a429b4e0586362ac26f4c02301860bc26f0c3a9104d37561db89be87a70fac1e94dd387d62cb26ddc3eb202936de1c486dd0e45365e088893a9b1b08941c64d8b8cd61c026bec3a915e135e61dd83a915f935261d48b069a8b0ecc4974d43874a100269dc3b314b934e612e82ae9a430eec5e34d1f8776215268ec96f02222e3268dc3c31321345634d87289a2307940664d0d87762132685c3bb1771340e3b583bb175d34062ad870899ff07e42ae85ec99fb07e42f64cf987762e02679c3bb171533c60bd8cce99d70d54360447982e611e40b74ce5901e1dac40a4ce18766245a66ec33b0d99336e237865699af2ac466ac3b314c1334e1cf86fa99a3298c1d98ab2999f07e40d94ccd85c6066c0664ccb87762542663ca810ed62a12662c8a307662242661c3bb12c532fe1dd896c997b0eec4284cbb822206da65cc33b0d6132de0f2820e86370f0c4c742dd86360b72317c2530c5d078e02e81e297af137c5eb406b865201aa01dc31d007530d634c8c3486af07741ab4c4b878a312a598c33316612f4e0f48bd28e87077c3a145958a3216522a3c4cf0a8d1eb62d987ac906b16c441a47f98b5a1fe2645c1ed19150db6073836c996b197c49e4b21867e2c82382c1e90e09134e39884d299671c3438781a50052068c06484a703d600420e2c04b0389204604f804f102132c64008cab014132be25184a10a3a32b620d82208f1f128c250802b084e1e3c1774cab803a007c654c2eb01961282427c63f0a9920d60cb837a9067136c25048319022028405280bf0ff2128a408c01f00961ed42524801817a02fc175802b09411dc630386848edf20443b8876e8ffb00ac14a47f9832e325a3b7c07f01061dbc34786870d1a20d43bc87f88edf1dbc03f808310621a4434487fd0ef2213a3b7cca910021a443b78832995301fc0418ca584760bfa400c76f10012fde2c08eac902f08e45fb4811994a207434388170ede2042652c08501061e8c40b47cd8aea1f32412c0270036099a148c2230521196e37c83a48b530e5441240b1829a196a019c39502a60a9407980330b52050c05880a704f23ce403445a980660a943bd8eb71e621d4c13c80a90b511d1615f903a8a9b1d142a6434d843a0d32651c0510279224e1e283bb112506be2188b26835706ac0d78de0994317ac692814b1a3d327e2d9838a96bb24f4310860516b932762e583d099371be43058652921f2e1c2188b608eb703743ad490b9212243c218890a993308941324c978a3a0e2264ac6eb0b4e324e309802c991f15a43804c8d84523b22645c4e50b3a176a105c0eb041608441b4837118e316dc3998c708d5b088c14a46ab8d56032c3564c899a3e054c6c64c878ac215942b38b78990b157c2b1883899070dd436a4c7f8b7208820d8c5130a5d06ae0d881ab1af131f618f8c7b8dd2088263cc69b18ef0fbc3944c758bee05da639c3231f6931c6345872298df03140318061004a3c6c01c816098db182c1c64c6b8de63a7a3c9cf9f0f25196e19483e88caf196c370865698d30fac3954745802a00143a24c658d0e0c7a21cc439090a1d3a631c68f0e453186288852e98b701940308d4d1a4e154c6a44c5987de384a138c2710e1209c462c86f70dea030c06080631d5a1cbc2008c69104a304e1f78c1298b3031406085dc9823055c6904849829e346a3facd21029634722f5c15f02ba054c6c5427190921cbc63080c1018a1774635855b00ca018c0308c5d18c617ac63286c7059e30443fa827118b63162608c145018202e410845eb818203142ee80610bd5212663080c1018a17742ad806118d2317463185eb904a212460881f30bd531ae03180611a72054c6db4c69818a) (ReplayFast.packedGroup 6 0x33fc5be46838ed61dc43418b7b0d2a195a567ca21159e08ec1ba83868f071be41d04597863632a47d68cb1191a0b4c7da847f1002165c3c1877f12da2d945e285b1032e072c2188389020e143c29a477f8ed61a1434189630c02181c34a85b1032e1dfc5e04c3d840e04ea3c1c597063632a47d68c8d05a60eec7da847f0f06248c2d881971f611e0e34186850ed61a54300891f19f216c40cb877f8cba1b8c1c4459786361e0c4008ca9195606a409e8fad05a63ed423f8fed0b2e1dfa400c72f09b612840158cdd05d51dfe5278b6519fe2f122cbc2d31f6a11fc3b585970efe16ac68186850d061dc430086951d5e2ea23bfc11105a61c3c23f87cb0ed62ebc61e87330efe3c8a2cbc47f05a61dac08881f910021c7c2cb8c3d196e1dc4791855b030a06e40458a3e996f1dac38783a915961a1437b86010dd530f65228c3d16b520060fc85e108fe0b4c3b58111035232c44008c8d0e1e32fc65b87cb1aaa29140458b5a997f11fc3b58fb507121b8c3748427197e3f1425084e70cb93fb67d78fe70ed61a0c3428cf90d2a18047574cff84760bfe04582fe8f070c6c6548fad077611fc7da82d319fe32343878fe70ed62a5c2d5876b0d061a1454b8cf90d2a180439987830cb933fe0d48cfe9953009c0148ca89fcf27f45518a771fbb10c47ebc08b09613eb66558f3f0942363475a4fab93fa29dc04581b499ff17841dd8cfe91f3013404f431b8e1e0c6c47c87cb0b3316641f14fa1a0061002665ca571f562a2252bc3bb14ad23e647c8fd709f63eb447c8fa11996246a7d0c4fb11f20c6c7da847f1f420eec7f18b791f921b5c36d86ef17023cbc34a869d0ca62e1a7d0cfe314fe3f2436b86db0dde2a0479786950d3a194c5414f8787522bd2709c6610e0123e627d8e1311f211fc7f78fc90dde3e1c1dd8ff09f0f2a8c65e8a7691f3384c27d8fad063611fc7c38fa11f921bbc47c83bb1fd923e647c89249f433fcc4ad4f8789f60c6c7d08fc907c61b5c36d86ef02f6066c0c483e51fce32ec04383131f0e3f727f3c7331f6a11fc7f387290d2a1a741e186cd0ca60d8c4c64fdd89b60d927d0ce1306363f747fb8e279c4e0eec7d04e13863613ec7d685e11fba3ff47095003817a032c1ae84a10626007c04f4e139fee384c800cf891249384e7fb83bb1c253ff618d8fe29fef0d8c12883109fc707e41f1818902f60f943b6840d010e0d141894fdd863613ec23f8fe31fba3fbe5dc83bb15353f767f78baf1fba2d4a7f9c3bb12393fbe1dd8a971fba29c27f1c4fb08fe3f8c7f78ff1978a32f45b24fef8ad20eec7ddcaa30e020ecc7dd866114c20f141b18aa9050a3fae77a889e9fc70c6c27d8fad08fe3f8c7f58fed92c63f744a34feb83f23f9c0888ccf037205ec04381fd06263f7e1f28fde9fcf2a9c53d8fdd886212c47ee8b269fc70c6c27d8fad1fb60eec47cc91f12321814218861f0cde3f8c47c4fe581c6027a7f1c36306220c4c1278509013d3f7e1a2840c9fbb08c404383149fb715a467e4fd994e629d47e6c69d1e5d3ca6214861499ab0eec66a4ee987522b4218dc31b05ca13ec7748f291f9a3f5e6798a849f9b0b947e68ee905a611fc7eb83bb0ee22e1a7ebc77115053ba63978fcd1dd20c0c1c68f37885220ca794c31b0dde3f2417282e31e523f5c7ec8f810b323cdc5dc4fd990aa1c6c7d98fd89faf13ec18d8f2907763f5a7eccc27063e0b6c214825d00593f5e7d68ab10786263c1288fd386c63f3e1688f7b8eb60c5a794c31b05ca13ec7d68f7b1f9a11fc1698f291f9d3f367e6802910653f461db89b69f9f0eec3b889689f9b182c1c6831f04ba106c75a84a09ef711fc27d8fb505a60b8c172831b0dde3f247bd49838786260a7e4c7330b563e027bdc7710d0a1a0c7e48f7b0c021a541c6865704a20a327e4c7710d061a5464d8f7b8d0a1b3c5568a990ad21f6c7bd4fc7984e0c7a7d9c525033a0e22774c6cd09b60f3267ccaa30ee22a8265ec43109590c6e18d82d309f63ed47d6870f08fe32f467c876b129e3ecc2ad8fc717161f2c2d58b750b8e3ba449c86f715b53f1e2b1850516e93ece1dd8b8b0f9616ac67e8b7499f32df43b88b7b0d0a1a0c30086951d5e33e265ec31b05ca0b8c27d8fad0e1e11fc65e87cb0b5616647d9855b09253f167e287710aba2eaa7e2c55d17513ece1698fb30ed63f147de89449f8b1dac0888cc319fa2d3a7d9cfb31f732eac67e895e9f670b4c65f89571e6f171c79b872a997f04447914cbd86360b4c27d8fad08fe32f43b58cbf0abe25b45b2811119cb10c4666c5110a6932fe3b58cbf02220eec5b28cc3886214da65ec31b05a613ec7d6847f19ca1ccc2d58fb31986156c2ff80ed09b632f46664cc39e3a04446614f1d8a2214c2672cce505a63ee478e4fb39f660f7a7dcc3bb1b2e2eba18dc2d309f63eb4387847f198e0c6c3e585ab19ff3ee454d8cff12453ee63b58a970aba3ee27dec51119af10c4297431b89f63ef438d871f0b2e11fc1698faf0636136c25086cd0d2a0f347e1868319ad3f0e3878b0a9f7b13ec7d983df09b61284012850919993eee551866f131d3ee63b5891f19fa2a5a7dbc5c70bcd3ed621084e309410c6e1b1831b0ed6386a7d9c4fb07b63ec61c4842710653ebe553876b15613eb62d8819707120f8c36e8525084e0b947c084a10e66)))) (q (q (ReplayFast.packedGroup 6 0x2b9a4a0cb991cc62eaa497c9591cc6254a3b7ca3515222e645d28b93047615a43b7892f07063d5429686190da924be5d28c8f1725246e70f8e0492331c3c74f49118f1e2ed2485c69d0e4d24261428782920f0e0c36a4885876e273a400c3c3130d1ffe04382d306291dbe3a3823b070e1b443698cbf0c411d1e51a8e6314711a8e0bd81fc8bc715a4576459984762ffa044c0890b2f13ec11e431b8dae1b6c329423d89b6128a044c08906361a24345847f1f6208f428acb41129e1dfc515423d847a0c6c34586891f62022428a8687129611fc79785970d3a25322cbc687129611fc79786950752250c49445178aaa35a228ac515047a0c6c044847f0a2e1dfc3448b450d121c6466e85988a2f1a1c345871908fe28bc7698a268a2b0eec11ec31b0d161a247d8808913e629b448d808b0d122b3c536408986361a24343868b08fe3ec4044823d12be248c4898941128908f634486870d161c6411e8fe70222145411d8fdd070e1b4436986210a62156c37f8ead16c914560888a20847b2d5c3bf8a40811311fc0448515143a0c6c343868b0d123ec428b823d0e3211fc3c7895d07763b4c4b145178a2a32ec0444515847a0c6c34586891f621454344871908fe145c1dd8ed3128d145e344892e8a2b08f4044831b0d121a1c390871908fe145411d81110ed60b4c1f18cc7070e05ec36981b30a6206240f9855b07ca3ab42ff872b0bc62d4a28ac47f0f1e0eec5aa42358da60e1a044c089046a11fc65e423581120c6c34586891f6208f439087191212044423f876b05a60f8c0bd81b303e632dc1dd81f50bfe288c2bf888481130c6c34586891f6208f404486870e32165c37c83bb042a2912044c76f0d1611fc400890701121e3c488408988621a2c1e4847f022212c404484311e5e1dac351869d0ffe06bc29a8235161a145428b8746920f1a243458fcd143d2006343868b0f1e28fa11ec31b0d161a247d8868708fe08f44008907143a1a2448c868908fe1dac1f782d307c605ec485850514e1241e539877f123d200611e831b0d121a1c23f89071002295450e8a5c900308f418d868b0d123ec423f89f1143a1be43448fb50d0e11fc4008c45128527c6344868714e6247c04586890d0e2b3c5394907985608f618d868b0d123ec43438719079211fc4838a4713f227c411e8ed313fd3f162e387269f631c847d6c6830f7930ae18d86890d0e11fc7d6847f06363ec423f8c2a9f631a24343869d1f5b29d450e8aa092871be43448fb51285291e345868713f21814523867e9e970eec49b470b8e160c7a79fc46b0cb11e2616d838d08ae1e22513ca271f9a28a224ac4951f513cde0fd85ec897b16bc7d98499032e1ef41c486e90a8a0f7c1578339097a115c17581c9012a008c61b4f23a02a2a7a6dbc70f032e36da6a1c68505a61ef46704095812a07247a581ca9a0724ec5dc431b89f60c6a67fc33b031133e6533872886cf0d9c1af80cc99e732341d04ce58d3a2a62485c1f90eda0bdc206459987522b122cbc3a914110c6e2cb87bd0b320c6c48d890b1952252a485c47f129e1e3c4a68fb51e5e1a541dd8cf312a10c6e18d8599121628ac5a08cbb81162b3e23f84ae921732a42cc831b08fe242c23f878f159e32ec79786950efe3ed459f8cf3168932ee7da8b8116f61bb426d84a1084e10a47e18eaf19762b5a567cfb508fe289c5178a291e5e1bd434a89439e6e194a485c3bb13e61dfc53645998b2e1ef418d8599159e242c4a28913128232a44af4941847610c44a0896d0c461b3c301852f12ca156c0c249418c461b3c2af852e921732a4485492f8f1e250a485c31b0b2e1ef42cc8acf0776242c7da847f128228744b1878f0dda136c4ae84a10dea109c2148fc30ca624bc65dc69518ed25067da847f128e250426d8f2f0f1e128434a894308523aba485c47f1212242c2564acf920e32a4491847f1232247c50ec4310ed612c417c81ae8b3332a418d8599143a0eec088847f14421dfc3878b5716ca2b3c37686f709b612841a9c42706a528865108ce51481287623f8ca91fcd166665485990b2e0c6c1dd8a1d022211fc65d877f1f6a11fc3c78b5504763cbc1c386950da60dd429884db0ab61284756842916c22b4437c865296ab2d6c7698b5499bb1bdc10a4cbb82221ccc39783e302f632ec0458ccf16a528760888cdd08fe287465e8a450f1e3b4c51f4a1d9f6a11fc50e8a231e5e1e3c34a8a1f19e73cdc7574cdd8e661cbc1f18cf11479331e11d8bff070e1b4c65fc6ff0a6132de0fc8a1a8b331664654cf3f10651e3e303869d0cfd16662cb85990f1e1c3c23f8ca9197a29ec7ec8cab8e5e3b4a654c7cb154d1e3e2cb85990f1d08f611e876a8f1f0c6c3c748019fb23cbc34a86528f1f11fc40083c90f1e32a411ec4310c0a3cbc19384b1035e187c045808904322c34337823c99531e3c23f8fb51fb23cbc34a8ca90cae1b3426d80ef094233ec213819b071132a63998fdb14e11e3e23f878e90031dac3c7ca7313f21dfe04584ae8d0732343c78197019603241c483df0dc6350a2cbc31b19523eb438785970d0632ac3bf894f0b621f2c679477f877632341698fb508fe20043bf4cab8636246c2d884db0f1d1a0e2cb831b19523eb41698cb7195632341698fb508fe1a0a65bc47f06360b4c6548fad0b2e331a655ca2b1682) (q (ReplayFast.packedGroup 6 0x205e38786f90dd6143c7b947f18dee32da3a3c3a9077222b22cac3ef0b2a2b8227fc57909fd167e1dc88e28a2b1d1c258851513f2248c4a0859f1b2e244a2cfc4b113f214543a389231282253c11d8fa1125e08ec73982d307c60ea41dd8cb502f6167c7d589031266254c30088170c4610c43f849038222333a3f8c6f703361fc44a289651206126414283a107ea1e2a497c47f125e04441c386d10da61884298866b0ab63c841cc8f46929f365c4af4941976e28e44ac8bab0776044411d8bb9070e32d43698bb1149a14c2491cb8916ea28ac4a78b7d047632d45c181f906a20ea42068adb1baa0f94484476f820e07cc0e3474792462d8c23f84b113f214544918ce5148e1d1c4a0823b196a398c5ce876f1cc60d447b581fb11b635f62c08398948f2d8c5234ce596c611fc73e8b6a96c7065c4b5ca1f07bd248e258851517560eec5dc896b1afa109c214892292d728e411d847f19ca2edc4b58cb5176129362ad839892d71bd42de81970f7a12641c48c8d19721ba432a45159f3e2d8c21689f9096211fc7d68fb10a2a25ac23f8e1f022238345264fb1947225647eb8b4e9f5b112c5b14f9f96c6106c2258d7c9ed710341f283ef1cc63a360c48ae7191a1bdc1d04d7d894a16c47d64b639afa27e4258847f1ed63e7c28a896b077629367da8d97122625b41a886bf0d2a1a6c78b896492d72934746896b16c63ebe0458f149f3f3dac25889f91afa3e7c3468fa1186224ec0888d4312c93eae4b681111a053e86746893a9f3f1a345c48c311a862e0a7b5c4b11afa11fc5db8a3912b23dac3bf8b4e9ed71a346188bb10d3635ec51c4d7d93f235f425ec5b10f7a1a0c34684bc9afb12c44fc8d7d07763dac25184e71d7a11fc5238f9f1e423c5c7a34f9f97163c5c5674f6b9afa1a3423f8c31148e3d1e56787471cc62e74760c69b1af70d4435f4acf96d634ec5c14a479712398c5d149f9959e1fe42d6851d071205ec23f8a471af610b422489f91c3f12b44a24e05847618926bdca47159e16b428e8b0d04ed291e1dd8acf0ff216b428e838902f6291a586c55b0f2107de2e381f6948f11fc5dc8c3b148d2b3e11e84490b720eec5868d7d1af608845678c3b17492b3e083847f1876293c5e2823b159e0e1a6bec47f19cb33945c94d7b8a3e1d02586cb0d08a6106c2524b0d961a08f26a1c69b1f8934ee2e28f0c99cb14647b94b0d8d1a3d1a513c2451d0d165e2148740896312c42cb492392a635f227fc125053912c604485ad096214741c48fb30ff213fc58644b181121bc42d684b10e5e350c28e8a27071205ec3fc81b508fe33944918a9b03f23eaa672c72f0b5a14741c4817b148e27e41d48cdd1265289e2588ce5011127e666789f919f912c627d80890b5a14741c4817b0ff206d469d8ab112462a6c25881f91f56289c7dd44b1836a02243fc892303f216b428e838902f63ecc2588faa9a871a2c7c04d3b836a02243fc85ad0a3a0e240bd83bb12da2ee4667810702161f0c2bb88f4948f2d3c4ac8a47147133ce34382da836b02240da872f0aea3ab2672c51d1875331e1f79014997f0ee446f4cbd8da20e1a65dc1f9081932de6798188995f171449c4cad8df2184c3754ca988020f7a622c5c50bc906d60da859698570f1444e465d8dd21b8c32e4b9987c63b041ef4b5781963daa567c6d3185d28fe2298f468cbb0a2432e49f382f624561f281fc9063183c122838c836b13ec0da48118d0e30c20dac1b50d0e32a2258c687199e041c1108caf08b2106c75a82f98c1e09241c641b589f60be404487f9102214742d68fb307122b3c0da8b0d0962256c48a823b164e10b413b855b0aee17b40fd88648963022428e85ad0ff23ecc1c48b0d05f2204456781b508fe27cc51e8b530476022c258842d106209dc1108577041a23a409a81f5147e35ea4f9c51d0b5a0e240bd89f296830ea450842f981121fe4408851d0b5a3ecc1c48acf148a0be427f87f912c614742d6838902f627cc5d742f992c605ec5868b5b0eda2eba0dac17b08fe27fc5a084ff124a2a9c54f8faf03f206cc0da810705f208845aac42d164d2d06492817b161a29ec54f876d81161db2567c3bb01121fe4567891f09f602243fc847f0f1e248430280890a3a1bc423f84db09423f0c6a14acf902202243fc851d0b5a0e247d984fb02f611fc58689f3159d2c3626d84a10056009400f8cad0ae60522567c9f714e2291e04584b1036e10b40838220902313ec4084a27999e27e62ad8a2690231a2c04485ad0de23f2428e838902f63ecc3fc89f9148e16b428e88111f0e27cc7cf48118de21474387847f159e0b4c40889111fc61e3c4b448118b5a1474378870f0df23f0c37584a10c2602fc4088eb4959f1dac3b88685178218045604a47877627e2513c1070f8527e634580890de23f243fc847f13f23ebc54f892505a63f8a4fcc0890ff216b428e838913f2066c69d868b08fe1dac1698fa1031127e634580890b5a1bc47e48fb30ff21474387847f13f2203454b8f2f0ed6339416986f91f861bac2508613017e00b4408c811147e0c524fcc0890b5a14741c4817b0ff211fc51389f8947f16b428e805500a20882513c76b05a628860c48a1f87ca40524fcc91f13e707e46678107071627c62ad85ec92a71bb438786f70dd525361d48ad4928f0d8c18b49438752) (ReplayFast.packedGroup 6 0x12f627284a088cf065c2d884bd06f504260848467152a2a441d98a5910872ad41e18a8f130e172637c8e9688cf089c084846715123c8453d8a9f0a263e4c55844679e42042411384670b9218242b482271e4204247f686088f7f05ec7e64609876a29b22e4ca8519a615a424ac7bf0e55119e113843394fe144c54d8a711f0a257c0bd8a9d068f1a1c7ec41099e420eec4888b4b172e089c5b7855d146e2e941a38aeb0a220dd442388430c2e14bc2988c190daa10b4219842f02122e84304881108ce2e9c3e386990d7e1aec1a78672868f211c42186170e1e2ad45d08fd70a1e14bc2168811174e1a642f685e50d7e1aec0eb85c901b60d3c1a384950ce524467f189111fce144c2ae880916a53f9e2ae8bb892233f8c2898531020e06c4216900312223f340bd8fe692232d4c244895f122220445dd5003988a2ee27f1c2271fc53ff61128f469fe708c47f8c60b05a93fbe3438c6c895b12242564fed8a263f340d8853102f610b40838fe79f7615145cc82af003a1c840e3c1c70396037c0504fe396de2de45c583b516893f6e2898e949fb33eec2a2838c9faf1bbc3058ac09f9b144c81e4fc984ae0b6a7d8c60f0c1a3ec27e1c3b30786260222bc5bd0d1a007c04c84570e812b3e5678b889f77183c5cc4fa18276289a7b4c3b710f933167d58cc49ea7137c2ee4d8d9b1a314a706c0270a4e3832173c023045e0b9c0664c5398a63ec279cc06102e93c864818f1f89f61cd2113c44d044d3a164068fb099a71714548481b951629c464e8a9a9013172c74e48078c0e1a5c34047d791460ec453242278b763c8411347cd8cb2194c14186b08cff04c477845978e320c7a113c2270b7615d43e682770e321f5a28accd30dd50ed62448590844f089c33f8f530262165c0928809102a04bc08e83b5100e206c307860d1ed2145240dc5bb04ee1bbc38782d50dd615140c7881b1e7219c46158e850df209147d08189191a0bac061833b1e3d3e8620080c306820cf478fc02d1cd3118c32b48079ea6089c33f81310b2e201a629c0c305d50ed637483b505aa05ec2a24965878a226240ac5630ace2262403c809100e158c7344807900e1c044b243b59ea6143c1138597026219fc7c289650ac6089c33f8f530262165c2878f8512ca049437486e30e020b5440a8c531e3e412c742865b0ce20ed45314f85951629c474a8a9a9ea716ec14e8c7d0442148428f86e90cfe165c11382d51ea6092c12f8ea11ed33ad405c850c9ea72024371855b0e022054629881b0ce23a1478fc24504ae3a1a742c3c510cd206e1e28e84902b205440d8f39185539a65458a711536257c54e4a279f420f7c0f381c692cb2acc5588a9514f6122478f481b9322095c4c8881b144d20563388669155520265588a9514f612247a9467f8b2e19fa403ca8b15363da454e45978baa089c2dd86871022165c18f86e90c1e183411084a5023a04bc098802d1d6a030c4048807102a203440986b50b8a1a742448e688b2f1a1c2dd89650b2e12c43d5824b04be04c42a28f8504413ece2b2888e9f6300b47d6c1931731081610281cd01ba05c27d5c3bb07520ee445b4fa1838e072c06f82109f3f2f3c1a88a4e9f27170c74e4f7d8d1a0c7a7b9c3bb1ed70ea41db89a68e831d042654f47865e0baa79acae11d2a2b22113c5bb044e3c8628e87f9032e39f61a484e51cc724bc2ee4e1f88361282706c6ef0e1e183c3754a4d891230d227fc5bb09fd089e2268e0d0776089c70f8a4d102e2e942e38f0d0bca2e742ad86f518621c647684a4d97462e9c2e3890b149a2e7a70fc5bb0e1e20445108ba1174a2ad6303869d156a3bea706cd0d044d375634c87269a1b171439583e507be33960bd903e98fb16ec092857705392df637c82850c1619524b2c68712c9293637a8c31148f1c6410a4a218d0e1f2a113c227144114ee371853b1da128861dd8b971282287e1d48ae092831bdc2ba87088a2b16ec374860f0c1a3df41104227889a25041138515143e3da45104a3f98ee2b22515c6f70af21c22510cc9d16a1287e34689658b76132c4fc81bf12c927e62a282da92cb1a3463e495f89121e8c489c2d3122606224a7c50f04ed25065c983bb1772172c49c86a38e561a8c57845db8d36199435d42278b761c3c34387cb1f26145411385bb0bb61c3c34387cb128212241dd8b52928b0eec7c349418e1e1a1c3e583bb122224ce2268810844f1c3c2dd86870f960dfc68682268bb71c3c2dd86870f96342a113c6870b761bbc38784530996026418f82db0dd21b842a28193044d145628a84e51916176c497c1ef07bd14561bf8514922b1a3479a49038dde1a3448c46a387ca1fc233fc6ef0e1e1a342de807c8a2b1a8c3fc8ebd0a2a12c423f867f1206128c2738f170b221e3c5cf88178d323f1233fc4b10a2a1a8c40b87f90b7611fc2c8892f0d32240c33f84a50c021b44213841b0442041c1c3823105a916462e28591185e05ec36786850e560b4c48a492f95d20eb45d348178ff2205c491ca1f0fe1240e3468a3e902f16ec377870f0e6a1c8c34684a3094a032c01582eb14411a8e28a84b108fe1fe440b85bb1206248c2cac7a310560b4c1f286a30b29248e3f8891387ca20aa481c3a90dde1c3c23f87350e461a342528427077624447e18af4902f1bbc5ca878f1766182c40b83a915e5))) (q (ReplayFast.packedGroup 6 0x34ec5cc478b89de1e2a0a3c065028d22fe118818290ab26ec1e088cc90972a347de8a6e905f1c3c5cc83e3004e20ba41ec73b00910706387811b03822e641f1882f8056149c5ed4467886206c2113c7c90ec20722084c82f0212065c1138466905f04243cac1971465182607780cb06dd115e5678fda88670ec44ce434781921432084c10909f61824084c45708661bf408482270f2a1a1c1a38fd9107220bc41e884b02f63f6a3cac45708661e545c98a31172a1a641a886bd18ee1ca455a867115c20f945c8890913891e5622b822708661bf4084879516ea144c523856d106f3bcc472479588ae089c3ca8b3b12be2dda3cac457044e10cc37e81090f2a3bcc2898a470ada257c46047958a263a2452344579362115a304c90308661bf439a445788661bf4084822708ae18245b585691e6e2e72304c5c515ca17a40fd8ef311a1115e21986fd0212250c22b834700460094629818907ca1f8c2c8c5c50e55115e21986fd0212115c40b83c51de6237222bc22708661bf40848ae50b8a37543ca44338b2210cc22b8a9b17723b643bb88e50782275222bc4330c12112c22b868d117e042442a8b6c8c1310cc3048109174a17141138b8b1de620dc47a4609844e16443048a9116d63b642b588da8c13089c2c886091f0a0d1c4ba8a848c1316443048cd30b222abc4fe8d7b0d362aa449c895314c118263bb8ed9044e30cc4df83c111a110ce2c884330c122a2c5cb8ed90eee235c1e089c48c1310cc3048109146e21144c38347174d26ce08382168c13089c2c8860914fa25d62ae87908c1318247c283468ad715ac79b4911869e2442304c7771db2182434c8777130e25d41aa86be8c1327341e088dc88671644304843308ae26cc084884d16d926ce346844b063e183c30689f91d0910ce304843302122d4c426834712be2eea219c2270b2210cc4d983470b9609c24d9c7771db228844af89b307822302510c9d70782239a304c6091363112c48184570d1a3c7c45fc31f1f0a3ec241bc56b144118261138609021220dc5a2883b091230d41a38b8c906f182408485c50a2626c445f83471d3a20da4d8c6090212171461a84890aba29b245fc5131d3a2d9a304c5c50b22089c13888bf1866182245fced90eee30cc1a388bf136229344e048bf917e29343ca434792863ec4343834718ca36341c648bf878222fa3cac795168530ce2ae8c329b1b064c8264c338b8a179c0f987bf1865340612a82d498673f647068c3301761f4a5d1c513148d2e7677988da8fc70f1477987e296db1a347ec819312863ec418f838d088a3a82572c5130ad2291a567c17b146529b62f381fb1de6231a523c79d0a6128ce2a2818293f31a346c6818907c607ac0c98183049627e47504a2183f6179a4fccc5d005a314c5724943825a211e12f82168f3b041c778459186fe16423cac3b516d91dbe0cb85b10f39071e0e3872d809e072a2c8c2270b22065c233c467125e1f4c0cb88470dee291a2c8c72d108e089c4a18a210f2a1bd44a989150b221dbc34c8c771af628123b7c3a915d116464fc85910b8a05ec244876f1baa2d0a3caca2112861cb4423879514da2b3c5194b058d3231da567c5910b8a12244858939159929b61138e0d02f629b4519cab5173e261c5194a6d8b2217147e6848912162cfa3cac68d08ae2b3c536818f08961e5418f8d8d1f622b960c480c308012b3e22b868d108e112c18f8c5d1f612886423872f1da61c3c4238a210b7a250c3968227107e0d1c0bd89f907522ad457249f98b223f342e2848912722b124a1c72d108e089c56789530dea400c803817b12861dbe28985c513f21c643908ed10ab614c43b785e693f334044fc4953908e1bd4305822712a638340c98fec959f402456783a916092b3e80482271c1a05ec5678fcd17462e747608a34a013089c41f834702f6401e8018fcd198e2b9a801cb6b195e2b6a7ddc3df0fa602ec0f38c328fa70f8c3e983de9f0b171c1384f3586a21af269dc01d004e3e82582cae7160a34ec57f4a3f88a20b523fdcad51e6a144c570479d8a4a2e6400e8fa08e5b3e143fd8847044e1cb41a38a3f08ce1704485879d1f762eca51fc347044e401c80486991c1a28fc4af90029c1b1bdc5cc802b1c1940261a38b9516a2144c404500796762ddc4af8b689f771bd4523ca471fb13c86244878e8e5b1fec7dd8847044e0d1c5db900708ce1704786893917622bc437a83df17320f94790872ca00f28e45db8351044e2dd47dd8b930a260f8c16982fb05fa08c4043838d05aa1c842168c0b03953f9e34d86bc9f0b1fec536c68d089627e23fdc197032605ec42382270e1e1fec5368f851fce1bdc50b8ab517223f5c7f6ca47186211042934fe7943e144c2c98e951e6a3f9c51f4fe3865e06227c2cb691676306628c8e9494db3e145ba47fb908e1c3c34685bd0f9630647f18fed0ff629b2801cc7715c129b634c8c771af6281a3fdc68d032e115c38785bd0f963f8c7f68a6d130e1bdc3fd8fb1063e34062168d0103613fb60cb817b142e2e527f3c67719053f8e0cb817b1f0b2e4c50bc513142d3c8634a869b17620a2432a4c19908e1c3c2de868d0f96089c5128b75130e2dda536c19708ae20f47d885d98d1a1762423cf21044e04244238bd708cd261e1a889118d321afa3cec6990f3a1cb2423c197068d) (q (ReplayFast.packedGroup 6 0x2ee450f8095035e2d4a173c6f9196d06d604c8b63036a343451b41b58132287c5b181b5174a3f340bd896a836b026450f856b16c62ad41738499036a2d2c5b08f491f9a27cc37c869502f6323432a822d1731126604c8a1f0ad62d8c1738ab5035225ac0bd818f1f9a2a54422876b047616645938435011e0b4c1dacad30311023e11d853b194a39cc17d867501aa023c7e587c685cf0ed40d7823b152906d63b58a1d0fe102562b58595032e0f7c1f18b99003a08b464683e50a8a16c44818095036a0fdc17384991dc620d20dac5b1032e02643e98a21125e0dec6db81b50e6915ae04c856b177228f450f8795172e115c0c182310a8a05ec2c98ed309f62eea351c6990cda1a8a2b5ca1f0f2a026479b8ef30ad6237a50fc09916f2289c50f4a31991a0f6c1d34a2781322de45138a89032e2e2c1d48adf07c62e6455a82d3191a08b45c389f90df2409a513c795143f34345b74a17942e286e1dd8a96942f04247798a05878a23824a6c3b312470eec52e48db87762a02460cf87153d22ae33586a290970eec7a8482f80f611f23fdcd4915611fc67748a7a8ed73e7454a46a397fe1af417a89f889ff0ecc1e28ef31151115e5dc8b97147a28745a941c1878a22aa04cc4ff021202645d581c1169a115c59d8b8f12be20fc5d64457813213fc084845715d9070627f8109013228cc5c7845703822bb222bc09909fe042422b8ed90762238222bc3a9152d070628987f0813313fc04c81c11536115c5c985cb07521a8a289c3e51ee1115e59d84ff013216c40cb8a3903822a6c11d870f17b22edc1a883e305a60bea0e0c09909fe3b6447281c1169e2cec5c98a0516ea1dac0bd8f2c838319fc04c84ff0e1e16f45ec879517262edc51c8ed911ca2dd42898a671de2041c0b18530830b19b45ff409988ae026427f81c10ff61fc41f28ab51ee22a2c5188b47105e2e4411d81af030a15d45b447fb89fe02640e084570ff6285c1d48c9d15911fee5458a3514b5115e27f81c1013216f43fd894108ad16560138fac88af1c3c5ec860508ae27dc5188f97140d115e4a684570b291fee0e080990c0a1fec27f8a31144a172c66989228ff7230427f8099038216f473187fa905f20ac5ca47fb8e1e2f6446d894d142e20bc0bd87fa905f1bb441783e30dea0b4c4254a17943e2a2a460c5bd0382026427f890302f6230450b88cb077229fa460ca8b0772235a3fdc59308af3b4c11d8b0514b5070604c84ff0dda3b6451d84570b7623043fd86f703823bc23fdcacf0ff5115e33f8a3b1db2026427f81091436115c46086f703063bc402883a509060854142872f1cfe3cbc2448d7b16a1286e5188a1b144e289222bc4ff01323b6451d870f08ae1f2c46087fb02f63eea3fdca350ff523065b488d7168e14442b08cd688af29bc53384570762058c0ad8f1d15a9115e46b88cb08ae230251dc70f0b7a2f6427f8b45158e281c5828a3a968b1fc462e83f715a70fd43c54ac789fe02642de870f17b229bc0c182311da61652537caf3172a28d62e58938944f2224502c56108cd253657983a91539248e4fb8a31140e144c64148db929a29fa3b7c3b111311dae2dd8ed90262289a04cc0990af3147453640998af20dfc2d8819709fe1c3c5368b3b0dd214943b78bd907be0f8c5cc854501320b4c6468339012a1dac65482e7093220d427684e90cba212e73f89f88ed7065c1f182d30b6224bc1bd847f0ed515e62d8819709fe1c3c59d8bd907c60b4c2bc8ed918a62a722bcc19716d629b227fcb450212363427f85790b8e212c1da89391d0a4052425c72b07ca0fbc3f88aca8af3171c39583e507de1fc457144ff9a1a13fa29dc23b06960bea27fcd3b11b604246c68b4509fe171c39583e507de1fc450244ff94de28d4746872f0b8e24e427f892315cd13fe4258ac70b7613fc29d8578909706bc11d855d10952b1e4918ad2946b171c49c8923146929be5378b490e5e0ea466e8ac69a77343469d4a1d8912287273ec5c51dbd375628c8f929a773b645a285c7127228d437b81830a8a05ec10a872f1a7528d677088aa941b014424148db91b628d42e28e7d1baa1cac1f283ef141939f62e283511baa3c342f2855b1cfa08ec17d82d313e740fc4f990149cfb0e645544a35968a236c51a8d7b0d322a442e383a91cf9236e5a28ed9159e236a7a4c5c50e4d3cde5678fcc9bab17146ea4ed39ce619ec6bd4e8587ca1fc457c4d8d92d605ec38785bd17b22d146c68e85207e3a362e38ed915260ea46698ae8946b171c6ea8a349d0b40fc2e389391cfb405439383e50d323a32731c6f71c1b16043844a0d8fe228326c6c96b02f62d1438785bd17b234ee46d85c7207e3b8446e48db8b8e40fc7708dd511b5299e1a8840d14ce22fc7394cd39dba1fc2629c69913f115e60928579071530ce1dc83a9076e21a25ecc6890f952e7634e8f4896db1c3c5ec8b9896d72e6400e85450a4a14742d881831f412d165198b3a96871f240e44b3b8b62065c5cc83e307be007401182278672089c341c5b1032e1a0c1bd4a6d8b62065c73e8798946728cc536858114fb1b8c3844099824202640e54a218b62065c3e981ff125e2882536c5b1032e1e543b78c3b12051dbe28e876e9467065c3b287990932398a510c37b097e07224fcc6050d0126c61dc83a91155254e2248c7c9207) (ReplayFast.packedGroup 6 0x311620d802c969f2d3c4ff4c3d8056009c38681a71e860324619cf1b002121fe05d887e981f279c1db8aac980b149c0808ef097b30cf41474bab86821ad25d1c5b10a4a06545d18ba5897a0d225d1c5b1129e0e2425081951d692e8628c851116dd2e4e0c88388961f0fac5874b6b823a064c0824b4d969a3a823e0c3ef0f812da61dd8f6296c70fac58c4b5187d63bea5a7ca6b05b22ac25a6c11b1de12d2e1c6860d0c1e085c5a4c11b0059173602785cc968f0cfc1474b45818e1ad2563c5c7158d2d0e59b869d16652cee0de816e962316ec743802d023a0e2a3d7c5b70f5d2b961d48ac295a7048c10b4a3398ee28cc3944a2187d62882567c405080e37b2563c5cb16d1235e2e385cb11ad2a065408405081637e2540ce2f080e37ba50eca1d18963da2433cc4b0786219a537ca6f075e0ec443e4a6f916e0f044d34a67878a0ecc1e188689477270c1db8a8894730fbc519c3eb158528c60c883489443172c588429f853e0aec15b82a71a69260661989810762219a50fc1010dd5285e05f80c90421257e0f485dc8e9716f43a5494f8b620c92469c3eb1a29234604981c8919314941c448298fa23dac7cd47f995660d544c947d187763f0a233c55f08cd1de62b388d289832e342b088f688cf159c4684099929e02620dfcedd073d026604c83bb037d02660df84c10132119c6c58aae8b2b19843358aaa88cf22ac2338d8b1526327453c44c78dfa0f1466241bf80fa14142638099037e119c3bc8099037e119c26384c1142e01f42db895f0b2a1f445aa829c8fa3130426381bf0132119c4af85950d26285c378807d0b6e049409787d10ff205ec50f8b5504ed1fe62db8b428fa31c3c2fb807c88cf01f428e8197173200ac3e841bf8132285c03e85b7105201f42db809914421fe450b8a31031e06fc23388c91df128c61f18c8d1461232628f853f0e81119e38c88c908cd28c61d286e31df11fe603e81970ff20f7c5cc83e31d9a240c2e88023163d257e5598a9512be29ea510c0990982285c2638a2109fe289e0928172944301f410384fe898f01f43988a171dda01f404c87310b6e1c3c7ac8a170d261bc42638467032e063c4644a1f8ef2143c1dc88df1d2a231a50ecc4b11451f462db87f90fa20d2250bc0990ae201f24f9c0bd0176100246eca4b04762ab23bcc7d71749165611d87d7146d131e03e85b70e1e1f4c10084c68a1708ec11c897e88cf16dc23381bb0bfd13de27b850a898319fc04c446789820a72173c5cb13e502664a78098845b0ccc2004099813201f4233822d0b2a0eec54984f905cd16566c58098845b119c04c819707be2e641f1859507ca08b41698c8d010e1de41dd8aaf13f23c9434a8e710f2b1be432a477990560eec3bc89fc88cf02643ca88dd08cd27de22b818291bb362c7798ba3078a2372233c4671de60f14468446788ce362c51644679de6119c1e288d293e7146476544c7839216dc263872292d71a4c391494f8a0a01f22cac59500fa16dc5cc81c90396007461e492b87722a22113cde1103d0266455892b044e2cec3eb8098844f089c3eb8b6e844f20ec03e85b7032e0f7c5cc83e3003a089a495c4d300f9240e0c7892e91b31bd408448c989e2177a455c4f900f921fe05f85de8aff1cc42bf8ed0908b1bdc084450186fa005a084c731181d02667de8b4a811f140427880cc80fb01f4084808f0132285c5d748358b760e2a3ebc5cb106916662b388e0811f023c2bcc5630f21023e03e80990212023c2bc8d0d173514ee0928c0480fb14ec03e80991a1616643eb4843877223a241bc61119251f5e04c807d0fae15e45cb853b0a32172c74e8b530772254c47448358a32206e7b883e51e32163a3ebc08f0b330eec29dc7d700fa16642bc853b078a22644a9881a8fc732b401647d78cfe166603e8599153614ec1e288368b3301f42cc8a7f0a76157c2cc807d13ee29fc29d89651e4e1f5c5458a1d08ce29c427d8a9c8faf01f42cc853b125626240cb854517321f1e13e80888b33166429d807d1de6157c2b388ca8d0715b443945998a7601f40c18ef11de61c044958661078a0ecc3f288e310e622b424c862e8b2710b44a7456b8886088229dc07d01322a7c33f808e88cf1a6445542e7950e119c53c407d85ce158c03e41c1878a21fa03ecc4500f9022603d82cc80fb01f41dd82e680fb01f417381c116c6210c548407d85ce070429d82e70382212c04c870f032e16c453683df07c61f4c36e892f03ce0dec34181c9011212fc03e453b8af2212a27fcfab0fad0b9e68684ff013225ac0cb85c7174a1cac48583e505ce2e8227fc1c1013213fc04780990fa624bc3fc876a89ff065c3b543b5997e2a520e0c67f011e07041da44578486094c01641c18ad21c040e086610cde3bcc3ca8ae508ae060c77887e30c5e12641e288d889331be4142861108c6196222bc3c510e107063ca8ae51de60ecc0e044358766266a1dac795011e13fc2b187011de619841e281831192233c2a289f30df228c20dac3b3133102562008341067a195a047c1090132023c5d78b81178a2ad45e08b63173617147a489f31f9a24e434a8c8d02f62bf45cc86f9045a1952047c099036a28f42b58a9f047621345dc8a1f0352025422b8bff035e0ea457a8ab5164e10d404782d31f220ed204ac099036a28f42b58a9f0476)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35823c4c68d0f111f2e34587ca98f716e42298c7b0f5537a618a83171bd23e627afc0290a461d947af83249f573eac17281889f573eac0164d398d1e116469c5033862a038404f5031849a0c42817c431187140b61e283bb113540ae2ce8eb2a05333ec32a502784722412812d01f1559408e07184c31f1533b62348cec926b0ecc49a501f8c06187a80ecb730ade233a80dc5690ada238a087c951021e249280cc0270529405e19f82cea0270d7c14082cea0230edc553500f8a0a27925f4c37717d140361f98728a0171a5c35d5009943e00b2803c2e507c5400e1dd88989ff3012c0524fed8d1e096c6364fdb84a23f66347838c9fa316e42298276925f07b449741dd83b207440ee8dac9f971c840e44fc38de21c342d6872298ab1c8418940dd8b763152021c04301b93f06619841b00213eee02982769f631a643404fad80a204d47d5c19d07bd3e862768f769f3b1a3416d4e318b760882427c8f30ac22e1a255c40b080e38c221cc6e30741104e26b884e81a300dc20984ab087203440364f9b850a0b227c8c5b90539364e3358c389b23359c6c881ad1b2527964ed8f9113c227b432f89e693b73e6c4f289df0cca276a4f2c6610cd627927cdc6690cde19c45df4f919f222f1c3338bc09f23198c3368bcc9f0b0ae40384f7786821ac2692c14f02be058c6924d9b83aa366a05bccb3016d327e2b88c9e9c3f136c70f4f6b86f20f527afc1ed033d21260ad81f30bd621226bac083010235d23b4c04704ce09843a8c68f063d0c167e08305045d161e1148337051903960728210802b138c2108048801f1da422f800f002a161a2fec3350ea217f27acc3b3077629526ffc12b042d37860168d8f822e3bc264bc46d05951e9e28887a698b704ac2bb829a98b31a1c12a88311d460e3410b841f00a6045c016420582460812585c6f31615315674382768fdb05f4164451b80aa31121d5cb0307522ab2020c2e300f9005e2098041002d0b5e1608223051909c619b80cc844f16b464b41bf81b201b20a5c44d0d1e30c209dc75305ad00ce0df80330a361df440f8c550756209a019c13b0a3600cc03183a5044d00ce2c08032827709c40b44033818a03042ee816900c204ec0ba8033029609c67c287ea829715940a5403380ca018c2b185c718b6396c70e8dd71b1e3dac019413b818a03042ee8169004200643f6813d0276171c62d8271190a375c0318e1d028a01840bb82a5072a06ec0e18de51b0e00c606880310b491fb67ac8271018a03042ee81690172018462d87ed1bc21fac0928c589bc315940a98dd68fdb0eec62d827102d2207c2b18dd71bc21fb40928f769bc305a40d482131bfd316610781768a37146c3becf5904e1146e0b4851b0ac605a428d855b00c21df4109856502ee1faa3bec51b0dc6156c0b48c850aca1df43f5451b837e3d641388c590a3620ec288855698b33d6413881bf018a03042ee8de118b2018c0b4901507ca0e7a62cc0c30182018c413840118b137867ac8271037e207c6f086f91ed6214a28dc1bf1eb2146c2bb81bf1eb209c440f83b90fd5146e06280c10bba09c47af41bf9eb2018c1dd83b3037e2012079c0f30a3615623bec5bb0ef93e1e0c0903e8a7716ec29d4f798aee1f0a7bbc1530fbd3dae31f87269ebf01940318e1d1bae396c3958727073618fc41386f910a53d662e381689ea311346324db58c06198430f484d827a05d241cc2550599208e2bb8f50901b180c33086208fcb018c37083a482d3208c42687e5104621344068db5107205a47ac48399b6a156c030816f020e04ac78e88389eb301840b78ef3042536d6411884d1b6a1f961e287e49b6b01840bb81751b6a048c1094db590462134406c3bb1019208e41180631eb209c40328db30a9e36d42c08f6b0fc9208e62e882304e23d6403280630aaa15440a08f5f1c313d667ac839504e2030c0608f6b0fca31744118f770b0210042a783ef1b953dde62e8823018603040328391080237227b5cc5d0762208a7b4c09f062d3d8e37c8c549ebf16043f24f5998ba208a7a8c44d0f9d3d262268c30990b321441d855d10993d0e3278b469e6f3bc4133403b872a00ea3a5c09b0e953cb63478f128f571a343d548c98b62232217cc68f05f11f3e2d687ce8aff1bdc2bf4b2980562ca2792c05b1ef13c6e644807c9e330d8c12682d09ddb0c7c4188c269dd30f144594ee18ae6327a76fc35108193b7612681829db304342984ed38a6214bc1c1842d1eee1b524c2ced3077e0f1c4c24ed3912e0ef44374ecb818e03243584e9585820e92746c6e30209037606e80a0888f1834223831e959f2b3c716840b1bed3a164a28f2689ff131c27f4e2f9ebe00426f7c6e10745193632686ea9b6f0fac45243ff83de0ffa6c6c6f90cb12dae7438b6b0059352635482f09a7707940d34d358b96171c5cb4d0b89da1ad2669c60f18953316016819307bd32fe0c98cb7822a041250ec315062e0d741784867943a0eec4334ca987be079c3e94ca59fa229ea1ebc2d907ad324e16c82fa82a305640a880f499131c3c3d74c53824a3092625c687071925ee09182109193065446442ed865e0bb2486c055063d0bde063904684d72434199836882a309ac4bd82f702a1057611282ee829732240ae814b1a491d9e0138766987b31bc0e481cd187a03fc7fc80530022) (ReplayFast.packedGroup 6 0x35a205acd5900420cac6b6800b09c23f52058c65d195901ae20c8d6280d30a840df405d89d6002c19a80ae80270cd480240078f363d143dd874d08be001c037400f855235aa005d07d1ad6002c6ac82a9001e035c6aa81e503ce35446a98d5f07360bd410c806b1d6e0014827400f80d2002c6ac82a9039e004c6b1863b001e0ca41148d5e80270bd40098d650016356415480b11ad201a402e8d67016a41fc15940b5810a002c6ac874d1fc20ff40f18d5f03d6354431e8d5280bb002c6ac82a9016218a2009c00b1ab20aa403481cf08de11a40aa8d6100e200dc3a6874f0eaa004c2428487001a35b402e8323063a356c6ae80f90eb101760aa800b1ab201740e78efd0102354c0f580b4801b0aa4195800c81f318cc2348d6108de359c7da8ebd095203e411290350ce6157c21d40f98b0a073c06382f10792066c6a9818b01f23542174cbdb05e101a60058d59055202ac0588d6909aa358c034874d03fb01c407ec46f02a902c60058d59039e07bc0f48d510162357a05ac3e91abd01a67a280b500163564034863304f235441cd8d5f03de35a42a8851680d303f40348d5e816302c46aa40fd83de35a426880151ac901a605580b5001635640e7846f07d1002e005848105ea345a005c1fd07fa002c6af8f8f20ea0862011c0d920f9002e034800b045235446b180fd1ada008c590422983de2c720fec74d20fa35ac0058c4f03fa357415f87371aad07f606c8f8480d3002c2408d1700d20afc6ae8d6b01b207f43a68f8483fb120400580691a2e0afc6ae838f03f901a62408d17071e313c6ab803500de1d341fe80691abe0e3c1fe8f8f043307946a884171aa507f61fe848f00d3079c0f58d550b163542005c4811aa2345c17a80690016152a0dcc14f1aa901a66aa81e71abe07a46b4806909b241ca034cd5503ce357c0f28d53189e032406380c10452356c0fe83cf10d63d3c0dc88fc8017002c6b684d9004641c2005cd17029a035c62781cf043241ec0058001000600d47928d5706420c9c8388d5d05d2356a005c14d189e41ec06b81cf065a01a40058be0865b0bd402c8c4f039e035c83d85a51dfa354c19681eb1abd152e6b385510a95313e2408d6b0576345a26ccf431ac6136458ecd690cf315546a8454b9ad213660f781e920e2355217ac1531aa1086626b846f1ac503f614b821903ce355407e814d0cf2345a10ccd5f05ea345c0a98d171abe0cb48388d5503ca07a46a98d6909b2086401a8d57057e313c06c8d5c8433079458e829720a61d0a07ec1eb1aa6020433c8d170a9603f410c90768cf30b0c33c40fd83de35a426c81eb1aa62c740e780c71a2e035c2a5855501fa358a83dc38f018e0a342c382231ab6355c041832720f6086483ec4811a2d41ee1c98d5e8b17162c6a950778446355a833c4691ac1313e07c8081039e0e4c792454b865a357c0f78d511ad215542a88d630a2f11bc6b342e98e8a0fdc17440fd810203f42a880371ace0ace2358d60814f01940668b1f067a0ccc6ad8d591aba020c10e82b301b2029c627421983ce07bc6aa854b1ad1008e1148d5b0446355c01190670c9e086428b8d62a0cf00ac83b8d630aaa154c6b48d6703de419a83cc64f20ef13ac0244233816a02a418c80ef19f6106427084db1ac635b46b28637082a120468b8d5102a608ca83ac3931aa1120623884811ac541ce3928d6c85eb0b0c17a46299aa215446b4448188f6359c2a98d5085eb10146ae42b38c7618e46b186291ad908fe2048d54843308640748d1684330864118864f1ac635ac31980cf017e00d4159806d0ec61d3c6b280ef0902357417a823f206a106c25a84a0815f01840575071880e357a119c2bb08be08cc0384fd5863a0c8c6ae8fd51ab5419e27085ef0bb93e3e2038d549637169c58d4e1f8c7635aa33ecd550cf3102c6ae45178cf2145a247c4051abd12361518d6a84eb12d470f41d78b3a3af2053c0a70c720a8c639879b091e09d433d8d6503ae3af213ac67d09ae13646b18d6900ca09d410e8d5b06721d8483342758d7218e4151831d04ea41bc3cd848d0cea3d143a68739878a3e12006c639001a3e3a0ebc1cf20e203b46aa81d103ae1ce2838c4e300ca18e41518b1f1ab631cc7a2874d1f6a12d46b0875f20df11c468b47399ad216746a9400d8002003439c506d80763542835c1e909d217cc2ee43e99aa205541f450698582120a3dcc7b90eaa2ae4003806ca0cf102c6aa506583063bc4831c051026d40c61e288ea912b22541dc83c514f536ae345836320612c561f58b148d5b0fbc1f58abc84df0fbc13742938d5a0a4a608cc111a5e054c6d54c1182ca3042356c6ad05a12e4e2d88b92912b231c1dd88948823104455c505f89d6417a830c6ef0de6088c133505f9e86193c0158048a0bb243c5e0505b8aba28ea82cc3bb1315415e029813ca0ab0eec4c64f8f86560aa47c750539d6e413e3a9806e989b154c2a78c4c8a9713642a5504d925e12c2824c19b07bd21261f181eb03111fd642487f491ff0fac1f78aba909307ec0fa88fe8feb21cc0fc88588bd717ac42487f4a08f11a418f4f9d88963e72822c687089a0b6a821c08b022206e2769c5111da536462268ff0835706ac6c850418b6615c43d8503b8dfa219a74fc6911d3d40e61f58728a06f0a141674d4b8c76352a81acd570c3a)) (q (ReplayFast.packedGroup 6 0x120468b800b0002000c6ac4001806e003c6b684811a2e002c67d84cd08ca358c26d84df046635946b480010e8a355c00380348003120468b841515721eec3ab80850662002c5fe8bfb0df20a1402e80011f4e01bc06b8145041500de00580a91ab200bc1988bdf1aae00dc01a806a815708ac14740358902345c01a876309b63592054c00f1ada120468b800b00070cac0548f99019a356c0018c731e8a1d340558d6309ae1532055c48103fa345a054c32b0902345c00580cb099a00dc2a6806a806f12040038d168003120468b800117fa2fec01b80351ac2355c040c223163501b61908fa880d30cec32b405d83c23542017c00b1ec9004e8368d16800f008c6ae800b00ce000c20c8d63015602a46a882f50aaa35a41cb80630576356431d8395000e09e2001cd171aa2008c6ae83311ab20aa419a8d6d0c720cbc6ad8c731e8a1d343cb8eb70666357c0a98743000601ba007c00b000b03bc0094001805200046b180051aa6003c26684d5099e35a46b2859d093e13e4645400f805e356402e8d690002358c6a8800b0aa6359c007802300d2357406585ef00da0cd419785d71ada356c31f834d0f2602ba007c0011ac635442a98d67005e356402e8d69016a003c0e98d550902033c68b8d6d054a104a007cd51005e35641ca80011ac635442a98d6700ba35a405a80f1010203e46b6800f019e06e479240f9810200bc6ac80011ac6354402d80b50c7e03e47d48fa31fd209ea07cc05d1ad200146a98021001602146b284e50b3a21fc066408180ba35a40028d530016032c04080851aca16742ef40818102357405e802f1ab2354402d80b501e2006c7d48f251fd2051407c8d6d0676356c21b829705423afc68b40f98002358c05a863f091a09e2040c02f1ab200046b18d5100b602d419a832f1ada356c31f80831e560d32017c0810662357419e8d5f005e08fa057c0051aa600046b185850b3a151c6b2402f81020cdc6ad8083016a0cc46ae80231aa2016c19e8d5f03be0b7c017833f1ada032c02e8d69000a354c0008d630aa6359c2f880af1d6635942c28546819f13b45e940af89ca40aa040c05d1ad201a40028d530002358c6a8805b016a0084005876109be355406681d30aa6359c2f785d70b3a359404284910e9a03e46b540698042002c067835880bb00040df400f800a354c0148027010602146ad8d6509ce0bc40ce84a6800b35440bd80011ac6002c2aa81050aa635a42928d6709be17bc2eb40018002001483a8d5e800b354402d800f17f62ff403480af1ab201746a981d9016a020407e90511eb600141418001071e03c400583f90792078c292818b06ae3af42ef81ce81fb001403480af1ab20a0c010800b019e100a02ec10303c500160008d51000a00041c7802707da161c1468d5d1ab60cf4011805d1abd02be6a883950001003e8378d51001e054c057400f899a00041c780270016003c05e8d6b05720aa46ae8cfb1ab1003e14b828d001d02be05780ab00e102be2668d510002002c2378d671ad615446b4806d1aba0ae405785070bb902be3a68f45015613340008021001603340578d59067a09c46af8d5b00bb0f9c02e40af80d218cc0008d510042002c1cd8c731abe2c7c6ad406d9aa20084005806c80d300a4034804880db1b9c0778d5f19f60e6c6ac400f801e3562034c001071e354401380cb052a00161ca8d58800313740578eb70ea611c468b80011ab200146ae806902aa11ac1938d6080d3008c7c28d6a800b002c10c400188e2345c0578eb70ea61dec79880b500d200146ae80ab0001001605a800f000a01b2034c2a100d200160028272815f3544014800b17fa2fec07e8d5f015e02cc0e981d9000235546a98d5d0902040c68b813b1ab20a84024864501da0acc6b6413b867a075a057cd5101e202ba07ecd5101e2077c057c143090203f468b40019aa203c4000833506620ccc1978d6d1ab2357c6ad846f1ad618e41a68f3108e21dec68b81550c9500066a880b501e2008400580cd015e033c0758d171aaa05340e981431e4a3adc000813a83af008400580cd1aa200a45fe8bfb03c2074c0ec8d691aaa354c2cd83e880bb002c0eb8d5d00ba356410cc3310831017610c8d51073608740eb8d5d03be020c02d80b50052008400583cf0f3e3ea417086a11ada0cd402e80cd1a2e03ac6aa8d6b029a0a8c79e41d79aa2077c041805b016a00a41948d5303ae35941968d59073608641e78fa9081213446aa8d690e0a0654752432d865a086627484eb04310cb65fd8bfd0652354c08181e30659075e1948d53020600a45fe8bfb09c6075c6ac83e983c601220ebc4e30652354c6a881df0106016c05a802907360f3c7d481d70b9e35a21e7cfe90c5a0d32194c0f11aa2077c194818b0b9635a4835823e86af13a42718d690b123592196c02900910ca63c08fe108d211c46b08d17064f1d7c6b54323867a123a006c00d1ad50ace0538d6a8547002c15182a91aba02bc68b427b8d3e09ea105c20b1aa9086610c8d6c845303b4077867c84331c946b441e38c92194437540f981da03bc0748d551aba345c0a68f84816b02d400580f91ada0c846ae82331ad5073e6b483571ac903e607c84ed1ad213ac0dfc6791ac503e618c80b517fa2fec07c86b50c8e193207cc0b50632002c2928d510d6a193c6b185550bbe) (q (ReplayFast.packedGroup 6 0x9441b18cf320460c5a39bc737063d1ce6014801f0279008600c802100c22132350c8930d411cde3c3825d05b51cc617c8fc68e4b033c19e84e48dcf3d2c48b42ad87d60ab2087c241049e00b2086c3c5112d042e373810f021a042c54446e791aa219408888a28d4329ac1dc88bc8d3f210c54f467d820a20da33cc3bb1c3519ce7b38ab28917122c33983c5124919ce1dc848a8cbb40444f0464f8c9e21ec1dc89908c9f0edc1e088a08c9b0eec4c1464b976a242c5dc4645952e07e448f4643877629ca31fcf590fe11206240895903ea239231ec3c5114118b66908aa48c5318a44c583b910e918a61e083b7113517c681688ef07722a9a2f7c1a50691177e1f990148baf0464094802c880716b420145a189363d7a0f4c1e90b4115ee013857a8b9f1c3c61e40998c2e02621f8c57707e116a6099884685530cc415445a5808e41a2003c0ef000d15ae2dc856a82a33c240a8459d86663e32138c06304e108fe2d687848467070c11941bb837608fa03fc07f1ae9166e36f86e50d561964275870d1d7a3ddc008458b8dca1b7c32984710e1a14142ea800908de05b42a880fa8b131a2c50e457b80362e8a2a6c0ff16750b7626b82dc8a97299c53745478d1e3fda06fc0df1f15145e425876a89d3014477244e58dc60e9226cc12f023a20da26ac73f02ed13462af8c60890307ec43040b381662a6c2e38480899f16ec09284cd8aee1ec224fc07d09231a4448c448f8b763b5a242c6ef181112060598a9b090212142ad856309262ac2246c72f17ed12062428aaf01662a6c2b185651562120444f44858166179454d448181662a6c6a18d7d1551117e28e853a87e304a4227829a87d3182c6288653067e0fc2059c0b309a62ac2059c3b314c21bf448d8505155e02cc2e083e8887710fc13b4437824a05e220ac1810b1d0fc627686b081670fc43988ab101660ecc2028a6107e2141455780b306aa263c3988ab1082a0a141a283c51fd510565578d15155102ce1f8873115620ecc530891b0a0a2abc20a83e512122aa40598fe6882b0fc43988ab10a0a2abc1d98a6112361ca468a869515522df4551866b0d81104e20286bc87f309447ce43f187f22ac41f8864287f315ec1f8889f078a2ac41d88ed10dee29821f8c3f109f229da1f8c3f1131e0ebc530857f12350fc61fc83f1150a15cc2018a910a0a2abc2e5841307d31cac78683e507d1104e2e58f330e55100e3e782750f090fc62828aaf07f215f42ff81f307e23b7c2068d1513fa0d54554898f0732003c558805d15450ff637a8ed087f316ac5488f7107e3141455783e51e6615fc55883c30bb60fa44c743ed8dde318a1f4c90915510f9e4ea83c317710a5614a817d03110f3e1a88396873733441d483bb16110e5e5ce897886b30d645e6869d179d0d6634c869b17950d5e2d7868d09361114265434d9bc2049c778433b81160c0219bc5050b0507160e280a6865b112c63240b58d3602d2195c5b904ed0ca63b38ca2864f0ddc1c34323832e2e62055c3a3074a0cf40554295867a0a52190c1eb08010c76091817885eb0edc4bf42e185562ffa16fcef10306049c241421980be0862161c0130ca90ae62ae8fbc834b067c0d281ed06490ad600e8027026d0ace096811b106d028e06f80a285530b0c14742a5886214d2151c5b302560e2c28f852108ae085a150c3cd1756062213dcb0b0fc509e607f81a084e7012c7f2423f81fe07940d0423381be08ae025809e845314942918ea0843b3a1446042198822135c3a4420b804e006c13241fd8f0e0b520ebc6890e663a620a6c12d0299073e345824f128d06fe77688310f0e309c7e441b98c1628fa0c5c051008e05d20aac02d022e3cda0a6c259042d051e80d901c8277171c5c840fd8b8e2e5207cc0f911d2157446a40f98ac6157c46540f181e236b40a98d3081e3057c0a78d2681af0ef445040cf8dc60e8a05ac65f0d7502ce5548665155d02060318080815f349460840a982361eca053c6f30e4501be2248f9080db1a3c157406b8dc21b8c3c6405d8abe3ef202cc5bb071611d471840378df20ecc01b8ef3078a22b201bc6f90dea3a1201ac1ef0bb900be12c8133042d008e38d8719183a132a009c6e10741003e347825118d9003606d806c80170fbc6db4007866a1b1c1b740018452003c0098d6300ca00040038d59063a120468b802300b2002c26e800d1ad6033419d8d5b010600d47d48fe1005d00d600680131ac6019426e800b019a0d0401a400d9ada004c6b184dd001e00040038d590902345c1508023001600346b580a7006b0fc46af402f8ebe419a009c013001f02cc0074013800e356470f8001063a120468b82a100461532007c001000e35642408012800f001c1918000800f018c00084811a2e002c7ba8d65001e358c15a8006801f018c0058402800f018c6b584150002008c2408d17001603342708d6d0c6e1ae43dc8ab9090e1eec33a87570e7100066ae80011ad5000e1978c568003002c00080031ab2018c01784dd1ac618dc0028d6c8007000400586390c7635b46b18335028d000600080631aa2356400385a90002120468b80071aa2002c62e885302a61bfc3f48d67000605ba003c00100c6196c00080630902345c6ac8d510016054c1ca87e102de05d4001c57d041e3bcc01940018902345c15d800f1ada) (ReplayFast.packedGroup 6 0x1940308025003211f427c85f70c4e116a010c061004205da160cd1510a5086639982188043081c01042a985520ecc1e287e08553209c1d887ea851b0e5470542718d363084707426d89a61df210cc68b014d07461c983911b71067e3b58e1481b715546ed40d58812372a069c0530e59020e22685751da21c6438d87d880ff16ec14e40778dc21b8c2ba878c80cf183c111838c80bf158c2af8a2480b734d41dd8044808f3e5418840458b8e172c545400d8582088c033828f00c2011c42c808308ee0a445ec8def0ed2045c016872517c60aa4238842b001a3df425c84bb0626120a006c471073a088c160806717b2011404185a310b211dc1488def0ed2045c14780c71086048c0cf8061008e00b420782a906320e3c5a38be308f61ee40a2875b00fe036c03b800d00b6102c70186ff056e1e6a02dce33080e37ca006c1d106b2035402d800d0dfe37b202dc6ff1c69003602d84d7157218dc3db8fa300be3adc00680d3082e35da03bc2c1008a020c2d1847b00ce088c1548bd900ed036e12d89e500ef12ac6fe85531c01019e041885908ee0b04111804700c2211c08b812306da120c033868b00ee031c01682d708c61be43dd8ec30d8e352427d80da80ef011c160836d0906019c3458083044611dc4238859024601dc27a84fb04e233ec06dc75b0625019e42c8223058211dc4238067008e020c08b8061128e0f9437c8837005a118c601865280cf011c160836d10b2020c1118477108e048c08b812b08f61ee403b85a3008a08c4136806700c2161c3a2828d1e1e031c065833f031220dc016813f08c6194c74586df0856263c27c875b047a16941c485c110fe21841e7821901b619ac33686b9135e40344d340db81b60e5c2a98e4e879f39dc51c872a872f036c724436d8106088c1608477108e2164091811708f61ee42d18045008e018448a881104b61d6c1b68c8d072e0a3478780c7031200b409f84630ef6218440887b91e1e096c646818904320f3c7cf8a3910550f3e1aa8351076625c210ccf0f0f720f3c10c8a3911f91dee23d82c1010611dc4088223072e2164423811700c2011c0168463008a096c6468f0f03120db43dc877b11fa0e4c73a8a388ef70b041cb822310b211dc408847b18621c64423825b0f721e141a5877a8f0b39dc4f6439788ee088c160808310b2168c618871300ee011c8308947072e3d0c3c243cf9be2360c0d68de2872f30c439087191022245464d84e10a1a3e844e540d5879e0e5c1a58f008107088c16080d501060a424fec34b06aa29424c1c5710b660a724bcce870441169623b872118aa30c42d248fd9c5a154c71540f9990e03e2204c4090aaa154472244099c8e154c72642bd975e2f1c5e28c351735036e1c9840501b60af44d340db81b605ae2af870081b70f0c4cc40d588ee0b041118ef1108d011642c82c104460e7402282a905222f645a38e6301b6168c0b580d51b62102c6e240d581aa0d6410cc6ff159d036e16080450522088c041cbd908ee020a06acdaf1b9e10246e140839bde3bc43b4404588ee0b041118847008a168c778404580c2011c1118859058211dc4238983128e0a3418c80cb018e161c0c4874512f223f4319839d00ee011474580db022e048c09f87b9106e00b40e88653081e10ac36f898f09f209cc06a8083043236c2041c07f13fa020c02f8dc093fb36746b981ad10c1036e42c88fd02e5020e06d84091b9e37246e380831b7908666d78da11b52369c041c083043103564fe8da301aa35ba4fec0db01a635c202fc05f09ae3e924c7c50d0e6a12dc25c80a6808b216411182c11306251c023828d019623f483086510c92118c619804502e5260e4bc8223058211dc4238859008e018478787bb08c637824bcc39d12b30cfc48cc4e10d6123f611182c108ee211c42c816b1de10e7623b885900ee11c427a84fb0582088c023806111fa211c408848312320cf4787839d1de23bcc13989590d8e1eea4acc68b04460c4c3dd80cd1d86352248cc223058223f44a38745051a0cfc48c49478df20e8a48cc47711fa204423880470582120c3458223108e216427d80610f76161c1898ef30eb523f623b885909f60b04111804705520a445f18bd911fa3bcc6f7875b18ca2fac24148fd9bde1da247dc5d705352306203840b1b7d227e7ca831291371c3437588938a4a148c016487f90fe2bf41e1899e90ff0ecc1d789e090d715a44e0486190c20ebc1e1893690c323ec1d9890490b3011c1608ff4908f011c133860b0ed119f6374867c9087088c16087f197b22f8c0c4470383ce1c0a3f1c1e7041d1eee37c82231936194c133861106991ee61cc8e6305211e7e1e188588f3727b41a8897e8f2f040408b8fd704cd1e4e2058e3e8f0b1be464d860b0e76011229fc53f1b2913262648f8a8c7b0eec31e41df91ee0ee455941db9d122eec2ae8b8c83b3171c5d641d387762a620e8c1d103b2074c0ef8dde83a31e140e881db1b491e166cd8d988f0339fc5db47798abe1de23bdc3af0786283c66e8a508ed70e546e7404580c2011480447638ec615842af88b68ec722a42b38ade8ec3147429281368ebf1bac778810116351d664ce89a70ad2266239bc68f0e6e0be461347578a9e15446e4475381361a443a0474f9fa21ba43d5474d84fa0b323a4c57700dd1d0e0c08f108e7f)))) (q (q (ReplayFast.packedGroup 6 0x2d62289c5c903b219ac289866f1201144e37e85c903b219ac3378149077626ac2898ed51381144e335866f0df216d44d68ec30a26196a2dac5110cd619bc2af83c919ae26d432d82890b6a27342e1c5cb18d116d62da8ef30b420d320a4c1d90cc219ac44d81490b2b0f14478414983b21984335889b17661bf44f2897912ce01ec2b181f90776165440f88210bce0db42e085c3170a2e7c2bb83970b5a089c0a4832492f33bcc4b0c3bb0b29226e0ec866f0cd6226c2e4890091370764337866b0dfa17244eb8961113627024b0c6fd077626ac3ce893a92bb03bc1b74901878a21ea429c20702ed144e145839c83b3144c0ec8852901f01ec410881f11fa00b20ecc51303b2203c37e89e507762a94151836d16fd23f608b8c0691db047c016480f901e144e28988ec91f7144476c48ed8cca40c437f86fd13ca076433283bb15420a8c5bd88938a22291a423c5670abe2332289c6710b92211c449851291370eec76a89aa8a2719c44e38513128d224e0ec86710dfa224c4dd83bb06da26aa449c70d0afa1bc428e8c250f9e32b442cc43f0bad215e0d682fc90871be419983350585203e2e48842882f081c2be8c0083b3105c40781d91de6214e1e288ec90a30a246c6480f906e105e0ec880f082e19c47798847878a21d220bc1d9101e3bcc3328ef10306105c24c9030901f1bf442386650b9220320ecc1d9175a19c44e886650b922ea20ecc6ff101e076424a480f8ce2199440789010b92257241cc3bb123d203e407883913b621440c18ef100a21bcc37f86710e1e0f1443a8ed5022e26ec13d850f148d214637e8847877626aa41cc8391dba3bc4083818319e2151241cc665101a24241f2902d00f640dc1a28cba901f1bfc41c8671108e203c67e89d0908f1724423483b8df2195441d8d8c908f20e433286ff175233f44ae4839965620e4421c3c313bd20ee23286b0907317245e18bbf0c0e1a7441c8edd106d20e65e18be5148520de1dd8aa4904f06047e6482184fa090c166481f84a62f22409cef1081e060a407c9610ce22402406c3bb1541201639082769007151477887f781fe04da35dc6990d7516460cb87a1042607bc3e943f387e61642151c57305451fce08b82168fdf026c2de81c88fd70b644fc47e9840e05ca3f3c42d0c491f9611082170a42147c12c824700590d861ad836101991f8605e8eaa8fbf16ec3e1838b0a4206a60d481ca8fbb10b403f40e186220c5407083708fb309f40164019803225e23ddc0191a211ee600c889a8f6f0064449467d803219f23dac01911f513a600c84e88ebf00643af410f8032043a2ebc0190bad1cde00c87368e63006439844d9803213621a6c01906990d9e00c83668547006415141fd803207f2114c0190451055600c81548f33006441b42b380320aca13dc01904f51e5600c8f748a37006428d4005803200123c6c0191f551e1e00c878681bb006406e478b803231623c4c0191bc106fe00c81be8f0b0064662477d80323d3a3bdc01916951dae00c8b6a8ed30064622475b80322d32396c0191621023e00c808e89ef006427b46df80321e2a22bc01908ad18c600c8788829300640a4462f803232522d2c019184d154e00c8c368a9300647cc44d780322ca225dc019165d12e600c8b1e89570064598436580320d92104c0190411105e00c862e881f00642a443cf80323a82066c01901990e7600c8e8e805b0064016439780323a1a1c9c6f303ad0db6288855f148d0cde0bd837a86571a4404d831485af08c416c8e72858303fc77842a9877602ca138c11704d9084e0a6821284db00644fb421380321ef43cc82e5112506a669d81cc82d3110c19540c5803204b45a440c381d60cbc1b840c185121e5205cc1531a990196694815f1b5d018e0a9814f1a65018634e89f8806716b43da402588123732010c09b0d220c5a00cc2a9004a0ecc1dd8021100a006477987ee8033008401283b305520eec40280190aee04ac79c4019804a06a41e183b300421fcc1dd88050552030405c8061104200cc0bb820f0de6018c0308019059900ce0d482a900c215f40b4821302de041c49d40218552018c1cf83e5004215f480a81688043018c1d282a91e7201840bb86d700423bcc09581830032084a010c6f90552018c2728025077600cc40980210f5a10b42268db5101d0096136806300ca215c012881f0752209c1cf83e5074a1be41604025804a09b40328857018a030c05c806300c21fdc1b883af06aa209c1cf8f6310a618c4138402584da019442b82a900c20b5c2ad8577107614440128393066e0db21c9c06300c20d141a882c7049a200a16bc26d00ca215c154806300c205dc0f980251dbe10344018345049a0b1a032c26d00ca018c16b802510a6300c32b436d82de07cc2064337820e14c216bc26d05ae214419b88270fca3d44632883b085a1444297850519090cde0318061075e0ea43fb8839103d0b5e301826d05ae1fdc1db8663103e0c6645f893c85af01940318061059a08c4311842d08fa14142ad879102d10aa61368c6f00ca018c03082a9073e0f9416b83c507820ee43fb881f03061bcc7b1823104aa214c4288ef10c06345442b82cf0c4610b423e83370a821b2216bc26d05521fac1e183bb0fba1f7c0c18f63046209543f4880d0fcd009603183e5073e0fbc413401998de) (q (ReplayFast.packedGroup 6 0x1df681d832980961a1c61884411fde0ca46c783ce8653012c305888b0d0e30c437c8fef08da13d43c183290efa230c398885e919b158c58948c3822a05c2445c6f90d520a2c32a485f80961a1c61884511fde1be4130806707490ca637f832888db11b40068c508653012c34386f90dde182c19487310f063fbc42cc3a5001a21460b68a1f02e90ca6025878312663fbc3438c3108a21be4130832900ce31442368174901f157c4a4478380961a1c61884510c161be4377846b18a20a243dc83a307ca016e37e805b0e551da647c83128d8f111c18f86e90c1e1ed2361c2db071a11643c34649830608341cf8bdf159d18c6370864685bb0b6c222863083bb379472d8e651c3a38dc7148e6d03ba0b72323c3a50746019c5ec4645817e032410745e781020e9229ccecf143d117642e88c30116222a0a4c55f0ace233a025c1490a0a012a1c9c70f07250db6006847c85ef0444298404b809614e4502804b0a720db417b845d1435162e2bb87c310b21f3a29cc36d009614e42c585390096158c1e28cfd10b9162e1dd867f1e8114e61b68539024a0bdc2c4c577180d14e61b6804b0ac63b542e383bb0c8a179a1b6c04b0a722dc41dd836d152d14e62c4804b0a72012c2c4836d205916262c4804b0ac6162c3238ef311b5191e2e38e211295162e025858b1de60eec288901507ca0f7c3d0817b207a2a322c5c04b0776171c1b68e21123d16262b1804b03aa2c5480a45599dba01f229cc3c51199074e21f872c8097074c330804b0a7214f61e288e28a73074c29e86ff0096198429c8557877630aa29cc67f19fa14e229ec1d30cc2012c0a387908a730f1442f45278f6e061a0e9c6ff009619843c8852716e63b540e945278a220eec5238a988a0715dc092817488bb15dc201c12b101e10fc28142f78096100c17b83c30dfe012c201845d1de23b540838f1d1375128e2d587228807012c201804b0cc219bc22e8ef11daa041c3d389bc88bb1174406866920b11176330866f20a9100e330866f078a21da17bc3c505ed0e9e2b489bc84cb00ac00f8264845708ac18b42f790ea19a44754273931a0efc43b41ed8b962e3a0a1c5ef01fe0d22039c8d7077e0112025c04b00e63b54039804b0df205240a183a70266047c3cc84c908b9050e039804b0b921be40a4814309f614241d38133023e04c41398ebf0f320bdc201847d03da417c1d244038de211bc29e86530dd61b1c0a842f78266047c3cc843f08d2214447641438292012c37c84fb09ea050c36286c308060bdc25184c98de21c3428e86ea89471bc425180110dd614e439142f785ee050a201c149028613d427d807300961bc437c84030946004417b86eb0a3e0e9c47683f185120e921d3cef100e50bde37c8647074d050e039804b0df2050c14483f108de0bda1f8c1490df2012c0398143051217240f682f78ca61844161c8ed1de107b637c814305161044144858b08c611a432488ed0a260a7401782f71041050e32a86570dd2184c30888ed0a4d00d628284f5006901ce0a48901009607b40a182c303ce15dc37c817702e611c403981190f32194a161c57708221be414583330caa20844bc41ed809624040a484c905861aa40f6878285870b0c14581ed851215dc28284110baa07b428e85ad06921f3c3e183f102321da2264c04b120205242e484c90aee13ec201823d0022155c3c182890c8e144c2bb8073089e11f22abd05f0f05132648081490b92012c2ab80bb0f060a242bb86f90ab2194c374861112f201641f887b50bae208426482670f3219f417b81990b111566480804b0f060a242bb846308e2175c0ba455788220a2c16144d9887e10aa02cc6e909b20162293ccdb08d20a6a289c6f1072e2b02161c6f90585050e1f28c028097012c0a1894707ca196c2898c0305121be44d686528a270a24231834c882313d428941d5828a0e3c079c5c70e56179c0ea80f31f89050e0a485c913ee1bf428287911c4d03ce3d3851118c203cc2ab855902863ae420841e388c6149c0f149f78a0a157c4da866f138f158c5b849b58ac626e23b0c325030e3d5c410404b829213d43b0828b00961be40a48509019a07bc1d14761809626d401a839e8097052427a804a86d30b94188404b9202052428484fb136a1bf42c180f90b921be450e865b05160a240668a250096417c507876106d2271c01647618de61bac7788fff02d90da600f89f680970a2414586f30292172437c858b0ca61bac2318fb5128e3dbc1b48ef1009603143b08d9486d30da44108ef106f63652512c6f30df21c3c4e586eb07be41240818527003e118c4fbc41d13ed287648081490a1213ec4da86fd0b06172437c86130c220e943248a0f1de203148324a0f803600f44fbcebf08f9012e12c8217009616224e5c3f51395276e0cd83f707bd272e1fb80cc938f3a4c83244d7803e135a4dac505029126b6308834c91db04cc476498f8b72110e22a838b04ee110c2eb44558b72147c1cb85d708aa0a724bcc6130dd218442eb838a92c303140e649018b9240ea44dc0c51de1080e1018176912f3eec1c548218e421c6c36645b589d208822cac55f0ace225a289c509019907660f780cc82930764330866b0a2616540ec866b0a26198437e89e5029216d45c282a312c110de10384368b6b076428985110abe052437e8cd709f2) (ReplayFast.packedGroup 6 0x97c125878300520d320c6c0c101ae00c402586f9031a1c4c7eb80e305120ca411483c708c630121e3c28b193613cc35843298c161bbc7f881b9042e169c3dc8d94831b012c0608c6d04be092c3c1818d078e19c41a0860b063e110437c846d122a1bbc3dc8fed06521be412586ef0c16097c3dc875b184612941f480111c5e05421f4c24b0c161be4377875e878f012c01880c118da097c125860b063e110437c89150dde1ee4216818d1fda0fa411882b7078e1d6c44688c50676218a1f4c9cd13820d040d8418d80961be406080310306092c12f83e90e263f5c3c4842303190fa6060804b0c16060c12f824b0df2035c18f857d0f0611b408b817481830f0c06042738d061a6478040c180620304139429f84c219942af89bc84c3157c4e041a38512038e30586f90345030681d80e300960a7c347860b00620fa4060826087d3038c06b857d03150d062af856710dd0a7e14f903a865310b4194847502d90ca6025860b0df21bbc50f85eb10de06c4438429f81c6035c2be804b0c161be4377829f0e621bfc42c429f9862015437c826100ce11a462840e381c6012c7f8842d18da1c4c3058fd90df2035c01886ef1582143c06085a5074a040c1458b99019e0ca42ad8f8d053d0ca62978984853f31b439087191fe217fc23483e881c7012c0188c6d0e26182c7ec8ff10df21bbc56080c10b4a0e9450f810308f21c940678c8d0e05030637c8289018220ec1a083a081af00c402580e301ae11342da845883ab19c4334829e81af038c01880d70ce219a45c28bb30652075414fc3c711e1035e01880e301ae0a7c006839f07ca1ecc42f44598062038c22c80e3006209ce1dd880481af060c01880e306520e3c06b814508b21d8206bc0d704e520164c6866513210a7e01880e300961bbc14f855b065211340358f0508fa137441e43a785aa0b6c374880486530ca44358665074e274a435c86b13ad0ca63388669176615a45c2429f8652012c14f803101c611342dac64904b6092c12f839718b616d433f8231111619c433482b712ce292419d8b5e911700c40718705878a1c12324c2d5042e191e306860f11d90efe347873086530ca402580e3053e40ec22685770f3e3c1c31543298096038c14f844d05aa02ae37086e50dd21bbc055429f80620ca43238649077e012c12d836b053d1c1643b866510f50efe1df803101c61924194839f07ca1e7442f866510ee2fd44de43bf81c600c41c783bf07ca1c1242fd01513ad0efe194839e84e70efc3328272877f26441df887a8d071a0c4f44705828a1c143d9c665202a274a3cfc68f0c620c7a3b0c7050cca274c07989bc8e0b275c07989c08d87169416d46838cca278a324c76120750a3e147833106210ca601880e300960ca422582c1051e088c323c647030640ea323c1830ec10ca6071803100960ca4111828f017a032c28685b58d1a18c47be44598ce219a41dd8aaa81af19c41e380d686533e7416a860f051e0b0605e80cb0a19077674486710357157c4da41a398a2195423280e99eee0e82071c04b0c1600c40ee80e30d1e2454823850d157e326a071c04b03ba182c01886fd122a068c38987210a1a02f455f80ed01d2038c41d8c9b0182118c237846905aa0b0481d83cf04be258428981aa85830d34825817883bb13742708c9a8347182c37c9047031b326c62884e105161ac2086c3bb021900c62828030828f23b43d940b98bae3b82039c01b08b21b0c22386ef063e1ba437286e10b6900d608e8e30806300c402581470d0e06fc0148933089a3d4437083a303ba15dc1f28ea309f620cc01a823f00e61caa018c04b0d0e051c0188f1306c6094423b82d080b70fd42084031828e012c3438831037e00a402d889b00961a1c0a381bf00521bf427d805b0af617540d182c10b06077407c801b052e0e3c03984770062404c0c684108063375c3e48477017200c2160c05b0096051c34381bf00f60454809816f03fe104202dc04b028e1ddc02d81a300961a1c0a381bf00521bf42c181dd085a0eec268810c83bb1a1c18f8cf30c561b8474a40319b0e35346eb80311bc9016e02581470d0e06fc0d1807b09f600a4419805b0c5605d40bb842d020e03fc08081f30e0a061c37f85ed0a6e2dcc563890b16e9016e0258687028e06fc01484fb106601ec80984110f1611d418f86e91bde0f9401a81eb030e016a0d1c04b0d0e051c37c860b050a411c628414780960ca40a3885f1ea1051e02586830d0e222c12f824b0f0600a43ad804b0d061a1c445825f04961e0c12d8147058215120a3c6830096222c12d815d04be1bf427d83290f3e160c343824b0f0600a40a3885f18ca1a1c27a8833208e11dc10686870c8e02bc37186491dde09ac5ec81a31756061c46b81dc9117012c1948687071a217e34386308f3f1a1c3cf825f049618c463284410f111e7e318838c8f0716943c3831e8efb064c39b46838dfa1e0c4334147828e19a4341877d0ade21ba341c5690d051e0e02586870f061b1e22685770d8d1e0e19487610abe158c3be4761828a0e3c37e8b6901e6389a0d1cbab03d6068c77787608efb2dcc33489b88653012c3438c311fde11043be875b0df21bf402584fb0d0e30c47f7877d08820f3c7f6832908da24cc6118583035703e4106860b0df21bbc0b68fd7143e040c65081ab0f3d))) (q (ReplayFast.packedGroup 6 0xc1e3868b09f6027c18983170b0e0b941718657019a118c016840f033219f4746865480070d94424800303051406280870580621bf443f866f07662672280c50120291c0e258837a87971cdc12d87f2878f09645e4429385260b3a07bc55f138d01ce01883ca806b1a1c2dd8f51089a01cc37480350f0d00de1e380f70d0e00dc4a1877b04961e0c014875a8cc322b42b68ad48277172c09d45ff8b4a319201bc3c701ee1a1c27d8031006e07540df80290af6134466a884b1e423d621e3c3c7006e19821e3c0f71de60f1a13acfb504ea11f207bc50501ed0f1e01b862681ef17fc1e387030d0e113407b86c703f91c0e01b85ff078e189c341866180620ecc1e28c408c4f00c431345ff878e17fc7a8844d0dd200c437e87d118b6152a2ffc031006e0f2e37e85fe878f0f1c1e58037006219842688ab519a91986778832103060144063835f0486151414a8279033a0b3c03d81368c4f253433084d187660eec52f43c7879600dc01886fd0fa23bc41908183018e1f4c13c83c70cc221fc34384d0878f0f0c1e345ff90fe00c4330866f078d134612f824b0a8a06743c1449595de15a456c43cb8dfe12540188037079613441d98687106206fc018802900360eec1e285ff0e521a740598789116517fe6db83eb0f16294a268c5ff076633f449843cb89f600dc01883cb0cc21ab4394869d1f710f2e1e583b315ee282c56c84d1126117fe1d98aee892b00dc01883b307860f1c3e08efb134508d623b8150806f08d401b867f006e08d401881d508b3131c217c07b0a050eb60c1824311350c7677981b18062299a01bc505006d05be03d831c806f1bfc11a83ad09f600dc34388111fde06fc216844104aa15ec37e80310362332a01bc23500fa05bc1d680310306090c44d861108c600dc34a87291f8a23fa01bc07d07f61bf43298657006e1d1477985ed0b0607cc567416f89f60eb437e803119962534263821d1eb210c403d85ed0a6e07cc083816e875b08d403e81d5075a20447f784410eb50eb628083ac87d3195c1418410875b0ecc1f48459092a10bc5ee86d30dfe291a11ac031046a0eb47f7825510221104228824b0f12299a1d6c505075a189c11a803107660f5c4968dbb124d0eb62828627046a00c41d683d783063bc4190854501fe1aa41418e6908ad0eb638186ff0c4e08d401885ff07f60f141d983d7080a102c382868307591c1610688a51166220416c8dea875b307c11884fb07591c0e01882350c4e0d7c19083450dfe0f5a341c07b025615dc0ba43d787661a0c20681f915762bc450383d705b2215a341ccfd11fd0c860c1866906421512334c1830ee60622324c12b1ef1189e01886fd10c2141401886fd0dfe21fc33783b319fa26722ffc15d0305140601885010f8117ae0c18ef10416418a280c66f0d59125601889950cde2af21d6c031075a280c562849515b50eb601886ff075a140457c843119ae16a636786228a0306bc50484958e52022c2d482fe875b17b456442358062125448a8811085a08d41d98a55122e12cc4f7423580620eb424a8fef126608c401886fd0dfe08d46654495877600c467084fb0a020eec1d9803114aa27bc01886ff092a1414793449583f21db424a87c502f617041138a58875b1bf41d686e68b6b15dc3e745a98cf612ba280c5010b4700c452b4501877614040188ce08a0300c427d83bb0766295452e89ef09a310c42594235822208d417b44a5877627ba22cc031141219bc4b8442f80622b5c337899887d300c457c866f13450f2e1d98acc81af08c406b43c787662682194c68b0e7d0b763b48310853f1fb42a3428f8a420f3a139c3b3188d08a637e839a844306045f441fd8062131a0f5c3b303f902560c4854503d602520d8c1b11095087e2d585ee83fb0f1445741d580621f420e6c6870d8d010e02181cc83473dec165418d866a0b3a035c4451ef901365f1828e8097013402881cc807f1a3416e4031809600c4035803f0776113407b80e301d20634332889d0ace03043c88a9881831134060418d809601ac01f844d01ee00c407180e90c7903de12a864881e70e5c13b40c18ae21eb41d3851f0a420302074c44d00f615dc315860d0a3e3b1a06bc2d505b61ba4306860f0e42175c110403f878a0eec03580310096035c01f80e90cca1ddc54140e98eee2a1a01fc04b00d61ddc025806b0776035c01f866501661a642af85110fb63cb46bd89fa807f012c018806b077600fc3bb88a0807f00fc21684d0807f012c035818d0abe0eec05980310a22035c738804b00d603a41c7803f09f203cc54e403f8166181c40c881d14f214c436a86810a5e3bec01f83cb043e03dc2178500831b095440f8217022e07f2074c7771555038e5be86f9050a314427580e881af01ac018804b0df20a145be8c5109d63ddc484806a81a329e405984891525030612b8245005901ae02580d70182034422685710f5a0e9c035851f0c5600341d240d1809600c4060860b01a21c4c07185a90346144a071c04b0062030406b80d10d1e41042268ff12096038a068cf49009502e61cb80b881830304018818d03aa00c40c68705018300c40c680c101ae012c30b81831de615f412d825f04521a343138ef1014a0dac1e186ab053e09cc72c8e3b1b12102c70185a308fa353c00a80d11ccd08a6060804b0306) (q (ReplayFast.packedGroup 6 0x1a43418094826b01bc3d64095812a14140174095812a00bc1eb802f000600dc2ad819909f60ecc7748bff187208c421682170266047c0d1879904fe08bc17682c8806f000c380402f8b92077401b802f03ba04d415180030e02157c0f8413580061c041d9813483bb17240ee41f1863a2b720eec273005f1724017403784e200dc0c1402f800600bc03d81dd0afa141c27986c1068a0b3c1418203019900be01780030dfa1c040f5c3b30ec50776017800300d301a4380409580060ecc114870080d30ecc0f8404b892e1f32017c02f09323bc40c1811f08ad00be01781831de2090c476803788c60c8404a828300d100be3418037005e1eb44c186e30dd2148428f8133005a115c025402f80de184c121827f005e08ba037c44f087e23b41cb8c9e806f000c38085c9006d012e13f822f1d36195201bc04b0c26090c01b404b8ab6012c037842d03460a6c10b8253072d068e08f81330f9e23b41cb879908c608f4215406f83320ecc6c98af10ade22ca025cef900de011e28f88ec806f09fc16482cd045e0cbc03c836e805f3a6c1768c970cad000e01880030cca19c41d981a3005e26843bb84d0805f00c401781dd0096068c37e8047006e20a401781dd0096105c023402f80061994018802f03d61342017c1eb00621f44018804b0766068c0f5802f03e2003c03e80030b46335401883bb001e27bc5298c6105b210b47f98e7283d7012c0ee80030cca19c40d183b300621ddc4d089a31fda011c03e8971132a0b5c0c1404b83ba068c26786c7009600ba0eec1fd0062299c3bb81a38766000c338866b0062267c0d181dd0afa07ac023820702de25320f5c1dd03460ecc0018671006219ac4cf8af9054600bc4a98c530a762b2c571850f101107761d98003006219ac0d18aed03ba011c779894c83bb068c0018031076619ac57c8923025619243a48ae31baa2b2a0d1c031000619ac0f541998ac61662025c57702561c843d840378b6e081c091875d009615f448a8fed040a0282001c00300621bf41cd81dd1de6068c0ee81991daa00da0d1c00300621bf41b2839a804f1e24013826c8333068c1d981dd00060d940cc82a31de6011a18ecb89145a305c58b430f887a0eb2025c04b025a085a0eec003006209ca0dac5190b961052023c02f008e077433886ff036907760188003005e011c3bb8e76808f00c402386fd03ba19ac43f41dd80060c74023c1dd0afa011a138c2711de1011e03d8003008e1e9c083817483bb000c017830f0eee07741e58671036b1ddc0188893036906e612f81b8879700bc18783658eee000c18ec0311ced0c3e01b866b0062351401b866b00621bfc1d98cfd15d900de0018031006e24d2023c3b3008d00de0018031061e0ecc01b430f876633f457942cb85ca08ba115c257037108a633085690ade22a20f8c5630abe2b520f7caf30ad22b720eac55f1505073e1a8833a83630b54306862a805f00bc0d183bb016600c41d9898713dd068e01880030451034621687cf01a106660188afb0cde26920b9c7a7129504d62b18af280e7157c5bf40378062011c2b48af2805f00c43e8802f006200dc17c82511e5a408c23b807306b63c0a039c7ed061d00be01887d10006003c017404780622b743358ad6806f000c017c0310dfa0e6c335894c8007000c023867f006200dc017804700e613ec0d1404783aa00dc01780310a02189a017c037000600bc0238183048e09640d883970f1210fc62d40ad87f608340f84059889e014414e404783aa00be27d802e80330e5c0198135005a10fc00c40338aee01641c5402f806e00bc05680030062116401780370a12000c019824f11f209041cb804680b315dc21d85d6808f14241b1868b07960b744108f950cae336c3ba403386c61a2c023402f806e14241b180030d1600cc126802f062e19fc04f4033806e13d428480030066073c02c83e902e60b94120827f045d05ce3b5839708c610fc826842a806700dc27a850906c6000c345803105ba0d9417184110456093c019855303de12c426383970aee05cc08c85d70f32118c26c4033849e0e5c0cc810f0f32118c21f842b047a162c7d6803284570d8c115400389f6000a0e2c363049a36ac7ca82c88007103c001867d063901061ef8189031e010406640ad8d160d8c12683171b560b2c7ca84710cae085c05686c5038919f601b8edd081f075401b80310a021424207450186c61a2c00782510a01103e20786268a030b240be8310881f103c01b868b06c600c402382310a01103e27a80370006103c1f4c363019a1aa414182e307d20b2423183e30326043a207c031006e000c1b1818f081e079c382884905a60c1c0e4867d10411c16018870500f6131a382c03706c60b42207c003031e0f7a0e7c097039d000e284800284571a2c7e740738f5201ca001c4f5006e000c194822a83470d8c34581a31b5508ae001840f09f608aa023c0470591068e0be824d034508ae01b83630d1607f4126822b042d19f634a894d13f23352293c19b0a4d103e2078037000613ec03d8f19046200c4280c6fd129a332c7ac81af19a9103e01b800306c6307a165c04705950f2e1b1868b062e0c4c1208d4886cb00741208f68800706c4018803700060f2c3e8419983120f7c17181990199000e2828073006e0754018850100061a547e287048007) (ReplayFast.packedGroup 6 0x8342ea8641068e07dc39281ed0aca0502398c62103da1caa392c6ad196a09ba38ac2ad0d5a09bc30186210cbe1162389c6470306094c12680b707323bc43fb854507f6156c10681f70db1191e0c18253049a02dc40186468e0b1fdc2a246d988f6057a323c183049a191c0c183fb041a02dc36c80af01f20b1456746d9816e160a364d01511d11b1e063863b05251a0e80a88ba83ef0fbc15688fb03ee2b5222cc8fb07622b7205bc1830486094c05b8135872e04d205bc183049a090c05b8ef1023e1164476843f0f9e184e0d08541818e0c8222cc183016e090c12682531de20e5c22c434787f6184c356893d04dd02de23d83471de215040c182430e1e02dc12686f30d920b3c14a85a185060c821a3c47b030615d412683fb041a07bc3238a3902bd02de0c18253048602dc2d080791de2047c34188ed072e05a421f87cf068e0682341c18304a6090c1cb8183049a02dc778824308b30fec476843f0f9e09dc2ea871b1d5a07bc3238a391a6a11642b28e4c8b4302dc0c1825304863bc408f85a111da0e5c0b4843f0f9e068433ec0bb068d168610688ed087e1f3c057800b11ae1caa05bc47b1de2150408f85750e6a060c12a824d04861bcc05b870f0e4623b43498321018e032c2ee81a1093608fa05bcef10a82047c2ba818304a6095412682430de602dc2d081ef147219c669a872a816f1cd41068c91016e25aa337c1f911d111662ea8d3508b23732335c29b1f6e2eba332c5c7176919865088351161119467258e230cf63942251c1ef1471059638684a282a705946e581531a8d05960ab81651a45191e0f780f5917a22dc1bc81ef0016223c45e8bdd11e902de1fd8091016e044c07a81ad0559190630981ed1b9a053c6fc415f8c82057c0a78d228c8336940a98d2c876723bc1d988ae8c77031c05d836e834306843e946278baa235c72646139b9e053c6fd460d91ea237c45e88ef118e2fc444745e39e8e323416745d790561cac2e38bb88b9f076c5c68bc719862d9a2d1c43116c9164e68a882b0b25168618a802c8b332ffc3128b5d127a10c45c14593976215a45c141ed83da03f20a0caf311ce1e040a08ddc86db118c2d3836d0cb115ee167865108f910962188b8c83db171c09d865f03d900e62318015084a1bec01c86ea8af329445e78b39182e2c221f9c881110622241f9888682c3060c123889a82a3290c57d8bc3182e2caa01cc01102c205443a280388157182c05542e795fa0b9c5cd456f9c02053c6ec44d98b96237a25bc06309b212da2b5c5b9099514fe371842a896f12dc69b86371a791366031815f02a636a431d8d9e896f18e46a54391896e20ca032c065072a0e446e5406592fa3842031c06300c91346014801f026d131e36c8216895f0d643558e6e892f0c0c7fe405380a6015410b44958c22184c161445991d2050457a40fd8b9603f2229c0ed0a19103e303869d1216153c32043198abe2cf213dc51d092e106c1a441ef88a60c641d981ef04f50c660f783b308a62be400183c3134600bc18c8afe84f70f0c3bb89a282df0ecc0f7827b081e081c00184530e020f0c2ad816f1345114e0f78cd484f70ecc0f78003094a2bc20f7c1ef08a609ec00187770d7639da229c1ef00061bf435d839a83df14140f7427b84f60ecc37e845310fe00bc57b86070d3a1a0477d82d307ca062435644538006116413dc27b0dfa332c0f7800308a613e47ac4453a05e253213dc40f1daa07bc207800304f63d6427c81ee84f725342b98c39085a21043e7850f1012212a0f7c40f03de114c24a83b304f6000c2578700892b114c00184c708b21252263c4530a7e07ba252c5630e01114e37e8579043907be0f783b3094a00dc22984af8dfa0f0c3bb8758894b0ecc20781ef00063b5437e8f59098e133c22685b50dce212c24484af01161292263c6fd10521364007839b201613420f7c0030ad6164c24a8bff046226cc1d980030af6164c24a81ef006e131c56285691591131e817892915aa3ebc50144958766000c2b7870083df15ac00183b30b260f0c20786fd006e1d6401784c7092a402c0f74593881e3b542b5457b8ad63bcc207456f8bc62b5a2b5c0030ad6103c00186fd043a3d644a68c39085a16d46ea884a8ad71bf410e8c8f199509ee095827a8a7f103c29cc12b0e91140630f86cf0a6913662808828853f0d8c14f44538dfa08742b48cca8797157c2b18a7e851f181430f85930da909ee22983cb04f60a3c63f44c780f63c6224cc3e3109209e21b4c02b06c6043c345836880df260c0378247042d125e28e8ba5044d103e20784970dfa131c3bb854a892f0ecc1e28003115e131c22cc8bf17fd086638685ab0431008601080c306550476097811d0f0d10ee5e18c79177910de29c8136881f0ecc77443e98d0e3a8a054c0a90e6d0f5e1cb82e510b50f2e3d5864718f5051e347844705f2051a1d5c33110850d962b98436863b107429f43158b5e16820f4c0ed03d10bc6014857a85db1c542e7406b8c1a01aa13dc51f0ad505560aa826682931bcc13d40858292213a00bc085002d0b5e26883aa85471d6c0c1429b9efe21740fd89568453158c40742058abe159c45c41fd804e01ec2be8463087a11f20d1c31703460c520eec32b0042068e1ad82f0812b0d6c164406980a6116a017cedd0eee172401785050006))))) (q (q (q (ReplayFast.packedGroup 6 0x9c2ac8027075a002c0e2800b0096009c008867f0a1203f401c8493105a156c2c086e303063bc40838f1d00560bbc1fd872b0b822b1c4a78b93093a08440668367068600340af87911195012e22083e88073009c008800b02de19fc1fd80fd00560bbc01c84fb014a1ca45a1803d0096180c0568431117e188a056cad11446305c5b2403982de19fc23180390cae060c779800d01f2160c05640fd804e002c0b7867f147207dc249855b112502b60a9865111e9012e5258bcb182e2c0a01ecb8b0d3a2e1a005c03d087a004401e8027005602b4035804b001608f407e81fd02a103f601e802707f6002c025806b0322175407e8e531c82187430c873081fb03f468a813a847b01ac1fd8e57032207b42ea8e548323126c29187650322253a005c0270cfe002c0fb419183223d4a0fec69908762be20eece791d4d02b612681dc809700f400880270c2210f4231818d1d5e00e201ecedd007a012c23886c705821064149400b801619fc3ce80ac80171584779800a83d708c4310404b88c600f676e803d009603c623b81ea809700f420f802702de00447578a391dba03c201ec0270cfe00f4008818304aa063402581fd00f21c220fec03d1dba00440c6847b03d70b044ae8292831b184429f865280f31b8c370842a809705bc1ac8a3907f6390c76e905d1a2a15e201ec011085200f4757804b00f208f424e850c8097136c5e882c1052500f6013801104e600e620d867f0852195c32981831de6160c00682bf0af5004601383ad004e00e401e84eb00562c840258011092620b437a86b508e60632008c3fb0021012e01c84630d55004600886f308c61bec39d403d88420eb201cc3fb004e00e401e801100961a243628c6a814b2cb457e81eb1489014e29b852d0a5d012e013804b0d561bd435583ad09c218443e6404b87f600f4013816f0d562afc7658a390096009c18780388097009c77980270cfe08441d6802b003e1844215858301f2372c3db8627029e37da01ec03909f6009c1d6849b0052139c35886ab157e3b2c19f803d00a61bd402540538e6a166c635403d834e16f425f8fcb12f606a201cc695004e029401c803d092620b42ad86e30dc23bc40838131075a10ac216872903ee1444299403d80721ddc1fd80a50022009c33f81fd00a6116c01e841d0d561bcc37a862e84eb11d438441fd83063bc4129811b04ea07f437189590cb21aaa13ac7990d5507f621583ac83430cd41b740398d2a00e401340b789ea001c80b86b4814b009c33f84e71de2041c05b80a509260e6416086b2816f1a542ad8729015b3c740fb40a58d2a00e60b78a32804f00e427c80a50072009c05682711dba02dc01481a10b5e148c19285dd01960c8205bc0271dba1502052c039004e02b413880291dba126c3094039815a00e42be807b004e1ddc76e870f0de614143498c74807302b476e80b7015a3b7440f80a5030609c4379807b03fa108c01c41fd83fa02b403d802704e200ac76e8275052a0b3c1af832084eb009c0fe8edd04ea168432b42d18f26382213ac6a9064107f60138edd05820c82013cedd004d03d68198310804f03d4282802681eb009c13a80ad01ea009c40f81fc81eb1ddc07a42c5965a2f1c4698bc081eb009c07a827589a609ce0f78359146503d607a80ad004e0fec379839903de1a4c51c807b012231d20fbc3eb07de2ada07ac0ad0afa009e05680b7004d012e3088ebd009502de03d8d7d0b02124c363817701da1352013c0ad0306090c129802703de28e40fb8670804f02dc0c1825504a6090c05680270f1207bc51c80f500f608c413986710e521a5439582750cca180c34e86230b462e2a13ac5230052118c32b8275057e20842f7427383de28e4078c5d70af1009e0c18255016e07bc51c80f504a608c4056855b0ce21ca41398699164e1a742bc890f01e2009a139cb8b1f7a2d92078c4630486094c3db87290d2a1cac32b85c1057e3bc44108107071205ec07886d30a622de456f85df163103d65968afd178a0de407a41f7862a1e220f5cc17178903d65968bdd148903c61ea8b25199e24fa05bced5015b02dc05681831de23b741298704815b02b42698edd015a141405b80f104aa07dc07a81eb04e6362c1d942ad91ee345447941f781e2095405b81f707f60ab40a982c5001a0b441a3c3b10ec50b461fd80651c5a0f1433042ad816e03c412a81f70ab60ab41e2800d08e61ca434a865705a234544b488fb170d0b465c688fb12dd0ab60788255016e02b40fb83fb0bf2057a0fbc2ad0d5a28e40fb83ef0ec507de6c5845883e323d445e88f7142a223a078c0b7098e01d405682d1059a18ec198839c815b02dc0c1824d04a6200c7788183015a002c1268253048602dc09b84d10fee1a0c08082ef01e23b8c0a040f180160fec10685d511ae0fcc6fc8e2505b21202056c18304a6093405b88030e26191c0c180b71de20fec129820d026e13443fb8101015a124c36c820d04de03c42ea86cb03e213ec25e8349104213b45a28f5283e30b1415f835f1a1612da078c0f102830e241c8818681e3124c2ad83fb041a050407882c51501050615688fb144102b612a8253026e04043fb824d04860bbc1fd8231041a1aac0a081f102be01e4162800d068602b42e081f10e5502b60568795030d07c638a87250ac207c20a0c6ab07f6) (ReplayFast.packedGroup 6 0x9f466e87090e22150c01140ad8eee1bcc12182530f6e18543754099893603da017c0b7015a3b7400d88ab005e02b43bb8edd030608c477881070a8a05ec0a88ed5028602620a8c01b015a060c1218ef11dba05bc2d782530f6e151407f826d09360c940b184d1026a3d4a04cc2ad0132333c5dd8cb51769050e27c801a827716f43db849b129e28c47a940ad816e00bc0c1823104aa0d6481c80ac8203134415a81b6816f13ec00d40ad96662cb465a8b388133254449d895a80e724ec5cb403996de3e1c5bc40238132008a013c84500f9006e00d80270306090c76e800b00fa058c0808272804f006c0058edd1de204b401386f7074a0a0466e871b0f920e8c7b78f8d0391009e00d867f0eee00bc0c182311de600e4778810700e6321c01340738a0a01ca013cf1d16c6009a039c01b005e19fc0c182310eee09e200dc00b00363bc4083818304aa3b74017854502f602b405b8073107e064455a82b9055901ce05680b70036060c76e854504a63bc43fb800b020e0954118802f1cc60d6467c8072816f006c0c180ad00163b742a282531de21fdc05b89db048601ec2f1818902030fd41ce40ad803602dc76e800b13b609cc080805b003602dc2d681831dba002c12a82431de21c3c3498fc30e6a1bdc2ba80ac8203060c1298243026902de00d818304863b740b78ef080e701cc2e7905d196a0ab2039c28d16b6258c17f8a448037006c039807980161bdc66e8eeb1c1a1c6c2ba90651de20e941d1810102ad01ce00d800b1dba00bc778810700e61c8438d85ad0b561ddc0c18231048609c4156828d085a071423f813b00f60d340a18079016e06641d2414380f6404c38d872108c21ad40cc882108de0e7c2ce8176827700bc3bb82ad030608c401c80f903e208a2039cef100361bcc03981830486095412981f680e700bc76e8ef1020e006c37186e1028611fc0a8841b030634041188073038a14141384073830608c43708ef100361b8c0a181510836340400f802b002a11fc0178edd020e192409a87cf02760834039855b03e209343358df50e521cac3328637127907160e282b90f1e2e2c4b68b651fba293a0a8c143094212f4064813f071104ee09d8eef018e0542126cdd3058a0fac5a18f2e83ef1edc12687b8838b2f145e0804b0ee105ce22683a68037002c3798ef102e61ddc37b81c519ba38343888437003641920e2c00b128205ce7788107005e05cc0c1823104aa09c40e2905d0a0a34d448582c50e5505ce0178edd1de23fe409581330306090c12a860d026a34d42ea820d03e207dc6bf817301162c3c39542c587d62cda0e2c21f038909e613c82c484e30b14138828c85732e1c5b082b917690ab65c0893b175d0a4e2128b66851b188c36786030a6a2e1a13cc21f04e3417465a8bcf16ce06bc5c6404b80962f1211ecb870aba2ed2114c5ed16a63ef45bc421f8c462c9c3018bca83ef07c44ad8e7d12a905ce51b8a3d1f661f12039c88f118e21947d788e8805f3b743bb802f00e503de7a9832480e701cc27d800b01ee19fc0398ed50a0a07ec7788ff9006205cc106829b1b020f1422e41738062060c118817281ef002c0188183046203dc282807281ef1c0407b8bff127a12945d841b78c2a39820d9c3e50e51066615f86cc82af0a0409dcf6f07fe0e22039c02f0306094c1218231047a04ec005807300620e5c77881570ab621040cc81738c42180c2b1853c815b047c09986f3005a169c056413b801601cc11e855b080501ce017823d00e622fc13c4073801604ec0c1824302c6207c7798ef102de1edc2a2817b020e08c4138823d006207dc27c859900e60c640b981b3036e101c045882b148107de0c182311d1208a42c9849b0b5e0f941928edb0cd104ee0058031047a087c0fb813b030608c427c859883ef01cc2af81f6843f060c12182311de6207c11e855b0f6e0a3422b83150452087c28d8fb5105d0a362ad88fc84f31bf44238779196a0212114c0f704523a2402f8351196a0cec2af8b3e840b1bf4102877911a6021209dc1f51d120fac68a813b0e5509ce3348281073d09367948142847b07ec00541fd8d363cd20fdc0310e0107de0ee8f351426234c51441f58abe2332027c04f002107c60fa81fb12b507165e28b5b17823c845cd419192da333c5dc416f973209e40b1c0c705d621220afc77302bb0624424840082af10fc476415381de1cf47f1836e82a304fc11340fd8cde2192079c133026902b609980f281330d4c016404b965a0b64522403991ea231c47781af11a9009e5c58efb170d004601c81a88017002c282802700963b740c180111de6095400584d302de02b412183230cfe0264042876318f2130204cc09905cd02b615683ef116d02962b7815702c636ba050c8c108160a32048cda5072a379a025c00b09a600441394039814202ec0d34011804e00441d68edd06420a0c73480cb1eee33fa008c027075a118c00588d9004e05bc51c81831dba057477881310eee3bcc1fd804b0022195c0f8800d02a5004601c869514720fec0488011068e372c2f9840880230d1c008404b9dba009c0c1803900162364779877702de28e40ae83fb0de6012c00686570d2a28ca048c8f5117a23bc3f5888e809716dc04882cf050624640f8815f040217ec36f896a80730afc32b8abf034100461fd8ace8017)) (q (ReplayFast.packedGroup 6 0x9f412081d305521a7403a42c3849e180c0f5424f81a2055616584f9059615f41a3824f0062185c0b58b690b66055400b8207144d055637c82c300b20fc40aa43478b92093a1a1c4f9002d07ae01884f903d6005a127c343049e0b2c018816b16d231f423b836486870b2c20b824e867f0e74198c28106b60b3a190c3bb07862632127c24f059613e42be80310c2e005c0b5882516d216cc02c801904460c84216801704621892190c4e50f59093e12784f90595093e00b824f04820b2c02f80338b6600ca04ac28101290b2e16586fd0633389c18ac56303f50b2e16582ef806204ba165c2ef12a60b2a177c30505dd02661e18098851b0a34380430f87ca10e2148c70d052107560da85db03a906d61dd81b4825f04bc380405f8016005c11880310c42189430183bb00bd04be1dd83ca80eb1b8411782d313f1015e04b824f00ea113c097805683a709f41d240dd83a60372165c07b18fa15dc29d844f087e1ba4290872d021e09f411782c707ae2cd41654305889216d41824033872e00ca182c6910b72112403d85770e9209dc0b481190dd21154087827d058e0c143a042ef802e0bae118803105cf2ffc15442d58f5a260c37185210a3e04bc3ec83a485a301ec1b242cb8aee04943ef42c5997a18820d5c1ab077a0f2a161c02b1ec100de01b8c1485332ffc1c0828e845316e42bb8442842f143c26241b58abe2a1a00bc1b50016005c02683c50786085c11481071bfe09e63d389ba836b005c0268279036a0eec01884a5152d09e60268017036a0eec1e1898b205a00c41388505101a0174552421b878a08a20dac04d129a005e0c1801682ff0f141e1886c802f005c37e88950c9a07bc0bf8271077629c453a85631c2505fe00b86fd112a19340f7803104e21414086c3bb14ea29e402ec69b08261ca201bc3810c41005e0c1810d00ba07bc1dd80370796158c1dd8031071e1bf4713891d04e22a6440585290c06407c49e842d0b6a09e402281b50a3216342c786d502fe086c1be8016821b060c02e81ef01a300c438083bb102901760c1805d0b6607bc01886fd0e02156c068891b17fe0a3c35d83810a0a346a068c1ef00620174086827100621c042ad8505077602cc7388c390d760344797410d85521aec282863c80bb07bc0188701021a0a6413883bb016601742078a8285331bf45b4902f12350436086902f05510a46378851d195a162a143c03104f70ae4380427994fe16d454542738c060a6449e4271850a0222121c5ad04f505a628f816880ef01dc04142058c1618c20fac56111f507b63268ca48363156c3ee411d8f4e26fa073c92f0bb9017e53a8431150501360268271000701346c8804d030607bc001805f01c30a1c380405f9fde3e6c1428b7d059a039c0d0404d809a017c070811d05a9068e1dd896481c31134026c03703060ae401b855b009a038403d81b081c3060c143404d830600dc15c803700be07b40f78183009a0a1c347807b1fb20be437480e1034606fc2a68cb681c31ba465f80e0809b1a3c6258cd30dd21b842d28cb7074a064c7ca8547009907b602f81ef0306000c220845103da07d401b855b04860814139810c84871bf45b48c8f1c4d0816148824283eb07d401b844108a207b4102855b00be060c0f78207050e090e03d88c30fb20b320fac03700be07bc0c182b90b6e060c10382430b4a1f1c14341ed88a2017c377868718963c6c66986e103da141401b818303ea0eec0228c6883db1bbc17881ec81c31a3c0df84510b4a1e1c07082ca8487064c08a8e910209017e02f8243006d094e2d6819d04f5017e02f81830006094c38082871fb2180479684510d1e03d416983bb016639c434042538306017c1948253050e09e202fc05f030600dc15cc3bb0b2909ce2b4856d2005017e0c1800305720b0c01b805f1d120eec1a8827301650b0e15c81ef0306000c6258701050e156c03d8c1f02ee37bc32284aa8573060c2be8505006e0a1c03d8177052301ec60f82cd06623aa2146c3c303550a1e2af8b6884f331845b4411d8dd2047471842738d321af2138c68f18d909b622884410f09095627083cc84a710b4679424d8aee1ed2121c55b02e503865f1828701c10596399816484530f0c43a41f784be02b20f8c9fd0f3505263db814883db1e1c3dc41dd8cda21f20e2c0c9094106de04c81b68387070c3338b67011629420e1cb610116292a0dbc87d0aca27620ccc905136e022c4bf416396b62e6c2448bc482af045c093802c82a32c942ae8b18828727ac3368bce827705ac4b940f7875e2c0a079c00b0522060a037c06f01e600ac07b41018aba2d4a07bc183048e0b0a05bcbb90aba2e2a056c24b00f102662b1856710e502060d589d90aba270a03cc7870bfd013e1cb8ee08037199c4b4400b80361724005402f96f210c45a940278b7a1d4a011c1a9009e071a00dc02f00463b740058027005e008c00586f70306094c1218edd1de21c3c00d814302c605bc2d780ad0f6e0262011c02f0eee006c37980230b7a002c33f883f0dee3bc40c18107025a046c1218845074a0afc1d68cdd0e121aac38c87110ab604ec04083530996070c03c8f1d03b901e62ea82d103da38f42058e06804700bc00586f71c1a002c7788023005e1bdc3bb86f300f233743888100804700bc37b8edd00361bcc08f8133074a) (q (ReplayFast.packedGroup 6 0x3c540fc817b010e0f7c7ef831684fb001c0848e2700223e240f9827b0d16246c5ff823104720e141c089af1e2a1ffc1e9427b800e0424008827d132627fc11b827a850b36ec4d7427d8022001c084850b17fe246a13dcbff016507ce0f9800700220424139c7f90d822aca0f9c007021200447b386bb123506365928415172d0616084800710cd042637b81091cc60612019c4310065061637b81f3030608c4416818d03b60f04473818511c9063637b800703e63bc408389410e12156c3c88f1d1371058637b82150e2220b477886ed0566058437583a5084e1074231828b12320632031c183041a0e94006806282b73edc0ad8f1c84e319b434d827284c70f0444e424190ee0ee44c6422f874a3c2c1d1421f83063bc40968483074907ce00381db03d707ac1e083b7113107ae43983b91311076e37b8b0d0e11075615a83a317b20e920e9c181152906ee0c08a68816b228c0fa8924813f06f4189403d8baa34d47354007807a134c01e883f000e002c04f8eeb0ab6172405a409f807a001c0058eeb0aea156c58688cb11322394302809e816b06ec05a8791021906ee3c8805e825f1e44473410d87722a7202fc59f153100f602f85050022002c003803d0022002c00380dd050a1be40ef86990e520f941d0405f8022001c02f810d0016040455a80dc821b004400580070d42017c0808b5101b900f601e81df00ba040647983b9155900f60ef803d0cbe0ee447940dd9eba02ca02fc0070016004448483e50d920ee4791404f86c20b3a01bc88f077227fa017c92b11a9001e0178007001601ec2be85c90406141419f857f0afa00440278037007a017c21884f91d75017e7aa8ccd020e14ac1c1811102f230541038968806f13e4027803700be10c414981fd1445013e5c38b8d151204bc5174037921e00da01ecab30cbe2ab201bd01f155a00ce31283850a0100be01b883f000e004401983630b92307c118803d009e00bc3838bb4809f06ec1b18c1f0462014c383823c807b2de42e3803d0e4d00ce01b883f000e002c00880dd00662a7c51e823b009d02de27d8100809f02dc017c4fb005d00ce0088007006e002c41f80dd03a600cc02780130f2100ce41f843109f60044019404f8016013c301810d0c45074e0088007006e002c41f80dd04e208c405b81bb886213ec01940b7964e02dc02940dd80222a245bc8a2f0b8e08ec39583e516c610141b982fa806f398c00385c90016004406e81bb03a62a7c5da865f0a22180c01b41d381ba02d400880ee837700445bc8d43170d04be11d8cb4821b0e1449d40ef847a1e4206ec011177602e60ed8790813f14444838f1c80df2ddc6dd8b16809f237411e8052806704043c840198c8a114a009ca9f0aba2a22003c0070a0a001c009807b003204a40e98032803315cc2d98ee1053a147c22780dd0171004e0038019025201ec019827d059e001c0088019025200cc13e810d0afe03bc39e836f0872004c19787ad045e10b4118821e803315cc2d9829d1dc201ec283844f009e09f40378438800f04bc00580070b1204a408c8577060a01ec0ea83630a1201d4198809f0032162c62a841102ee06ec0f387a483ab001c2bb8eeb002217240ea83591a6a1c9a0eac07b0b16074e120874c82ab0da4016413b983a15aa003ca2b002216240838007027634d403d80070aee05dc0f985e90c9504ee03d800b0b1616d413e842d059a08c431186d10c060e1c5564007823204a4003405f80be407c525412f8a7603741cb844f18f9037613e84e481a336ec59b405f9c0a409202bc23b0589004600880570016060c1188031078a0f0c5ff887880af00440fd82b90022017c06881fb0ab616cc1a186fd10ce015c018861704620164134893d03a61be42ab40d180220a1c008805f0dfa219c01881fb0ab60b5421f842d089e1cb40e986f9203e155a02fc01101a1010e00582de8023010c02f801109f2055202fc0430a720042021c043002200c427c812e8087004427d801100621bf402187010ac613e4713404380ae0044018857700f6263c77c827d087213f439e82c704620b9a008c05700620044021805f0a0a002c38083c302763a0c130405f80ae0044021803101c2037402f817f8a0a043603d90370a0e0eac1b740dd80620044070804300ae081c2be807b02f2230c09080070a0a1c041dd81d4800f01ec37c82850f3240dc0038654808700c4177800b0519004676a80110a0a004430b80570086005c01880dd02fe041c08641c79ce202ca086c0170462043431086d10c060e1c4fd8921039e2aaa021c5b3040e0494021836482ff005c11887e71305004676a82eb00ae004206ec26300f640dc1d5895c80df1cf41674011802e04942dd8c7d0a76117c0e3844f0a4201f4008405780ae13e40f5405781ba015c005817f00ae037403781830462002c018870108ce0f141e181af10dd03760f584f90062015c77881831026045c03781eb04620144379857d0b321be43cc846306da03746c6406f83d601bc02b424f8df20db20aac00b02a907ae0f58057001602640fd41498e1a05220f5c05700163bc4095815580620a3206ec00d011901d613e8fbe80af055414386fd02aa219c03a86f903a6093c2b881eb00ae03720f5c24f055218140f5407582aa00c413d81550aae0b0c12785710dfa0554433805701ba) (ReplayFast.packedGroup 6 0x1141d2822f00ce1b0a02fc83f001202dc4a086f70e12156c66e8719018a06fc022805f00c61a6c057404580fa01bc02281c70e4d01be07c812f02b601ba07cc3b91a8625d446740458b82232402240b7800e076c01940098dee1bb400480b7042a1c643888c6d186200e4062c6f71d2d02de0ed806300be1a6c37b80af83621ca2031c10d11cd00e63b385e68013001c0048033952e0ee44704009800e0a6c4f88eea800f00cc01c8009000e060c2be865b05160034008c2030739001e01c85050212004401980070072002411c8ef1025608c427c861713ca18943108603121d002603186f9007200cc08480070022185c004867f03063bc408d812d043e08c4123810702922e8405b84f9015e029205bc9eb138606bc27c89b68013018c37c80390066042400380110cb6060c145800d016e0e8c01e827d018a1c3c38680fb1f1a0ffc0898009029e1362062c0110212029401981830462001c06281af01a1031637981d700e619b435d40b7806602dc0c1825900c6196c1448135007102de01980070c2e02dc2f5403d90fa00f448240b780c600cc00386171de2060c32d8133090502be15280d0814b0f0446a4063807204240038617201e0542021c1f106d607ca01ec1f5138500e601980430306091c12c82311de2041c03181090de6001c00881850df200f47798813022e04ac3088149031a05e42ea8d3517fe0aec15b80390e1e126439d84971b1a00346a04039974200e429881af016d00f60c280330086060c12382591de2041c08486f3000e004432d800d0286160c07c818d02da00f415d82b71a7e0c3468c80a5018a0acc12740a5841a1fdc69780af1a5606b4432403d8212004401980431de2060c12381850286160c07c8259014a046c01e40a5841a029407e8e00828719fc0a1418580663bc40838109000e00440c28191025606343318bb512762e1a0c8c109000e004411e81b70f2227620bccd0317150546003803303060424008823102a22ffc4f54151846209ea068c3c1118d010e019817903221bcc0038617051a1be411c82310416099414880d10e1e3bc4274804309c903460848011000e0344143815119260adc142429182f23b54019428d8212004401981790322001c30b823904ca3b541468ef1069a041c112818d0312198c1f2901517690a36142866301df03bc5da4285850a27620bcc19102f208e211ec663047905e60088007021200cc30b81790cfe3bc410f80f9020e1be40c686630f222ed20bcc0070c2e0044084803302f2198c14686f9074a120c0288ef0851b2ed447982738aca1e42053c0a712fd064630b8007047209941188109002200cc1398ef317fe0344778834d020e064476240d18212004400380d0850f28f46dd8a1884fb0f0447a427b8c42180c11ec3c111e507764f389af16a227aa0c6c9d91276270a0bcc7f513b206dc7db40a78782223a039c9ed078223da031c0330de60424003861700c6279437c80731de619fc0c18ef102360acc10f865b0b0603e40288247005a00340bc407380c60424019800700223bc408380a7006601cc0c182471de2041c00381090c2e018c4f28011041a196c00681430b0609ec05781dc8287060c32d800d0df21bcc24a84c911da175469a800909ad029e095827b0cda2764040879080e7001c08480630c2e27940198ef10cb6283411c406380660424003801100c63bcc33f81831de2046c2c180f900a201cc1238143007b052401e407383e20dac71c4063821200cc39a8011047a3bc408381830462096412381850df2018c08b812b029201cc3878ec309320c2417180a70dbe16fa039cba11a6a05445ff896d007201cc413818c80c7061401981090022060c37c823100c62ffc47a41858066060c1188ef102120044139812b020e06120f9c6ab03e509ee5dd893b171909ce003803303060044084823117fe23d41e089ea847b042400380110c2e08e4118823d020e014464c8bff04e60f8c0c8c17b032109ce5ff80d181a20f9a11ecef1006508e60c1803283e70d6471f4151964a05443c8403992a200e458c41858c421b3c3018b87047a14c20bcc16d06d9050e33f80f90b0612ba043cff902f100ce04385050212004401980070c2e26ac13941258d3202ca019c087030a0424003801103e61414019823909f228ec0f68511024a06bc0a14239840e254c2478c5303da05ec4428c19123507ce0438505010e004400381091f1208e451d81110a220a940f94239800e04240c280870066185c4f2801109f20a440f688850b96146474e81428067021c0088007021208e451d803303e508e604385b3030a15f400381090532246a0f9c4f903d9049611c838513860a944db4087802204240438125000e264c3318aad153e171c37c872b03630f941d14125800e042409281f31c4d0496003810900223e2471385c71d91021e0848087000e389c0c2801104f6246c09289751511049609286050f2206c430f427b800e0424008808704f6389c2e3891b18721e44395842d0ab6004c1f287cf07be339454a427b800e04247138011010e24940fc899314d60fac48d8bff05561032043c0070212389c04381f383e604240038011202a0f941ef87a102f640fc44241f3800e04247138011076e0a12043c007021207cc13d868b1c4e00447c4827d12362ffc1188385199e)))) (q (q (ReplayFast.packedGroup 6 0x112c346800b01560c7a026c86506960cea025c045000201bc00586f700ee398c0ea40458002002c003804b00ce01340228ef1020e01d403183c304322e845cd85cb00be0e4c5ad8e9d1789017e6e98f70808b0134000804b0016001c037810700c60f0c00380010016012c026806f020e018c033807500be258c5e0834b010608c419d8b5b07260112041c183000101d6003807507860ab203ac9d1127626ea037cef10001019e000804b002e002c0038ef1020e04ac03183c30002002c4f28007178201745e3406384f2278202fc97707862912026c0011daa005a025c0030001005e00580070006002610d89e1078223ba001c00b0dee08bc0c14001800e00040018009009a15fc031857d002e081c025868f0df230c4636860b08da230c1df404b80060024026857f000e018c00b80010f3e15f417c85a5022a1fa200bc04d001215f400080070afe000c03180170d1e1be4618891518da182c17c845108da0efc0bb83a302ea037c8108796802f000c004804d0afe000400380630096005c3cf404b8a0a002200bc003001201342bf800700c611340338511085a005c6058478802f00040018009009a15fc02f806f085a001c031844d009601d434d84510d1e037c00b82490fe206cc1cf4017802e03d203ac0670a22176c80085350222234c535406f80060024026857f000e018c000844b0f3d018e33c865c809b0024001806e802f030c18b40098006002400b883f10ce0734031806700021a3c1028c65085a318200bc00100120be400080090d1e1bbc001804d002e1be43058e63029631b461883bf08da018c23a885080cf2da451d40639c4e06ac82d401780060134731801700be018c7134017809a0024000868f002e1134223824c80bf0c84607404b809619ca026c00100121a3c001886703d61bdc0268c310e1211ac78b86951f89013600181eb0c9e350c033403385f200b412e803e805f1a3c3078249055d005e3748d39072d002600180070cf2002400180070cb9002600180071cc618a2001c0030a0a00bc000800904a2005a004c02f000e000c41f8031094a0022017c0030a0a00bc00180011fb60d8c12882c90a8e3e546f783f7012a1042017c5c9000620fc0038001175e17c40178975010500be1b18075000e20fc5e084fb0b162d6c5cd8f211789005e7ce804c80070004001800f04a200bc1fc804d1fb637bc1f283590e51000e00180330b92001c2bf862d002e1a6c02f408391b62e02019c02f000e172431680091a86005a017ce630005005e4068bc08013286c5d740038002000c269800904a21a3c06083f91e5a01340df842d112a03740178511002e0bc464e83b4802f00bc08585348013000c26980070be1000e00080030012094434780170066013479681bf089a0bc45d088950d3e03747c983b4806700041fc8008802f000400486f704ea3cb2004c007016e17c2001c0010012000c3478f2d037e113409c8fdb0dc21b943748251012a3cb4228868f0dde03d417483a307b60412004c00107f2000e003902d00660a6c001855b0aca3bac4774003800e3edc01940018002005c0418087001200c407080070cf2000c2be85b3099a208c226904b014621041878f7081470eec4004017801214140008009002e03040188701036a1aec15440178106021c00480010062001c00b82d102d6236a00bc001000e190c00b8231000e000441c8ee7039e20da043c0090a0a000437e88670b92155c043803103fa18f2043c3bb038100060008009010e15fc28281f10ce61afc34c891a810f00040378008810713e4004406f908a219a033c241076e098a01cca5112de0cec5b34037936e273c64e89ea800300042828008800317240008009108a019a000c03700720024422857d00f613e4041885316ce2e342888a5112de347403780008107002401b884500f615f4101839d06b20a0416783450d7d017e39484050d7d000604580010a6a1ce4216862a80b3101c8214037801221140ef8037001221140808039005e1a6c05a8d1f076a1ca41f283eb0f421a8201bc009108a040401b81df007200bc34d8d1f076a13e444a872907ca0fac20386a120861e842454039807203040044039800e00242698aa71eda29142828bc702fe3b045e0400980be00e400483188073017c004800710ce389c01c865d00b2073451d84fb03da020c80080871326004c630834b085a33cc118891b00fa324c53540878d0e15747694083800e197443381cd1476389c0458d971326004c630834b085a0c041188cf280b3002402f8e2700b225d451d40598012017c01c81f1000e1974433844d099e016480081ed01ae0cea037cffb0146021a02cc577099e1134346874f0b7201647c1813a80bf01bc05780830346017c17740af810601bc0038a1a81070c54037c009000e01bc5d780830d0e06fc01485c9176a2ee434e8efb1a3e1c9c1f283eb172e17040678b25033a0502041c06f0012001c5d7869f00be2eec5dc8699000e2ebc39480e307d603bc55a8b2480df171c39584070bd1019e5568ab31d8227fa031cd430171017e2bb80e902e63c14115860b048a144a025c3bb1a3501160258bc50c0e1a74340403985ea27fa004ce630dee1bb4003805f0c52085438c8711001230c401c8c6c8013001c02f86290dee085438c87090ab6020c41f81eb0012) (q (ReplayFast.packedGroup 6 0x22201cc251001e000414f40318002034445b8a6500722bf43d489a70062000453280d1116e3bcc0c1825f1de2092c3c4816f126e08c4508815f069602f419d809d06ae2b42018c0010f5228445618ef10306049c08b824b006201e45844039800229944d380d1116e035c50880391586060c76a823115be2c1c30281af0c422b443368b09072625d457a4039800200e46758b088073000401c8ad101ba000421880c5056206bc5834039879200041fd8a391de624dc37980df15ea086401c81d681bf00040fc8b07081a0adc17040d78002269c06b8b090d462c1a06bc001134e22dc06b82b701be3bcc49b40df800200dc19d84fb15a1037676a8ade81af000401b8bff160d03460a280468097012c000874701a2033c025876e81a3033c025800b01a20ebc43940d18762033e0258001019e03443a38a5b0782002c4ce40d580020ee41e08a550016265a068c273019f011c06785750002012c4568493073222d46a188b0819f0004454804b12ea22b2062c6250c3e08c460640c38dfa011a025c4d3008f012c02340c18dfa02e6000839a816f011c26980011122331c44c402b8056007c13440b5931a0ea44d04097812e0c4a036cbcf16ce3a745d3406b817a0cd4814403f827204dc028818280670f3c09e40138796004a013c6550cb213ac65c402187d620aa008c0011e1d001e34786ef013600840038e9f0dca0bb418f4007800e1c4401089f50fde03fc377801100ce11141a9874a802300843f789f501fe00fa003c6e1000e112c036400789f6001c01089f50fde03fc04d8067088a0d5c3a580111e76069a008c0210fde13ec00382e3031e1b7a003c02113ea1fbc07f809b065630a4128806700220d5c77f8007034d008603580210b7a026c01981150396065422580268043026c2de868f0dde13ec05a8021016e00a400f844506ae1d2c2fb85f9084e1c3c35281a8816f02d404d868f0dde13c42fb902118650086005825b004102d605a806b0066285c25381e9119102d6225874a815f16ec09887e4815b0b9445540a580020b5c052800b13cd02ae0008b56814f0b8c18940a5800203da051c00110fd02664ef89d1102e2772025c00b009502560008cca802f005c06a408d80022532045c4df03b1021e3458310810b2c840159078810707440cf407f8b0a175203ac00107f501ce2a785551bb101be12e878c80cf0974124802c80c700043e8405f800220a202ace190aa236ca026c3eb135d012e000854a804716ec3e1883500fe14840114047800213fa022c00103dd010e00082d6807b0894134800b193100c6583869905b2010c56880310079010e58382d90d321a044fc860715fa2454581403d93f22bf2018c03115ea1a6416c87a305b211fc2448aeb0b561a0439386d10b820cdc1ec4031808a284401e893701161dfc0238031069e269a018c045007a24dc508877f09122bac259842d08fe185c2f0803105b22b0c02585e50086170418f82db048a095c3db8187033a1e1a025c045007a24dc508877f096610b42448aeb0ab615743e78ade80630bfc1188030808f0bf433d86be808b011c022893719fa156c1db89a704a205cc2ae8ade808f1ea453240458d1e12a40228aeb05e206fc4d383550d82199c1df860b1605011624484ad185a10b46188b02807b011401e8a64808b178403e8ac3008a2842021c72115ea010c53285e50b82011c49b877f08fe1224575823f064a2b7c28782f6808f0bcc03e8ac3008b0b6451c86348087002c48889a6807b002c779854a807332cc575818118bd00de11d823714ca002c4d3403195fa33cc7f88b09100e2c0a012cef11d8a099a008c0c70021005e3ab8024802302ec1b8400d8016161c0ae833d031100260ae800786660622000c0010016005c00480070f522044006870f0d4e3f0413585cd0469003600b86f9000e182c00086f300123fbc408805504961ee47eb831d1de1002603780010016001c3d4836b002e1be432d8183001a0044388808d02b2085400440118df2182c379828903721ee41458fd7143e011c0f18036801300c40f84007802e196c000800b000e01bc0958107001201d400b818305160034008800b0256041c2be80748013398c003c0010072005c37c800b043e001c0b080088073001c000800b0012005c37c806f020e00e442a87090ab63c7201cc0170002196c14480070016002437988ed09ae1c441f040379232326a00dc1630579005e00b80010016006c779867f03f60f0c1a040178002006c77981831de2046c0288017015a0004005801b1de6060c11786f7002e1ea412582a30cfe0dac0f8807300d600e404286ab06b200f4333803703b900f61ac80a71e6a01ca01cc0010016006c77981831de208bc37b801705461ea4125806b03e20dac083867f00861aac1ac8039006f002c0c1822f0dee0c8c3f88037054e383a01cc1dd1e3a029200dc00100160114037808304be006c0188039015a045c3808505013100e6000806f003600e40058031020e1c041e182610d76047201cc001003600c4022808300de097c125800b025604d404c87008037017c00080450106097c118806f00961ea4005801b015a047c08b803c8037000402287a90106017c64882310096002c1b581f10d560d640f98d85007206640e1801a807b029c01e80d10782013202fc0450002) (ReplayFast.packedGroup 6 0x43c03c8c150149021627c800103de011c0388d35000611242dc857704ee143c40d407181c61f52035c5af0005014e01987c08087046c05b40038086000c269810a8087044403580030086014c24680b680d700044d88043091a014e0018053026e010c001806b1526044405b80031afa350c547406b8752014e0008ae115ce205c57440438006042a01dc4310b520a92001c03b0002000c46c800b00a600cc66389c4800700ec00180330002010a001c48d0005010e0058109133631e44e4403b8016010c01d4003801600cc06783b10005014e019899a808700040058033086900ee01989ce800b02f400286ed0de603da00dc00108010016000801b0a0a001426f85c112be039a002c01b000a00ec68284fb08ea014a01dc0050036313467b8469008633a2002c01b000a00ec0358c4d188501ae2348c3f008713ec035403b800a006c62484fb08ea01ac61f40058086006c00287170e3a07842a88555000201c46648cf50076329c04286cc80e313ec237847500d6338a021cbf317aa010c2a88bee8087006c27d84750085006e00d80050dda1bcc05e8c1f00bd014e0358ce8808701ac5f3401b8036010c11880710de61bbc37686f108fa156c0468053012901c608880330036010c5f38005198203640388755090e0224000846f19da0b3c673822316421bfc67786b9028602ea021c6ef0dda1bcc05f80b9011a010c022865f01a902fe0448005059e11a414189190635006e04486ed0de6006c03584f901f6011437686f30de20254377808d017202fc689865f014a0c6c237855d1a1102fe37686f30de2025405c800501760c6c237855d19921ae468340bb8dda0d62036c04506b1006e00d8695085a1bb437980bd08fa15f47e280fa80d71bbc37686f10de6023404a843101ad006e00282cf0446000459040058dda011c044806b09e6032405f80cb0e3e1bbc37686f10dba13d426f80bb0dbe00143ca831b064a011400d80a5174234d406a865f00d902ee38f86ed0dba119427184eb064a011469a83591a1d01ae36b80bb0a0e141403580db0c761cf467d80c481b702ec2be807b01b501ae05d857d0a0a141c03d806b01b7080c1b0406b8db61b5c376863b06de1cf40d08cfb0a9201ac06d40bb81c2011405d836706c21bb42ee8001045a33640a98a388177000405d80c70e3e1bb436e810103ce12ec3dd83df0712037437684a319b1040607080e78dda040402290151472039c2038c8082031bb437980fa81c31bb437985c701f503760228d3481b70e840c48a3906b2337a06ac6ed0d560d6468940c5874207ba05ec6ed008d02ae3d48038813b153c06d406f8e5e1a1c385872f08ea3ab2031c1e70459016e0a380118a0a00444978f52807300e402f40118d1e016c1c68fdb0e1e018c00883df03121cdc0818be31fae161a031c05b0ea2018c037872f0dea3cfc1fe406f9fb6017a031c05b0ea21a3c1c682f900c61cdc136819307c60b8c08083070e3607240f3841080c7016c3a884411ea20cb434780dd09620be4282806f00022d5c4f980491f16029c200852700c60352037c75108823d44196868f071a1c3c37783df00de1cdc03181030a29016e347860b00b6062404e8329015602f408040ab80b6027419483df0e6e06748228f9d00c6017a04ec05b0efa0f7a02dc0ab0c161b8437484b10e1e0be428286ef054220f404e871b0e5e0c9406a805b03de031206ac2a101760fdc07080c5852a050204ec60b05421b8434786cd06c6027203bc7e10c8a1eec7a6820e80c71c3c3e585050b7d0176005809480670ebc1db829700660f0c0184033819e00cc0318ed5000216044d4849315e625d456e403380c60004019805d01aa229c6be8acd04e2199c34d8acb1e6a1ea4500405d80ee01742c080ce80ef033c6be800106aa01dc360405d88963df437087088067033c000806300663b546be80770292017457b843101890526000805d15b101de336866715ed00ce0318077019e16040c18ead0e12097c38c86e11de23bcc18f8117088200ca031c3b70002044405b806314ca35f42c08a5f0926298c4d48d430095018e14b8062828b03ac2a441438c6619d20a0cd3518ce029209ec7bd029a0b943db8a6c8273000411641378752012a09ac00b018104ce7798046825f254c023411187620514067408d811a0444553412d83a629aa093c36300bd00b6803802c823f27cc16e411b8752033a061c11b0007047c0018cab0185000e061811f000621a428283ef202a21ca08fc109000221a458288788187030c43e4109800226940848cc713ad047600086e6823700044c0411580022182089c001128904460008d78821b00047b940c181822aca085c0010a2d028620380a08213042c43d83b10211042e4d489ed000239da084c001134904161f78aee82030c0c12a86cc81fb181c5fc404b81fa2a7c0808d7d009504060808a9d1532000463c8a5a820303f454f84930b02012a07ec6fd01f7000410e40f981f200044ce83a9131103e600083af076e296a053c35d014d034605c837f001603444f640f780f6017a077c207008d03a61938001158500de01b8a1081c715d42bb804681c3272c0f740df83de145c31f84890ff50376486838c81af000431f40d1875e00c205ec72f00bd027610a805e806f00dc57e40898dda1bcc02f407984fe))) (q (ReplayFast.packedGroup 6 0x3b3425c83de810b019c03c800701560f8c5cc80ad094101e638780bb014e001c06480bf0006037c37484e309ce0f8c3e9854517320b4c058838d0059019e003807c808314ec023400f9f2e055a003c041000e0f947b880ae800f06240078041015e063c38780d5000e023416980b30c0a019c171808e80db046c63b81568083003c077804080cf1a045f6811a8083003c2db81c9001e0f8c183818301b60012016c0b3011a01b44fc400f801e00b40578041005a029c0578735010a0f7c01680a7015e1c3c03382e5061607240e58ca903ce024c06f80dd0bba02ac0548078812702cc23f878f014a1be406c84bd0942046403cca1702423ad2033c0af07c5010600483de805b01040168735018a00940a74041800200b40208caf01cd00b627d8025146a01e2012cc9d0165003e78f80ca800f1ea401280b3000a001c012870f015e029c01683ed0e6a02dc05f85f50392024c06682e307c5001e003810d0172035c00780a50d2e03f2016c0a7015e037c08c80030dd2109c347802d00ce034c15740df815e029c06f404189de13f40208127019a12e41998c28824f063c42485530fdd00ee01d808c823f04a40dd814082371a640a8410b821e028c1c5409d813a2684580866d15ed027604e86670cc62bea04ec1090cbe267a009c013013904060a5811b18ed004e282812d009607e408f814d0026049c66781070066040407b810b0b8a1f147e6858f0ab6085c0a4410b809601ac2588103021617b2080c04b025a00140fc81010269049e096804b000a04d43b6815282033b7c000808b87de052a03ac9390115004e096804b03f205ec03a81010096004c7db407580ea04b208fc005079200040a5815b1d01042e087801280070e2400140df86f6000a06ec349000503060cd8002817f174400140b78ba6000a057c197000502ae29180028153149400140a78b62000a051c5ad0005010e088804280df01bc055403980160422008c0e304ed001605180c10022028c060814d0d16170c00180050071028e35b809d8236000463b814a812f02cc55a80a4807336ec025401181661c3c008808d0c0a025c096809d05a600e40018bed02a602fc03acef7009500e604b8011011a02cc34584fb000a01d401c8149035e08c47e9805e813b00240c4409780121e84001870f0d1602dc01c814900961efc1ef408b8002052a043c9131f6101e6000815680eb01d4039c07302a501d61bf80d680e7002c030405b8752047202ac05b00e6015459140738c6e01ca02dc09d1646154472f405580aa154431c8e5c801b038409a400980ea00bc00080750a0a00e403a805b011a02cc006868b03060024057823116a901d6006868b00ea01e4093831080f313ec03a82310166004404680d7035e025203ac3e500ea028c7b8800280eb003427d868b00020026004811e801b003424b8183024e0032030c033026d006e0198142801b01d405982e505a6006c3d4808d0a1213d44e5800d00c2029403c869513f101e666d865708e2118c085804680eb13ec0598011011a18141ed833905a602cc34086850d2a2084284808b08221c0c1fb80de8037079c09c801a804b02a4008401b80f2079c0768211041e01d406e801b02ce3bcc008868b0672029c0438097037a01ec01240dd83ce01e4076820f00ea084477980110d16037419c833d014e30a40438097046606f4167802481bb079c00d407981ba1a2c03c40dd8e1e01d2022c033024900e607d8039011a051c01780e301ba16b428e80b30f861f3c44b8107085a10fc1298243164e05540bd8ccf0089037606e8003025602ca0a3c4fb028d05761d48140828f035c0a380b3000603741e8414788be011a095c5191d3a34340a740b3800202cc0a340e9801e0292059c033075204ac00580b2808b011407440e7808a039a070c04501c100de022803681a301140684031808a00c2052c04501490136022804c82b701145a74159808a07c20abc04515a1054e0228a7a82a301145b3414f808a2d4a0a6c04514d5052e0228a64829301145444147808a2c1a0a1c04513b105060228ac2827b0114584413b808a26ba09bc045136d04d602289fe825f01144bf412d808a2492095c04513d504a60228936824b01144e1411b824a030208cc8c90005043e28e80028217055c0b84103864a000a080c227000503de09a810881d3409c49240e796122c1c5268ad081c300045a040db808e04342be8047040e300402340a38b62065c3de87a10b22084c171813d0ba2082446889ca811b028c005808c800b00140b240d9800a0d4a06ac00518e1032e002849e818b001424840bf800a075a058c005016102f60028f1a8177001464440b7800a1eba044c00516d902160028f8080f300142fb4071800a1c8a02bc0330866030a017c02f0aea29f461d402f808e13e4097808500e2000c00084490b7215dc3a4812b04ee041c287802f0d1a1a4402280790112015c05b838706ea03a205bc0370c36320a044c04b124a3e1c5354057858a015c01b8a4f06ea0a3a03ccbc5154e258c5968221148900be2dc84490aee09dc0178749025604bc03884f9025204ec23f850f000630bc07d402f8e9204ac097808500e20004022802f124a29ac532812d1e2100be0428001008a2b943a4812b045211240178045011a16e42bb82770a1e05a408c837700be) (q (ReplayFast.packedGroup 6 0x4400180050012001c0008033001603e46a18108801700cc05a40098012001c60080428013002400586e3001a1c6c0088005000601ec076801700260064277895f0206005425a847c80330b0433e8bd70f2a040a00bc503005e0062009c003000a004400e807b000e004c00a846909ba18ac2298029003e1d2c4264013802201fc0098003000a006c010807b08fa008c16086af02ea005c3fe80688047004c001800500220074010807b08fa01fc076800709de130c3558023018e07fc0ba80172032415a011c00d0e3237a402782bf113d00860088013001a1c6400e8021000a0f7c0c481e502fa3ac403d80e480430fec4f98b570aa6018c654809f00ed00760098011003a0fec4f9807d0fc5007601080090026006c0028003003a06241ef817d03ca008c16486090289008e0c5803c8043001400186aa803b00240098011003600140018007003a18ec30480eb19f6257c00b804900f600ac166401d803a001c00d8009031609a41118ef4803b307c004401b8026002c0068003000a00443708719063e3f6c2ec80f0802f0fec00b826f00aa319a001c4930005004e775800280230f74001400f8b02000a006cead0005002e38480028013010c003c00100060024003800d13e62d5c00884930a1a00bc019800b021220ac00740118006001c004800b0b02405402b400f806627544ba89be801b000c00580330222030c0068d7d01e50036001800b006604440618009001a004c001800f001a002c019811101863b540048007002212346be8039202a274c34d80a10bfa3742007c00f1de1004e2c08dca801f003c00680091b4a002c01981110186001c091864512be171c6e6400f800600340048da5001600cc08880c3000e267477881230c8a1f842468d7d00721acc4e9869b183500360078003001600cc08880c30012001c0068395091a35f401c901513a61a6c05085fd1c2d0036019800c801f001c005803300120034001800f001600cc08880c30b020192007c00f001600cc08880c31daa002400380110122002c00380330222030c76a80110c8a257c2a88c12802326742ae8998801f002c01981111de6030a006d01513390026000800b00a6000c1f2800b07be062477880ff0b0e00342c08575007e02bc067800700fe0022006c00303063bc402883e5031208941ef80ff001a16943c385971d59003600183e50306062400584930462161c003800d010600cc00589a317fe0262006c00307ca0e640c4800b0926161c003809d00ca00cc01c80990cbe002c08285650aba030c76a89bc8013172c609400789a6000a002c3990007006c0018007021e028c0088004800f00140018007001a141401a807f0026172c68f80091cf50036003800d1a3e1a64059400d804a0542004c0b307a219dc000800e800b00840028009003a170c0444005800a002400e8007000604c407180228013008400483e50a32172c2c7817b001a002c1ef80330099003600483ef000a001c000800d023a035c2028037067500267b88020800b0014000802d075200240138020805b000c0238133085e017a010c03100420024001800700ce011a010c003005a000c0878021011a001c000801b001a017407d80d70476016c80a84050675008604680030002011c00d800d00ba08ec0104031800600b60878040800b006c00240278946047a010c5731dc22104083842d00ea0e1a00dc0031daa011a003c02f0007000c068800701661a640188728800f02cc001801b00da00840058007005a13e401d80728043021400d8061122a025a00dc02d01661a64010801b18ee022a00dc0b3105602cc001869900f2006c00581590d7d006e0038073000601e400380e100b2016a003c0010006001c1bf80b9003602cc4c380448037000c00d8007004e008601080b280370574003c00302660402001c0030a0a01ac02580730036001c6dd814c80d714140018095007725d408940318002128a003c70f000e007438c84848007002c0198047024a000c09b81831de208c4083811703ee00ea001c00b0066000c097837f00620fbc035813b072602043c8814280d70de45ee80b28007002c019812506fe00c41f7804700121a2c0378813027602340388087022a1cac7b587430b8205ec03580ab0005021e2de809b0246072c0bd8f6a80e3002c1e3813708623a04169807104622b4c07a4067821e028c2bb810b04ee10fc033808680231134008408b80020502044c14d00020572043c0dd097a000a004c0790fae00241ef80c103120b8c208407981a201e4042c08d01661814043407980f21ea4002407986fe02cc02f8ab501d101b6000806c80eb1b4431140738026170403a4071964e02ca033c0ff034a071409f405d81163b8c009402786fe02e200dc01b0e42017400084a30e55006e2db80a70b8a009c005801a804f16dc01380a680bb001c00080b3008a261c09e83af075203da003c00701790076003801d00f9009e2e280fa803b01740038067004e1a4c05785b707be0f8c5cc8339003a1f240e4820109ed019e01280db00e5011600380450016003202ec007115501160038033025d00b602e8044804f02bc00380270dd21b84044402780ce029c003807101ba0f8c2a28007191a0b4c37180bb071a009c016407180ce01e438780a700e2001c0428003120617d40e483e31962) (ReplayFast.packedGroup 0 0x2001c00780428003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39290 : (runProg 6 (evenMask 217) (s39290,get4 s39290 0) p39290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h43 h46 h54 h58 h63 h64 h69 h75 h89 h94 h96 h100 h104 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u107 := (R u43 Z2189 43)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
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
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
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
  have good : Claims4 f s39290 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4239 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z788,Z5211,Z788,Z788⟩,⟨(R (R Z1604 u96 96) u127 127),Z6040,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2507,(R Z7484 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4769,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z948,Z5376,Z948,Z948⟩,⟨Z1873,Z6338,Z1873,Z1873⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R u65 Z422 65),Z4915,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5500,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2071 104),(R Z6668 u116 116),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z609,Z5073,Z609,Z609⟩,⟨(R u28 Z1290 28),Z5777,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u100 Z2288 100),(R Z6944 u116 116),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4330,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z830 1),(R Z5264 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1698 65),Z6120,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7631,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z296 u69 69),Z4796,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z976,Z5403,Z976,Z976⟩,⟨(R (R Z1920 u69 69) u117 117),Z6420,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u63 Z2839 63)⟩,⟨⟨Z477,Z4947,Z477,Z477⟩,⟨(R u7 Z1139 7),Z5564,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),(R Z6749 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z647 u69 69),Z5097,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1389 u89 89) u92 92),Z5830,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2342,(R Z7190 u75 75),Z2342,Z2342⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4634 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z891,(R Z5299 u117 117),Z891,Z891⟩,⟨(R u100 Z1741 100),(R Z6204 u75 75),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2634 u59 59) u179 179),Z7773,(R (R Z2634 u59 59) u179 179),(R (R Z2634 u59 59) u179 179)⟩⟩,⟨⟨(R u71 Z327 71),Z4852,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z999,(R Z5427 u117 117),Z999,Z999⟩,⟨(R u104 Z1962 104),Z6502,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u43 Z503 43),Z5006,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u71 Z1175 71),(R Z5713 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2175,Z6836,Z2175,Z2175⟩,Z3322⟩,⟨⟨Z685,Z5154,Z685,Z685⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5855,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2401,(R Z7241 u75 75),Z2401,Z2401⟩,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4747 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,(R Z5323 u117 117),Z911,Z911⟩,⟨(R u100 Z1792 100),Z6264,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2668,(R Z7830 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z363 71),Z4883,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1049,Z5481,Z1049,Z1049⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6600,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u121 Z2955 121)⟩,⟨⟨Z564,Z5044,Z564,Z564⟩,⟨Z1220,Z5745,Z1220,Z1220⟩,⟨(R u43 Z2246 43),Z6893,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3378⟩,⟨⟨(R u7 Z723 7),Z5181,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1497 u94 94),Z5984,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2454,Z7303,Z2454,Z2454⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4282,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z799,Z5216,Z799,Z799⟩,⟨(R u32 Z1614 32),Z6056,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 Z2525 57),(R Z7488 u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z265,Z4777,Z265,Z265⟩,⟨Z958,Z5380,Z958,Z958⟩,⟨Z1879,Z6352,Z1879,Z1879⟩,(R u126 Z2812 126)⟩,⟨⟨Z450,Z4926,Z450,Z450⟩,⟨Z1109,Z5506,Z1109,Z1109⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6698,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z623,Z5081,Z623,Z623⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),(R Z5783 u117 117),(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨Z2310,Z7033,Z2310,Z2310⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z5272,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z6144,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2607 u116 116),Z7682,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4803,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z980,(R Z5408 u117 117),Z980,Z980⟩,⟨Z1924,Z6440,Z1924,Z1924⟩,Z2858⟩,⟨⟨Z481,Z4956,Z481,Z481⟩,⟨(R u7 Z1146 7),(R Z5573 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R (R Z6762 u75 75) u116 116),Z2136,Z2136⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z652,Z5110,Z652,Z652⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5838,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2347,(R Z7195 u75 75),Z2347,Z2347⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4654,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,Z5304,Z897,Z897⟩,⟨(R u100 Z1749 100),(R Z6218 u75 75),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2655,(R Z7780 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z331 71),Z4860,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5457,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1968,Z6518,Z1968,Z1968⟩,(R u104 Z2920 104)⟩,⟨⟨Z548,Z5014,Z548,Z548⟩,⟨(R u32 Z1187 32),Z5729,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2186,Z6866,Z2186,Z2186⟩,Z3326⟩,⟨⟨(R Z702 u94 94),Z5167,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1447,(R Z5863 u117 117),Z1447,Z1447⟩,⟨(R u63 Z2409 63),(R Z7258 u75 75),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3795⟩⟩,⟨⟨⟨Z162,Z4753,Z162,Z162⟩,⟨Z915,(R Z5336 u117 117),Z915,Z915⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6284,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2675,Z7841,Z2675,Z2675⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4887,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1070 u69 69),Z5485,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2021 71),Z6618,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z585,Z5049,Z585,Z585⟩,⟨(R Z1229 u96 96),Z5761,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2254,Z6898,Z2254,Z2254⟩,Z3386⟩,⟨⟨(R u71 Z740 71),(R Z5187 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u32 Z1555 32),Z6000,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z7420,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4291,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z809 u96 96),Z5220,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u1 Z1663 1),Z6080,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z7601,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,Z4784,Z270,Z270⟩,⟨Z967,(R Z5393 u117 117),Z967,Z967⟩,⟨Z1894,Z6376,Z1894,Z1894⟩,(R u126 Z2818 126)⟩,⟨⟨Z459,Z4932,Z459,Z459⟩,⟨(R Z1124 u94 94),Z5543,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6708,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R u126 Z3195 126)⟩,⟨⟨Z629,Z5085,Z629,Z629⟩,⟨(R u28 Z1346 28),Z5818,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7064,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4531,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,Z5285,Z864,Z864⟩,⟨Z1729,(R Z6172 u75 75),Z1729,Z1729⟩,⟨(R Z2612 u116 116),(R Z7703 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4808,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z985 28),(R Z5413 u117 117),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6460,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨Z485,Z4961,Z485,Z485⟩,⟨(R u71 Z1161 71),Z5578,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6790,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u126 Z3302 126)⟩,⟨⟨Z663,Z5138,Z663,Z663⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5843 u117 117),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u126 Z2384 126),(R Z7201 u75 75),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4686,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z903,Z5310,Z903,Z903⟩,⟨(R u100 Z1754 100),(R (R Z6228 u75 75) u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2659,Z7793,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z335 7),(R Z4864 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5462,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u7 Z1992 7),Z6572,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z553,Z5019,Z553,Z553⟩,⟨(R u32 Z1197 32),Z5735,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u43 Z2196 43),(R Z6884 u75 75),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3353⟩,⟨⟨(R u7 Z707 7),Z5172,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1464,Z5956,Z1464,Z1464⟩,⟨Z2429,(R Z7264 u75 75),Z2429,Z2429⟩,Z3823⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4760,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z926,Z5366,Z926,Z926⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6300,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2684,(R Z7852 u116 116),Z2684,Z2684⟩⟩,⟨⟨Z387,Z4895,Z387,Z387⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5490 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u104 Z2058 104),Z6628,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z594 u75 75),Z5058,(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R Z1233 u96 96),Z5768,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u100 Z2279 100),(R Z6906 u75 75),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3413⟩,⟨⟨(R Z754 u75 75),Z5197,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z6016,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨Z2487,(R Z7442 u116 116),Z2487,Z2487⟩,(R Z4106 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4301,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z5233,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1678 1),(R Z6104 u75 75),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2563,Z7614,Z2563,Z2563⟩⟩,⟨⟨Z291,Z4792,Z291,Z291⟩,⟨(R u28 Z972 28),Z5398,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1899,Z6400,Z1899,Z1899⟩,(R u63 Z2827 63)⟩,⟨⟨Z470,Z4941,Z470,Z470⟩,⟨Z1129,Z5549,Z1129,Z1129⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6727,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R u126 Z3201 126)⟩,⟨⟨Z637,Z5092,Z637,Z637⟩,⟨Z1353,(R Z5824 u117 117),Z1353,Z1353⟩,⟨Z2330,(R Z7173 u75 75),Z2330,Z2330⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4562,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z879,(R Z5294 u117 117),Z879,Z879⟩,⟨(R Z1735 u36 36),(R Z6188 u75 75),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2620,(R Z7728 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z319 71),Z4816,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z989,Z5423,Z989,Z989⟩,⟨(R u104 Z1953 104),Z6484,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z2885⟩,⟨⟨Z489,Z4968,Z489,Z489⟩,⟨(R u71 Z1169 71),Z5584,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2163,Z6815,Z2163,Z2163⟩,Z3318⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5150,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5848 u117 117),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u126 Z2391 126),(R (R Z7225 u75 75) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4733,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,Z5319,Z907,Z907⟩,⟨Z1758,Z6244,Z1758,Z1758⟩,⟨(R Z2663 u116 116),Z7814,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4878,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1032,Z5468,Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z6590,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2950 121)⟩,⟨⟨Z557,(R Z5038 u117 117),Z557,Z557⟩,⟨Z1205,Z5740,Z1205,Z1205⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),Z6888,(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,Z3372⟩,⟨⟨(R u7 Z716 7),Z5176,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5968,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z7288 u75 75) u116 116),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4764 u117 117),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z942,Z5370,Z942,Z942⟩,⟨(R u100 Z1859 100),Z6320,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2732⟩,⟨⟨(R u1 Z398 1),Z4905,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1082,(R Z5495 u117 117),Z1082,Z1082⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6644,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z598 u92 92),Z5068,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u57 Z1248 57),Z5772,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2284,Z6928,Z2284,Z2284⟩,Z3427⟩,⟨⟨(R u32 Z774 32),Z5202,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1600 u96 96),Z6028,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u104 Z2498 104),Z7458,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4246,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z791,Z5212,Z791,Z791⟩,⟨(R Z1605 u127 127),Z6044,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2509 57),Z7485,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4770,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z950,Z5377,Z950,Z950⟩,⟨Z1874,Z6340,Z1874,Z1874⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R u65 Z431 65),(R Z4917 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1103,Z5501,Z1103,Z1103⟩,⟨(R u104 Z2072 104),Z6672,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R Z3118 u116 116)⟩,⟨⟨Z615,Z5077,Z615,Z615⟩,⟨(R u28 Z1291 28),(R Z5779 u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2291 u107 107),(R Z6990 u116 116),(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4342,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z5266,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z6124,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7656,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z297 u69 69),Z4797,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z977,(R Z5404 u117 117),Z977,Z977⟩,⟨(R (R Z1921 u69 69) u117 117),Z6424,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u63 Z2840 63)⟩,⟨⟨Z478,(R Z4948 u117 117),Z478,Z478⟩,⟨(R u7 Z1141 7),(R Z5568 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R Z6755 u75 75),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R Z649 u69 69),(R Z5098 u117 117),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R (R Z1390 u75 75) u89 89) u92 92),(R Z5832 u117 117),(R (R (R Z1390 u75 75) u89 89) u92 92),(R (R (R Z1390 u75 75) u89 89) u92 92)⟩,⟨Z2344,(R Z7191 u75 75),Z2344,Z2344⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4641,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z892,Z5300,Z892,Z892⟩,⟨Z1743,(R Z6206 u75 75),Z1743,Z1743⟩,⟨(R (R Z2635 u59 59) u179 179),Z7775,(R (R Z2635 u59 59) u179 179),(R (R Z2635 u59 59) u179 179)⟩⟩,⟨⟨(R u71 Z328 71),Z4853,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1002,Z5429,Z1002,Z1002⟩,⟨(R u104 Z1963 104),Z6504,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u104 Z2907 104)⟩,⟨⟨Z514,Z5007,Z514,Z514⟩,⟨Z1177,Z5714,Z1177,Z1177⟩,⟨Z2177,(R Z6837 u116 116),Z2177,Z2177⟩,Z3323⟩,⟨⟨Z689,Z5155,Z689,Z689⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5857 u117 117),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u43 Z2402 43),(R (R Z7246 u75 75) u116 116),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4748,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z912,Z5324,Z912,Z912⟩,⟨(R u100 Z1794 100),Z6268,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2670,Z7831,Z2670,Z2670⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4884,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1051,Z5482,Z1051,Z1051⟩,⟨(R u71 Z2016 71),Z6602,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u28 Z565 28),Z5045,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1221,(R Z5747 u117 117),Z1221,Z1221⟩,⟨(R u43 Z2248 43),Z6894,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3382⟩,⟨⟨(R u7 Z725 7),(R Z5183 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1498 u89 89) u94 94),Z5988,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2461,(R Z7351 u116 116),Z2461,Z2461⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4285,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z805 u96 96),Z5217,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6060,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u121 Z2535 121),Z7579,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z267,Z4778,Z267,Z267⟩,⟨Z961,Z5390,Z961,Z961⟩,⟨Z1885,Z6356,Z1885,Z1885⟩,(R u126 Z2813 126)⟩,⟨⟨Z452,Z4927,Z452,Z452⟩,⟨Z1112,Z5534,Z1112,Z1112⟩,⟨(R u104 Z2076 104),Z6700,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z625,Z5082,Z625,Z625⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),(R Z5784 u117 117),(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨Z2313,(R Z7038 u75 75),Z2313,Z2313⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4405 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R Z5273 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1706,Z6148,Z1706,Z1706⟩,⟨(R Z2608 u116 116),Z7698,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4805,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z981 28),Z5409,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1931,(R Z6444 u116 116),Z1931,Z1931⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨Z482,Z4958,Z482,Z482⟩,⟨(R u7 Z1148 7),Z5574,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2140,Z6775,Z2140,Z2140⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z653,(R Z5111 u117 117),Z653,Z653⟩,⟨(R u28 Z1397 28),(R Z5839 u117 117),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u126 Z2377 126),(R Z7198 u75 75),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4658 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z899,Z5305,Z899,Z899⟩,⟨(R u100 Z1750 100),(R Z6220 u75 75),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2656,Z7783,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z332 71),Z4861,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1019 u116 116),Z5458,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1975,Z6524,Z1975,Z1975⟩,(R u104 Z2924 104)⟩,⟨⟨(R u28 Z549 28),Z5015,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u32 Z1193 32),Z5730,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2187,Z6868,Z2187,Z2187⟩,Z3328⟩,⟨⟨(R Z703 u94 94),(R Z5168 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1458,(R Z5864 u117 117),Z1458,Z1458⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z7261 u75 75),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,Z3799⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4754,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z916,Z5338,Z916,Z916⟩,⟨(R u100 Z1846 100),(R Z6288 u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2677,(R Z7849 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z368 71),Z4889,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5486,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u71 Z2022 71),Z6620,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R Z2964 u89 89) 121)⟩,⟨⟨Z587,(R Z5051 u117 117),Z587,Z587⟩,⟨(R Z1230 u96 96),(R Z5764 u117 117),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2255,(R Z6899 u116 116),Z2255,Z2255⟩,Z3388⟩,⟨⟨(R u71 Z745 71),(R Z5188 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6004,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),Z7425,(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4294,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z810 u96 96),Z5225,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u1 Z1666 1),Z6092,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z7602,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z287,Z4785,Z287,Z287⟩,⟨Z968,Z5394,Z968,Z968⟩,⟨Z1895,Z6380,Z1895,Z1895⟩,(R Z2821 u117 117)⟩,⟨⟨Z461,(R Z4933 u117 117),Z461,Z461⟩,⟨(R Z1126 u94 94),Z5544,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),(R Z6710 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3197 126)⟩,⟨⟨Z631,Z5086,Z631,Z631⟩,⟨(R u28 Z1347 28),(R Z5819 u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7078,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4539 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z868,Z5287,Z868,Z868⟩,⟨Z1730,(R Z6176 u75 75),Z1730,Z1730⟩,⟨Z2613,Z7704,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z315 7),(R Z4809 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z986,Z5415,Z986,Z986⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6464,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R Z2876 u127 127)⟩,⟨⟨Z486,(R Z4962 u117 117),Z486,Z486⟩,⟨(R u71 Z1163 71),Z5579,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6791 u116 116),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,(R u126 Z3304 126)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5141,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5844,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u126 Z2386 126),(R Z7220 u75 75),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4702,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z904,Z5313,Z904,Z904⟩,⟨Z1755,(R Z6232 u75 75),Z1755,Z1755⟩,⟨(R Z2660 u116 116),(R Z7794 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4865,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1023,Z5465,Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6576,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u28 Z554 28),(R Z5032 u117 117),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1198,Z5736,Z1198,Z1198⟩,⟨(R u43 Z2198 43),Z6885,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3355⟩,⟨⟨(R u7 Z710 7),Z5173,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5960,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2431,(R (R Z7276 u75 75) u116 116),Z2431,Z2431⟩,Z3824⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4761,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z938,Z5367,Z938,Z938⟩,⟨(R u100 Z1853 100),Z6304,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R Z2690 u36 36)⟩,⟨⟨(R u1 Z389 1),Z4896,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1076,Z5491,Z1076,Z1076⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6632,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R Z595 u75 75) u92 92),Z5063,(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R Z1234 u96 96),Z5769,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2281,(R Z6916 u75 75),Z2281,Z2281⟩,Z3422⟩,⟨⟨Z758,Z5198,Z758,Z758⟩,⟨(R u63 Z1566 63),Z6018,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u104 Z2489 104),Z7443,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4302,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z819 1),Z5261,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1692 65),Z6108,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2564,Z7615,Z2564,Z2564⟩⟩,⟨⟨Z293,Z4793,Z293,Z293⟩,⟨Z973,(R Z5399 u117 117),Z973,Z973⟩,⟨Z1902,Z6404,Z1902,Z1902⟩,(R u63 Z2830 63)⟩,⟨⟨Z472,Z4942,Z472,Z472⟩,⟨(R u7 Z1132 7),Z5559,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z6731 u75 75),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,(R u126 Z3202 126)⟩,⟨⟨Z641,Z5094,Z641,Z641⟩,⟨Z1358,Z5826,Z1358,Z1358⟩,⟨Z2334,(R Z7179 u75 75),Z2334,Z2334⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4582,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z882,Z5295,Z882,Z882⟩,⟨(R Z1738 u36 36),(R Z6192 u75 75),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2623,Z7729,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z320 71),Z4819,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z990 28),Z5424,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u104 Z1954 104),(R Z6488 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨Z490,Z4971,Z490,Z490⟩,⟨(R u71 Z1171 71),Z5710,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2164,(R Z6816 u116 116),Z2164,Z2164⟩,Z3319⟩,⟨⟨Z679,Z5151,Z679,Z679⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5850,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u126 Z2393 126),(R Z7226 u75 75),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4735,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z908,Z5320,Z908,Z908⟩,⟨Z1763,Z6248,Z1763,Z1763⟩,⟨(R Z2664 u116 116),Z7827,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4879 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1044,(R Z5469 u117 117),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6592,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u28 Z558 28),Z5040,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1209,Z5741,Z1209,Z1209⟩,⟨Z2242,Z6889,Z2242,Z2242⟩,Z3373⟩,⟨⟨(R u7 Z719 7),Z5178,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1487,Z5972,Z1487,Z1487⟩,⟨(R Z2451 u127 127),(R Z7289 u75 75),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4765,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z943,Z5371,Z943,Z943⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6324,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,Z2735⟩,⟨⟨(R u1 Z404 1),Z4906,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5496,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z6648 u116 116),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z599,(R Z5069 u117 117),Z599,Z599⟩,⟨(R u57 Z1254 57),Z5774,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u100 Z2285 100),Z6932,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3428⟩,⟨⟨(R u32 Z777 32),Z5203,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6030,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2499,(R Z7459 u116 116),Z2499,Z2499⟩,Z4226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4254,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z795,Z5214,Z795,Z795⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6048,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u57 Z2512 57),(R Z7486 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4773,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z952,(R Z5378 u117 117),Z952,Z952⟩,⟨Z1876,(R Z6344 u116 116),Z1876,Z1876⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R (R Z436 u75 75) u89 89),Z4919,(R (R Z436 u75 75) u89 89),(R (R Z436 u75 75) u89 89)⟩,⟨Z1105,(R Z5503 u117 117),Z1105,Z1105⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6690,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z620,Z5078,Z620,Z620⟩,⟨(R u28 Z1302 28),Z5780,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2295,Z6991,Z2295,Z2295⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4350,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z5270,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z6128,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7657,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z298 u69 69),Z4799,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z978 28),Z5405,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6428,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z2848⟩,⟨⟨Z479,Z4950,Z479,Z479⟩,⟨(R u7 Z1143 7),Z5570,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R Z6760 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u63 Z3231 63)⟩,⟨⟨(R Z650 u69 69),Z5099,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R Z1391 u75 75) u89 89) u92 92),(R Z5833 u117 117),(R (R (R Z1391 u75 75) u89 89) u92 92),(R (R (R Z1391 u75 75) u89 89) u92 92)⟩,⟨Z2345,(R Z7193 u75 75),Z2345,Z2345⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4642,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z894,Z5301,Z894,Z894⟩,⟨Z1744,(R Z6208 u75 75),Z1744,Z1744⟩,⟨Z2651,Z7778,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z329 71),Z4856,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1008,Z5454,Z1008,Z1008⟩,⟨(R u104 Z1965 104),Z6508,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u104 Z2912 104)⟩,⟨⟨Z546,(R Z5008 u117 117),Z546,Z546⟩,⟨Z1182,Z5715,Z1182,Z1182⟩,⟨Z2183,Z6838,Z2183,Z2183⟩,Z3324⟩,⟨⟨Z696,Z5165,Z696,Z696⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5858 u117 117),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u63 Z2404 63),(R Z7247 u75 75),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4749,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z913,Z5325,Z913,Z913⟩,⟨(R u100 Z1797 100),Z6272,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2671,Z7837,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z365 71),(R Z4885 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1054,Z5483,Z1054,Z1054⟩,⟨(R u71 Z2018 71),Z6608,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u28 Z566 28),(R Z5047 u117 117),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1224,(R Z5748 u117 117),Z1224,Z1224⟩,⟨(R u43 Z2249 43),Z6895,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3384⟩,⟨⟨(R u71 Z733 71),Z5184,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,Z5996,Z1553,Z1553⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z7392,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4286,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z807 u96 96),(R Z5218 u117 117),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z6068,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),(R Z7586 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z268,Z4781,Z268,Z268⟩,⟨Z964,Z5391,Z964,Z964⟩,⟨Z1888,Z6360,Z1888,Z1888⟩,(R u126 Z2815 126)⟩,⟨⟨Z453,Z4929,Z453,Z453⟩,⟨Z1114,(R Z5538 u117 117),Z1114,Z1114⟩,⟨(R u104 Z2080 104),(R Z6704 u116 116),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z626,Z5083,Z626,Z626⟩,⟨(R (R Z1340 u92 92) u94 94),Z5786,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7049 u75 75),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3489⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4406 u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z856 65),Z5274,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,Z6160,Z1712,Z1712⟩,⟨(R Z2610 u116 116),Z7701,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4806,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z982,Z5410,Z982,Z982⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6448,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨Z483,Z4959,Z483,Z483⟩,⟨(R u7 Z1149 7),Z5575,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2145,Z6784,Z2145,Z2145⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z654,Z5112,Z654,Z654⟩,⟨(R u28 Z1398 28),Z5840,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2380 126),(R Z7199 u75 75),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4666,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z901,(R Z5307 u117 117),Z901,Z901⟩,⟨(R u100 Z1752 100),(R Z6222 u75 75),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2657,Z7791,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4862,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5459,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1977,(R Z6528 u116 116),Z1977,Z1977⟩,(R Z2926 u116 116)⟩,⟨⟨Z551,Z5016,Z551,Z551⟩,⟨Z1194,Z5732,Z1194,Z1194⟩,⟨Z2188,Z6878,Z2188,Z2188⟩,Z3351⟩,⟨⟨(R Z704 u94 94),Z5169,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1459,Z5866,Z1459,Z1459⟩,⟨(R u63 Z2415 63),(R Z7262 u75 75),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3800⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4757,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z917,Z5363,Z917,Z917⟩,⟨(R u100 Z1848 100),Z6292,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2679,Z7850,Z2679,Z2679⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4891,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5488,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u71 Z2023 71),(R Z6622 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z590,(R Z5052 u117 117),Z590,Z590⟩,⟨Z1231,Z5765,Z1231,Z1231⟩,⟨Z2258,Z6900,Z2258,Z2258⟩,Z3390⟩,⟨⟨(R u71 Z746 71),Z5190,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u32 Z1558 32),Z6008,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z7440,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4298 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,Z5227,Z811,Z811⟩,⟨(R u1 Z1672 1),(R Z6096 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2556 u117 117),(R Z7603 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z288,Z4788,Z288,Z288⟩,⟨Z969,Z5395,Z969,Z969⟩,⟨Z1897,Z6392,Z1897,Z1897⟩,Z2825⟩,⟨⟨Z467,Z4935,Z467,Z467⟩,⟨(R Z1127 u94 94),Z5545,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2091 57),(R Z6712 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 Z3198 126)⟩,⟨⟨Z632,Z5088,Z632,Z632⟩,⟨(R u28 Z1349 28),Z5820,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2321 u61 61) u173 173),Z7155,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4543,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z873,(R Z5288 u117 117),Z873,Z873⟩,⟨Z1732,(R Z6180 u75 75),Z1732,Z1732⟩,⟨Z2617,Z7714,Z2617,Z2617⟩⟩,⟨⟨(R u7 Z316 7),Z4810,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z987 28),Z5420,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u104 Z1951 104),Z6468,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨Z487,Z4963,Z487,Z487⟩,⟨(R u71 Z1165 71),(R Z5581 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6807,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5145,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u28 Z1403 28),Z5845,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 Z2388 126),(R Z7223 u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4714 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z905,Z5316,Z905,Z905⟩,⟨Z1756,Z6236,Z1756,Z1756⟩,⟨(R Z2661 u116 116),Z7795,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4866,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1025,Z5466,Z1025,Z1025⟩,⟨(R u7 Z1995 7),Z6580,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z555,Z5034,Z555,Z555⟩,⟨(R u32 Z1200 32),Z5738,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u43 Z2207 43),Z6886,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3357⟩,⟨⟨(R u7 Z713 7),(R Z5174 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5962 u75 75),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7277 u75 75),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3825⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4762,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z940,Z5368,Z940,Z940⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6308,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R Z2691 u36 36)⟩,⟨⟨(R u1 Z392 1),(R Z4899 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1077,Z5492,Z1077,Z1077⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6638,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z5065,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R u57 Z1239 57),(R Z5770 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2282 100),Z6920,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3424⟩,⟨⟨(R u32 Z770 32),Z5200,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1590,Z6020,Z1590,Z1590⟩,⟨Z2490,Z7454,Z2490,Z2490⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4303,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z5262,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z6112,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z7627,Z2576,Z2576⟩⟩,⟨⟨(R Z294 u69 69),Z4794,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z974,Z5400,Z974,Z974⟩,⟨Z1908,Z6408,Z1908,Z1908⟩,(R u63 Z2836 63)⟩,⟨⟨Z473,Z4945,Z473,Z473⟩,⟨(R u7 Z1135 7),Z5561,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),Z6733,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3204 126)⟩,⟨⟨Z644,Z5095,Z644,Z644⟩,⟨Z1385,(R Z5828 u117 117),Z1385,Z1385⟩,⟨Z2336,(R Z7187 u75 75),Z2336,Z2336⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4622,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z885,Z5296,Z885,Z885⟩,⟨(R u100 Z1739 100),(R Z6200 u75 75),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2626,Z7731,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z321 71),Z4824,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z993 u148 148),Z5425,(R Z993 u148 148),(R Z993 u148 148)⟩,⟨Z1957,Z6492,Z1957,Z1957⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z491,(R Z4975 u117 117),Z491,Z491⟩,⟨(R u71 Z1172 71),Z5711,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2166,Z6817,Z2166,Z2166⟩,Z3320⟩,⟨⟨Z680,Z5152,Z680,Z680⟩,⟨(R u28 Z1409 28),(R Z5853 u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 Z2394 126),(R Z7229 u75 75),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4745,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,Z5321,Z909,Z909⟩,⟨Z1765,Z6252,Z1765,Z1765⟩,⟨Z2665,(R Z7828 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z361 71),Z4880,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1046,Z5470,Z1046,Z1046⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6596 u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u28 Z560 28),Z5042,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1212,(R Z5743 u117 117),Z1212,Z1212⟩,⟨(R u43 Z2243 43),Z6890,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3375⟩,⟨⟨(R u7 Z720 7),(R Z5179 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1495 u89 89) u94 94),Z5976,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7291 u75 75),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3978⟩⟩,⟨⟨⟨Z188,Z4766,Z188,Z188⟩,⟨Z945,Z5374,Z945,Z945⟩,⟨(R (R u100 Z1868 100) u116 116),Z6328,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2738⟩,⟨⟨(R u1 Z405 1),Z4907,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5497,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6652,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,Z3071⟩,⟨⟨Z605,Z5070,Z605,Z605⟩,⟨Z1256,(R Z5775 u117 117),Z1256,Z1256⟩,⟨(R u100 Z2286 100),Z6942,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3441⟩,⟨⟨Z780,(R Z5204 u117 117),Z780,Z780⟩,⟨(R (R Z1602 u96 96) u127 127),Z6032,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u104 Z2500 104),(R Z7472 u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4270,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z797,Z5215,Z797,Z797⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6052,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u57 Z2518 57),Z7487,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z247,Z4776,Z247,Z247⟩,⟨Z954,Z5379,Z954,Z954⟩,⟨Z1877,Z6348,Z1877,Z1877⟩,(R u126 Z2809 126)⟩,⟨⟨Z440,Z4921,Z440,Z440⟩,⟨Z1108,(R Z5504 u117 117),Z1108,Z1108⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6694 u116 116),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R Z3120 u92 92)⟩,⟨⟨Z621,Z5080,Z621,Z621⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z5781,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨Z2308,Z7031,Z2308,Z2308⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4362,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z5271,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),Z6136,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2605,Z7659,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z304 7),Z4802,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z979 28),Z5406,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6434,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,Z2857⟩,⟨⟨Z480,Z4952,Z480,Z480⟩,⟨(R u7 Z1145 7),Z5572,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2131 u107 107),(R Z6761 u75 75),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z651 u69 69),Z5100,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1393 u75 75) u89 89),Z5835,(R (R Z1393 u75 75) u89 89),(R (R Z1393 u75 75) u89 89)⟩,⟨Z2346,(R Z7194 u75 75),Z2346,Z2346⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4643,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z895,(R Z5303 u117 117),Z895,Z895⟩,⟨Z1746,(R Z6212 u75 75),Z1746,Z1746⟩,⟨Z2652,Z7779,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z330 71),Z4857,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1017 u92 92),Z5456,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u104 Z1966 104),Z6512,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u104 Z2914 104)⟩,⟨⟨Z547,Z5010,Z547,Z547⟩,⟨Z1186,Z5725,Z1186,Z1186⟩,⟨Z2185,Z6852,Z2185,Z2185⟩,Z3325⟩,⟨⟨(R Z701 u94 94),Z5166,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u28 Z1414 28),Z5860,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u63 (R u43 Z2407 43) 63),(R Z7257 u75 75),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,Z3794⟩⟩,⟨⟨⟨Z141,Z4752,Z141,Z141⟩,⟨Z914,Z5332,Z914,Z914⟩,⟨(R Z1817 u107 107),Z6280,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2673,Z7839,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z366 71),Z4886,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1060,(R Z5484 u117 117),Z1060,Z1060⟩,⟨(R u71 Z2019 71),Z6614,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2959 121)⟩,⟨⟨Z583,Z5048,Z583,Z583⟩,⟨Z1227,Z5750,Z1227,Z1227⟩,⟨(R u43 Z2252 43),Z6897,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3385⟩,⟨⟨(R u71 Z739 71),Z5185,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u32 Z1554 32),Z5998,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7414,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4290,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z808 u96 96),Z5219,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1659,Z6076,Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z7587,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z269,Z4782,Z269,Z269⟩,⟨Z966,Z5392,Z966,Z966⟩,⟨Z1893,Z6368,Z1893,Z1893⟩,(R u126 Z2816 126)⟩,⟨⟨Z456,Z4931,Z456,Z456⟩,⟨(R Z1123 u94 94),Z5540,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,Z6706,Z2083,Z2083⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z628,(R Z5084 u117 117),Z628,Z628⟩,⟨Z1341,Z5817,Z1341,Z1341⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7050 u75 75),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z4526,Z35,Z35⟩,⟨(R Z859 u89 89),Z5275,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1717,Z6168,Z1717,Z1717⟩,⟨Z2611,Z7702,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z310 7),Z4807,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u28 Z984 28),(R Z5412 u117 117),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6452,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R Z2874 u117 117)⟩,⟨⟨Z484,Z4960,Z484,Z484⟩,⟨(R u71 Z1158 71),(R Z5577 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6789,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u126 Z3301 126)⟩,⟨⟨Z657,Z5113,Z657,Z657⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5841,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u126 Z2382 126),(R (R Z7200 u75 75) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4683,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z902,(R Z5308 u117 117),Z902,Z902⟩,⟨(R u100 Z1753 100),(R Z6224 u75 75),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2658,(R Z7792 u116 116),Z2658,Z2658⟩⟩,⟨⟨Z334,Z4863,Z334,Z334⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5460 u117 117),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1990 7),Z6532,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u28 Z552 28),(R Z5017 u117 117),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1195,(R Z5734 u117 117),Z1195,Z1195⟩,⟨(R u43 Z2194 43),Z6880,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3352⟩,⟨⟨Z705,Z5170,Z705,Z705⟩,⟨Z1461,(R Z5869 u117 117),Z1461,Z1461⟩,⟨(R u63 (R u43 Z2418 43) 63),(R (R Z7263 u75 75) u116 116),(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,Z3820⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4758,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z919,Z5365,Z919,Z919⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6296,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2681,(R Z7851 u116 116),Z2681,Z2681⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4892,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5489,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6626,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R (R Z593 u75 75) u92 92),Z5054,(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R Z1232 u96 96),Z5766,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2261,(R Z6902 u75 75),Z2261,Z2261⟩,Z3412⟩,⟨⟨(R u71 Z751 71),Z5193,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6014,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u104 Z2485 104),Z7441,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4299 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z5231 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1677 1),Z6100,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2560,Z7604,Z2560,Z2560⟩⟩,⟨⟨Z290,Z4789,Z290,Z290⟩,⟨Z970,Z5397,Z970,Z970⟩,⟨Z1898,(R Z6396 u116 116),Z1898,Z1898⟩,Z2826⟩,⟨⟨Z469,Z4937,Z469,Z469⟩,⟨(R Z1128 u94 94),Z5548,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2093 57),Z6713,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3200 126)⟩,⟨⟨Z635,Z5091,Z635,Z635⟩,⟨Z1352,Z5821,Z1352,Z1352⟩,⟨Z2326,Z7167,Z2326,Z2326⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4546,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z877,Z5290,Z877,Z877⟩,⟨(R Z1734 u36 36),(R Z6184 u75 75),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2619,Z7727,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z317 7),Z4811,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z988 28),Z5421,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u104 Z1952 104),Z6472,(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z2878⟩,⟨⟨Z488,Z4964,Z488,Z488⟩,⟨(R u71 Z1167 71),(R Z5582 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6811,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3317⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5146,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5847 u117 117),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u126 Z2390 126),(R Z7224 u75 75),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3647⟩⟩,⟨⟨⟨Z87,Z4722,Z87,Z87⟩,⟨Z906,Z5317,Z906,Z906⟩,⟨Z1757,Z6240,Z1757,Z1757⟩,⟨(R Z2662 u116 116),(R Z7796 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4876,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1027,Z5467,Z1027,Z1027⟩,⟨(R u7 Z1996 7),Z6588,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u28 Z556 28),Z5036,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1201,(R Z5739 u117 117),Z1201,Z1201⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),Z6887,(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,Z3359⟩,⟨⟨(R u7 Z714 7),Z5175,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5964 u75 75),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2449 u107 107),(R Z7287 u75 75),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3854⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4763,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z941,(R Z5369 u117 117),Z941,Z941⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6316,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,Z2731⟩,⟨⟨(R u1 Z395 1),Z4901,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1079,Z5494,Z1079,Z1079⟩,⟨(R u104 Z2064 104),Z6642,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z5067,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R u57 Z1242 57),Z5771,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2283 100),Z6921,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3425⟩,⟨⟨Z771,Z5201,Z771,Z771⟩,⟨Z1591,(R Z6024 u116 116),Z1591,Z1591⟩,⟨(R u104 Z2495 104),Z7457,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4306,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z828 1),Z5263,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1695 65),Z6116,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7630 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4795 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z975 28),Z5401,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1919 u69 69),Z6416,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2837⟩,⟨⟨Z476,Z4946,Z476,Z476⟩,⟨(R u7 Z1137 7),(R Z5562 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z6744,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z646 u69 69),Z5096,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R Z1388 u75 75) u89 89) u92 92),Z5829,(R (R (R Z1388 u75 75) u89 89) u92 92),(R (R (R Z1388 u75 75) u89 89) u92 92)⟩,⟨Z2339,(R Z7189 u75 75),Z2339,Z2339⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4630,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z887,Z5298,Z887,Z887⟩,⟨(R u100 Z1740 100),(R Z6202 u75 75),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2632,(R Z7732 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z322 71),Z4849,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z997,Z5426,Z997,Z997⟩,⟨Z1960,Z6500,Z1960,Z1960⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨Z492,Z4977,Z492,Z492⟩,⟨(R u71 Z1174 71),Z5712,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,Z6835,Z2171,Z2171⟩,Z3321⟩,⟨⟨Z683,(R Z5153 u117 117),Z683,Z683⟩,⟨(R u28 Z1410 28),Z5854,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2396,(R Z7239 u75 75),Z2396,Z2396⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4746,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z910,Z5322,Z910,Z910⟩,⟨(R Z1788 u36 36),Z6260,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2667,Z7829,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z362 71),Z4881,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1047,Z5471,Z1047,Z1047⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6598,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u28 Z563 28),(R Z5043 u117 117),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1215,Z5744,Z1215,Z1215⟩,⟨(R u43 Z2245 43),Z6892,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3376⟩,⟨⟨(R u7 Z722 7),Z5180,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1496 u89 89) u94 94),Z5980,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7298,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4768,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z947,Z5375,Z947,Z947⟩,⟨Z1871,Z6336,Z1871,Z1871⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R u65 Z418 65),Z4914,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5499 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2070 104),Z6664,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u28 Z3091 28)⟩,⟨⟨Z606,Z5071,Z606,Z606⟩,⟨Z1288,Z5776,Z1288,Z1288⟩,⟨Z2287,Z6943,Z2287,Z2287⟩,Z3443⟩,⟨⟨Z785,Z5206,Z785,Z785⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z6036 u75 75),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2503,Z7483,Z2503,Z2503⟩,Z4233⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39290 ok39290)
