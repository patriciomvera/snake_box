import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s28479 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8043591149838238384156) (lf 155653) (lf 155653)) (node (lf 128104447385737) (lf 8855392024062220468288) (lf 128104447385737) (lf 128104447385737)) (node (lf 14295916691) (lf 1130534359763107882) (lf 14295916691) (lf 14295916691)) (node (lf 3309863) (lf 999910174259494944) (lf 3309863) (lf 3309863))) (node (node (lf 1155085) (lf 92366090747944) (lf 1155085) (lf 1155085)) (node (lf 132503030833321) (lf 8486511200076538052698) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510338139) (lf 5682272789415183171592) (lf 6510338139) (lf 6510338139)) (node (lf 3457383) (lf 7453277332776530870314) (lf 3457383) (lf 3457383))) (node (node (lf 14295408773) (lf 864785692227010604) (lf 14295408773) (lf 14295408773)) (node (lf 1564830) (lf 1103489670241091596) (lf 1564830) (lf 1564830)) (node (lf 131957301805228) (lf 7453178237092054122508) (lf 131957301805228) (lf 131957301805228)) (lf 981879286095626284)) (node (node (lf 53330676293661) (lf 8855419039062914973748) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979623499) (lf 137999715434528) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056413) (lf 7453232285785140805654) (lf 2056413) (lf 2056413)) (lf 981901273039798283))) (node (node (node (lf 1597579) (lf 1080949679992553500) (lf 1597579) (lf 1597579)) (node (lf 94569476931722) (lf 8486511185782886891584) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232775720983) (lf 1130512370872401982) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277113) (lf 7231979450987862016036) (lf 3277113) (lf 3277113))) (node (node (lf 647199) (lf 8265096200508301541416) (lf 647199) (lf 647199)) (node (lf 12148170899) (lf 1117019159479009382) (lf 12148170899) (lf 12148170899)) (node (lf 193520556818520) (lf 972852292208558088) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391859) (lf 7305793455477668479024) (lf 3391859) (lf 3391859))) (node (node (lf 14496727176) (lf 9150593961442522431532) (lf 14496727176) (lf 14496727176)) (node (lf 5033730115) (lf 1130507970007253012) (lf 5033730115) (lf 5033730115)) (node (lf 16108085454) (lf 7010528436916257636364) (lf 16108085454) (lf 16108085454)) (lf 1035926879402246196)) (node (node (lf 12013887651) (lf 954868679756480570) (lf 12013887651) (lf 12013887651)) (node (lf 13758980293) (lf 16846225440) (lf 13758980293) (lf 13758980293)) (node (lf 3285391) (lf 8191237156723686408214) (lf 3285391) (lf 3285391)) (lf 119853881704455))) (node (node (node (lf 11074084997) (lf 981870487788011548) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 1035940071327170636) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120967257) (lf 138004280148036) (lf 8120967257) (lf 8120967257)) (node (lf 3457357) (lf 7010555472807673069606) (lf 3457357) (lf 3457357))) (node (node (lf 3288473613) (lf 1008898682219397160) (lf 3288473613) (lf 3288473613)) (node (lf 1396149972701069334) (lf 1103478674856214536) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1892455) (lf 6494019600652427411464) (lf 1892455) (lf 1892455)) (node (lf 3441023) (lf 7969885257028256448574) (lf 3441023) (lf 3441023))) (node (node (lf 1286173) (lf 7822284277342989189172) (lf 1286173) (lf 1286173)) (node (lf 6778691653) (lf 1130494776001740822) (lf 6778691653) (lf 6778691653)) (node (lf 811091) (lf 8191264172823892541452) (lf 811091) (lf 811091)) (lf 119856096297018)) (node (node (lf 810742502202319010) (lf 1080980466318344250) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 7449731147) (lf 1103503965503078436) (lf 7449731147) (lf 7449731147)) (node (lf 3211535) (lf 7969741122048971030554) (lf 3211535) (lf 3211535)) (lf 1080990363466727526))) (node (node (node (lf 1122313) (lf 7084360464600666636328) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 1117009263874359380) (lf 3154468903) (lf 3154468903)) (node (lf 9224371956933029609626) (lf 1130534361910591562) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490139) (lf 7969876236634862157862) (lf 3490139) (lf 3490139))) (node (node (lf 10403111059) (lf 810742497637990444) (lf 10403111059) (lf 10403111059)) (node (lf 532533) (lf 1103512759717183496) (lf 532533) (lf 532533)) (node (lf 136905372803303) (lf 8781541966586139164680) (lf 136905372803303) (lf 136905372803303)) (node (lf 864783491727163403) (lf 8191327255104513048646) (lf 864783491727163403) (lf 864783491727163403))) (node (node (lf 2214846487) (lf 8265096207105371308084) (lf 2214846487) (lf 2214846487)) (node (lf 113263053914246) (lf 1130534358420930582) (lf 113263053914246) (lf 113263053914246)) (node (lf 1728691) (lf 7453250299084138692628) (lf 1728691) (lf 1728691)) (lf 1008911876090232843)) (node (node (lf 22542605918217) (lf 7114358842) (lf 22542605918217) (lf 22542605918217)) (node (lf 16175079631) (lf 1103500667102363686) (lf 16175079631) (lf 16175079631)) (node (lf 3244315) (lf 891803990382395424) (lf 3244315) (lf 3244315)) (lf 774704901707366428)))) (node (node (node (node (lf 548899) (lf 810733701947621404) (lf 548899) (lf 548899)) (node (lf 1044928033423917192) (lf 105559827857472) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1531272257522515988) (lf 1103490772168654896) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244331) (lf 127557845057568) (lf 3244331) (lf 3244331))) (node (node (lf 81000834017446539126980612) (lf 864783493203755048) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751733905) (lf 1080983764853358682) (lf 106114751733905) (lf 106114751733905)) (node (lf 6376087639) (lf 7010438362724686807048) (lf 6376087639) (lf 6376087639)) (node (lf 3391851) (lf 8781505956480817807402) (lf 3391851) (lf 3391851))) (node (node (lf 7822230220957683957892) (lf 8855301941074556616748) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362592289) (lf 1130514566540247052) (lf 4362592289) (lf 4362592289)) (node (lf 62129856929871) (lf 747674506507845644) (lf 62129856929871) (lf 62129856929871)) (lf 94565113888779)) (node (node (lf 87046201075363972919820304) (lf 8855446060660679245876) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99740291179273090748661770) (lf 134701985955872) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 137455329968348) (lf 8781397859094644441110) (lf 137455329968348) (lf 137455329968348)) (lf 1117009263874179083))) (node (node (node (lf 7158066364012550996100) (lf 8265006121918684200988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 105560230625344) (lf 1417261) (lf 1417261)) (node (lf 12617996333166656897046) (lf 1130525565012131902) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3227975) (lf 7453367401470543560740) (lf 3227975) (lf 3227975))) (node (node (lf 1187975) (lf 9150539916047970631720) (lf 1187975) (lf 1187975)) (node (lf 3557072917) (lf 1130480481410842632) (lf 3557072917) (lf 3557072917)) (node (lf 123709958095064) (lf 7453223270889304653832) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375481) (lf 7453376415266868084784) (lf 3375481) (lf 3375481))) (node (node (lf 50031738724379) (lf 864790088797077556) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 1130514567077117972) (lf 14161584323) (lf 14161584323)) (node (lf 24696987758) (lf 8781415867995595816972) (lf 24696987758) (lf 24696987758)) (lf 98965375500340)) (node (node (lf 55528357437477) (lf 105559827677242) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713566560397) (lf 1130496975964553252) (lf 112713566560397) (lf 112713566560397)) (node (lf 3547567) (lf 8191264178321450680342) (lf 3547567) (lf 3547567)) (lf 123152013983755))) (node (node (node (lf 13221601413) (lf 1035913683316555804) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 116555346788436) (lf 130304007577765) (lf 130304007577765)) (node (lf 16711950553) (lf 1103500669249847366) (lf 16711950553) (lf 16711950553)) (node (lf 3424597) (lf 8191147093527231856678) (lf 3424597) (lf 3424597))) (node (node (lf 9731940489) (lf 1116985074618499112) (lf 9731940489) (lf 9731940489)) (node (lf 532521) (lf 1103489669972656136) (lf 532521) (lf 532521)) (node (lf 1612349146651181094) (lf 7305703361494888349704) (lf 1612349146651181094) (lf 1612349146651181094)) (node (lf 756690508633669660) (lf 8191327250706466537534) (lf 756690508633669660) (lf 756690508633669660))) (node (node (lf 15944730714125) (lf 864790091213045812) (lf 15944730714125) (lf 15944730714125)) (node (lf 954875284410613892) (lf 1103486372377247766) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056437) (lf 7453160227091591118868) (lf 2056437) (lf 2056437)) (lf 126453166161978)) (node (node (lf 810742502202318980) (lf 6711590970) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1695947) (lf 1130534359360454692) (lf 1695947) (lf 1695947)) (node (lf 3326223) (lf 7453340374375221149722) (lf 3326223) (lf 3326223)) (lf 6346436651858344083484))) (node (node (node (lf 11342520453) (lf 8043591156435308150824) (lf 11342520453) (lf 11342520453)) (node (lf 7449468967) (lf 1080983764853276758) (lf 7449468967) (lf 7449468967)) (node (lf 14832853205) (lf 134705745477726) (lf 14832853205) (lf 14832853205)) (node (lf 3408225) (lf 8191246172719034187814) (lf 3408225) (lf 3408225))) (node (node (lf 1220629) (lf 9150395803058917769260) (lf 1220629) (lf 1220629)) (node (lf 434205) (lf 1130488178260787212) (lf 434205) (lf 434205)) (node (lf 136355549880550) (lf 1044953869933281288) (lf 136355549880550) (lf 136355549880550)) (node (lf 92368037249064) (lf 1071984267951456326) (lf 92368037249064) (lf 92368037249064))) (node (node (lf 4228112411) (lf 8855392017465150701620) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177349128326) (lf 1130496975293464602) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007221) (lf 792716001010778134) (lf 2007221) (lf 2007221)) (lf 105560230330379)) (node (node (lf 3288670245) (lf 1117019159478976570) (lf 3288670245) (lf 3288670245)) (node (lf 16175079569) (lf 1103512761730449446) (lf 16175079569) (lf 16175079569)) (node (lf 3211553) (lf 909820588183601184) (lf 3211553) (lf 3211553)) (lf 8043555121041219354652)))) (node (node (node (node (lf 1204357) (lf 918820090991296540) (lf 1204357) (lf 1204357)) (node (lf 32438747504683) (lf 1116998268757917760) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510330671253) (lf 1103503966308384816) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211569) (lf 7231871364596804927524) (lf 3211569) (lf 3211569))) (node (node (lf 6346382602072256233604) (lf 8486367057400671240232) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1080969475564863656) (lf 123152416669792) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123160269373646) (lf 1044917586049024008) (lf 123160269373646) (lf 123160269373646)) (node (lf 3342703) (lf 1044946175633473578) (lf 3342703) (lf 3342703))) (node (node (lf 10134659209) (lf 8855392013067104190508) (lf 10134659209) (lf 10134659209)) (node (lf 4362477601) (lf 138004279689228) (lf 4362477601) (lf 4362477601)) (node (lf 7449960551) (lf 127552744325132) (lf 7449960551) (lf 7449960551)) (lf 98965375107124)) (node (node (lf 2617548835) (lf 1080962874132430900) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 138001863180320) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 25636356158) (lf 1044931880639922198) (lf 25636356158) (lf 25636356158)) (lf 126452897726550))) (node (node (node (lf 2483101701) (lf 9150449837458353291292) (lf 2483101701) (lf 2483101701)) (node (lf 3020251173) (lf 8855473088855513284672) (lf 3020251173) (lf 3020251173)) (node (lf 5973401685) (lf 1103490773510832196) (lf 5973401685) (lf 5973401685)) (node (lf 3490121) (lf 7969885242734605287460) (lf 3490121) (lf 3490121))) (node (node (lf 1695883) (lf 1035920280117755944) (lf 1695883) (lf 1695883)) (node (lf 1098977826827436180) (lf 134699301470216) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6778806307) (lf 7010510420318724866056) (lf 6778806307) (lf 6778806307)) (node (lf 3473785) (lf 1044953872617635888) (lf 3473785) (lf 3473785))) (node (node (lf 85232590957989897477251082) (lf 981883680853540916) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235342531) (lf 138004279754772) (lf 15235342531) (lf 15235342531)) (node (lf 132507192107185) (lf 7969849200743446724620) (lf 132507192107185) (lf 132507192107185)) (lf 105557411708935)) (node (node (lf 88255274378863047984037892) (lf 1116998268757737530) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14832738445) (lf 1130507971080994852) (lf 14832738445) (lf 14832738445)) (node (lf 3260681) (lf 1071984264730230806) (lf 3260681) (lf 3260681)) (lf 1080987064931844192))) (node (node (node (lf 73735) (lf 774711498777133096) (lf 73735) (lf 73735)) (node (lf 1062946280693907620) (lf 8486511196778003169364) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1558297154224275530) (lf 134705745281094) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3408215) (lf 7305766428382346068006) (lf 3408215) (lf 3408215))) (node (node (lf 1187977) (lf 1116985074618548264) (lf 1187977) (lf 1187977)) (node (lf 1405189058732654632) (lf 1103492968507588616) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 128108608413863) (lf 8781442887394336833544) (lf 128108608413863) (lf 128108608413863)) (node (lf 85765799510027) (lf 7969885260326791331908) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 121506572181645) (lf 9150449850652492824628) (lf 121506572181645) (lf 121506572181645)) (node (lf 116561924366468) (lf 1103490770423824406) (lf 116561924366468) (lf 116561924366468)) (node (lf 2056439) (lf 855765297221861396) (lf 2056439) (lf 2056439)) (lf 131948912001035)) (node (node (lf 88859811084653856798556166) (lf 119853881704506) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 1103486373450989606) (lf 13893198023) (lf 13893198023)) (node (lf 3293461) (lf 7453376403172240179226) (lf 3293461) (lf 3293461)) (lf 7822176177757792567324))) (node (node (node (lf 106507) (lf 810740299017388072) (lf 106507) (lf 106507)) (node (lf 62125695672361) (lf 123152416637014) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101305037) (lf 134706148212846) (lf 15101305037) (lf 15101305037)) (node (lf 3375461) (lf 8191264187117543702566) (lf 3375461) (lf 3375461))) (node (node (lf 10537312403) (lf 981879282807029804) (lf 10537312403) (lf 10537312403)) (node (lf 4362592315) (lf 1130493675819008012) (lf 4362592315) (lf 4362592315)) (node (lf 136355549880488) (lf 7453151215494289850380) (lf 136355549880488) (lf 136355549880488)) (lf 1116985074618007563)) (node (node (lf 6375858207) (lf 98962758090804) (lf 6375858207) (lf 6375858207)) (node (lf 5973254153) (lf 1130511268944838682) (lf 5973254153) (lf 5973254153)) (node (lf 136905775456473) (lf 6125057705276382412822) (lf 136905775456473) (lf 136905775456473)) (lf 1116998269764829248)) (node (node (lf 97318121824421) (lf 918839882871832640) (lf 97318121824421) (lf 97318121824421)) (node (lf 1080987069697327248) (lf 1130511270018580522) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3178789) (lf 882809985133166624) (lf 3178789) (lf 3178789)) (lf 774704904928591900)))) (node (node (node (node (lf 1335431) (lf 1008892084880883740) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 981890278997311552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002018649834291348) (lf 1103512762401538096) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3408183) (lf 1044926384021225508) (lf 3408183) (lf 3408183))) (node (node (lf 139275) (lf 7822338313941447966760) (lf 139275) (lf 139275)) (node (lf 1466419) (lf 126450951569508) (lf 1466419) (lf 1466419)) (node (lf 123160269275294) (lf 7453178234893030866952) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457393) (lf 7453340386469849055280) (lf 3457393) (lf 3457393))) (node (node (lf 10067542152) (lf 1035922479141011500) (lf 10067542152) (lf 10067542152)) (node (lf 12953567408) (lf 137998641659924) (lf 12953567408) (lf 12953567408)) (node (lf 110620845065368920025317422) (lf 7305658327697637818380) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 954862082686615563)) (node (node (lf 11476967587) (lf 9150620987438333214772) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 138002265882656) (lf 1679437) (lf 1679437)) (node (lf 3219847) (lf 7969849206241004863510) (lf 3219847) (lf 3219847)) (lf 1008926169741606923))) (node (node (node (lf 2483200005) (lf 85768618557468) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 9150666030031676768320) (lf 26941055082509) (lf 26941055082509)) (node (lf 8120901719) (lf 1130522266879852612) (lf 8120901719) (lf 8120901719)) (node (lf 3342667) (lf 6494019617145101828134) (lf 3342667) (lf 3342667))) (node (node (lf 927828394321723526) (lf 981877084455125032) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 516135) (lf 1103473177297993736) (lf 516135) (lf 516135)) (node (lf 195719848542276) (lf 7969741112153366380552) (lf 195719848542276) (lf 195719848542276)) (node (lf 3416479) (lf 7969876249829001691198) (lf 3416479) (lf 3416479))) (node (node (lf 8043492070650799079562) (lf 98963160514612) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6778560579) (lf 137998775877654) (lf 6778560579) (lf 6778560579)) (node (lf 16175177961) (lf 1044942875085275148) (lf 16175177961) (lf 16175177961)) (lf 116553870163979)) (node (node (lf 99517413531813) (lf 116554004594746) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854107422429315212) (lf 1130512369127571492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3244301) (lf 7453223280784909303834) (lf 3244301) (lf 3244301)) (lf 126450683117579))) (node (node (node (lf 1122439) (lf 8043555127638289121320) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 1117009263874310228) (lf 3288719403) (lf 3288719403)) (node (lf 12765570287405265141786) (lf 1103503968053215306) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3359067) (lf 1044939578295173158) (lf 3359067) (lf 3359067))) (node (node (lf 1812111379) (lf 7822230229749414133804) (lf 1812111379) (lf 1812111379)) (node (lf 532539) (lf 1103503963624030216) (lf 532539) (lf 532539)) (node (lf 8781695141208057757862) (lf 7969849198544423469064) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 1035913685262712860) (lf 1044953873959813188) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 990878240020267148) (lf 918833287144243252) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6912925767) (lf 1103500666028621846) (lf 6912925767) (lf 6912925767)) (node (lf 2056419) (lf 1044925283435839508) (lf 2056419) (lf 2056419)) (lf 105562176667712)) (node (node (lf 126455045701766) (lf 1035951066443415610) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040714439) (lf 1103490771497566246) (lf 16040714439) (lf 16040714439)) (node (lf 3277079) (lf 8191327230915257237530) (lf 3277079) (lf 3277079)) (lf 756690506016423964))) (node (node (node (lf 1155211) (lf 92364748570664) (lf 1155211) (lf 1155211)) (node (lf 91882494582086001678942224) (lf 136347495727190) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832738461) (lf 7453115184498247565320) (lf 14832738461) (lf 14832738461)) (node (lf 3506533) (lf 1044953871946547238) (lf 3506533) (lf 3506533))) (node (node (lf 10537312389) (lf 94565114003500) (lf 10537312389) (lf 10537312389)) (node (lf 12886466718) (lf 1103478675124649996) (lf 12886466718) (lf 12886466718)) (node (lf 1630361895557480490) (lf 7453160222693544607756) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 94561892663307)) (node (node (lf 12819095703) (lf 1116991671688151092) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 1130525562596212762) (lf 1663051) (lf 1663051)) (node (lf 1121531563521933528) (lf 1044925283570057238) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 112157300195339)) (node (node (lf 128104984289447) (lf 8265096213702441074752) (lf 128104984289447) (lf 128104984289447)) (node (lf 6107603027) (lf 1130514568553513002) (lf 6107603027) (lf 6107603027)) (node (lf 3162407) (lf 1071961172301299744) (lf 3162407) (lf 3162407)) (lf 7084360458003596869660))))) (node (node (node (node (node (lf 286725) (lf 8264952078723155656732) (lf 286725) (lf 286725)) (node (lf 128104984289417) (lf 9150539929242110165056) (lf 128104984289417) (lf 128104984289417)) (node (lf 14698569923) (lf 1103486374122078256) (lf 14698569923) (lf 14698569923)) (node (lf 3326247) (lf 127556905418784) (lf 3326247) (lf 3326247))) (node (node (lf 42334217805837) (lf 1080956277062320168) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751766673) (lf 1008926170412744794) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332690001999) (lf 675614713043927048) (lf 53332690001999) (lf 53332690001999)) (node (lf 3506535) (lf 7231979454286396899370) (lf 3506535) (lf 3506535))) (node (node (lf 14295670933) (lf 864785693166534700) (lf 14295670933) (lf 14295670933)) (node (lf 1581121) (lf 1130511268005314572) (lf 1581121) (lf 1581121)) (node (lf 1957999) (lf 7969687071156861091852) (lf 1957999) (lf 1957999)) (lf 94564711235595)) (node (node (lf 10625612834976808796176) (lf 9150566944242804670516) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 58829979639883) (lf 134701314785312) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007277) (lf 7969741119849947774998) (lf 2007277) (lf 2007277)) (lf 1008922873824018516))) (node (node (node (lf 1335443) (lf 7822284264148849655836) (lf 1335443) (lf 1335443)) (node (lf 11544125578) (lf 8855446067257749012544) (lf 11544125578) (lf 11544125578)) (node (lf 48934106488855) (lf 1103492972131467326) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 7453340379872779288612) (lf 3350935) (lf 3350935))) (node (node (lf 647215) (lf 954855486690852904) (lf 647215) (lf 647215)) (node (lf 1482805) (lf 9150666050922397696102) (lf 1482805) (lf 1482805)) (node (lf 15101321437) (lf 127552475889672) (lf 15101321437) (lf 15101321437)) (node (lf 3473779) (lf 7453367408067613327408) (lf 3473779) (lf 3473779))) (node (node (lf 1269787) (lf 1035922479141126188) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 1103489670777962516) (lf 5033746499) (lf 5033746499)) (node (lf 131957436235982) (lf 7305676342096147333132) (lf 131957436235982) (lf 131957436235982)) (lf 1035926877187244043)) (node (node (lf 15235113123) (lf 105558888153146) (lf 15235113123) (lf 15235113123)) (node (lf 14832738507) (lf 138004682096672) (lf 14832738507) (lf 14832738507)) (node (lf 3293443) (lf 7453376400973216923670) (lf 3293443) (lf 3293443)) (lf 119856096428122))) (node (node (node (lf 13221568645) (lf 1008892085149630492) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 1117004865827799116) (lf 130303739125925) (lf 130303739125925)) (node (lf 136904298930389) (lf 1103512763743715396) (lf 136904298930389) (lf 136904298930389)) (node (lf 3490125) (lf 7231916401692590342182) (lf 3490125) (lf 3490125))) (node (node (lf 2214731785) (lf 8486511172588747358248) (lf 2214731785) (lf 2214731785)) (node (lf 532533) (lf 1130500272620437512) (lf 532533) (lf 532533)) (node (lf 61029808365639) (lf 7453250292487068925960) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473791) (lf 8191246185913173721150) (lf 3473791) (lf 3473791))) (node (node (lf 18143888236565) (lf 864790090273521716) (lf 18143888236565) (lf 18143888236565)) (node (lf 6778560517) (lf 1130496975025029142) (lf 6778560517) (lf 6778560517)) (node (lf 811059) (lf 1044946173620207628) (lf 811059) (lf 811059)) (lf 6711361547)) (node (node (lf 774711505958748292) (lf 1117009263874179130) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6375989319) (lf 1130525563267301412) (lf 6375989319) (lf 6375989319)) (node (lf 3244303) (lf 1044926383350136858) (lf 3244303) (lf 3244303)) (lf 1080990361923141643))) (node (node (node (lf 2751537157) (lf 7527082322370501181480) (lf 2751537157) (lf 2751537157)) (node (lf 4228243499) (lf 119853479051350) (lf 4228243499) (lf 4228243499)) (node (lf 9224362949183415074970) (lf 1103503968992739416) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3318163) (lf 8191237165519779430438) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 8486313016404165951532) (lf 12013723795) (lf 12013723795)) (node (lf 532525) (lf 1130534357481406472) (lf 532525) (lf 532525)) (node (lf 132506789404841) (lf 8191264170624869285896) (lf 132506789404841) (lf 132506789404841)) (node (lf 954855489039663144) (lf 1044953874094030918) (lf 954855489039663144) (lf 954855489039663144))) (node (node (lf 4228128799) (lf 954862083760619572) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177349128326) (lf 137999044313114) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9224480056518695862450) (lf 7453277320681902964756) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1035933476472012864)) (node (node (lf 3288670247) (lf 136347495727162) (lf 3288670247) (lf 3288670247)) (node (lf 16175079629) (lf 1130525563401519142) (lf 16175079629) (lf 16175079629)) (node (lf 3277083) (lf 909818389160312864) (lf 3277083) (lf 3277083)) (lf 7084324429206577840156)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855247889082935050268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044931881915957384) (lf 1035933474257289280) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1531270608053633044) (lf 1130512369932877872) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260715) (lf 130857453862944) (lf 3260715) (lf 3260715))) (node (node (lf 95118293049477) (lf 8043645199630836695080) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607913) (lf 1035947768177016922) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376087631) (lf 7305586267904576503816) (lf 6376087631) (lf 6376087631)) (node (lf 3441003) (lf 7453367404769078444074) (lf 3441003) (lf 3441003))) (node (node (lf 1237015) (lf 9150449846254446313516) (lf 1237015) (lf 1237015)) (node (lf 35738356162593) (lf 1103500665357533196) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129856929839) (lf 855760899175350284) (lf 62129856929839) (lf 62129856929839)) (lf 94567328989228)) (node (node (lf 10625756967207516225552) (lf 9150593965840568942644) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 99740291233317385855918090) (lf 138000520839200) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449862207) (lf 7453250300183650320406) (lf 7449862207) (lf 7449862207)) (lf 119852807929867))) (node (node (node (lf 1089541) (lf 864776897073512476) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 1080969471202197568) (lf 26941055131685) (lf 26941055131685)) (node (lf 12617996333166656798742) (lf 134705745215550) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3260743) (lf 7969876235535350530084) (lf 3260743) (lf 3260743))) (node (node (lf 1302673) (lf 981877083784003624) (lf 1302673) (lf 1302673)) (node (lf 99517816152213) (lf 1103464381204840456) (lf 99517816152213) (lf 99517816152213)) (node (lf 6913040483) (lf 1044925282630533128) (lf 6913040483) (lf 6913040483)) (node (lf 3408249) (lf 7969885249331675054128) (lf 3408249) (lf 3408249))) (node (node (lf 50031738707987) (lf 918833285130829876) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235326147) (lf 1103500665894404116) (lf 15235326147) (lf 15235326147)) (node (lf 202317723713584) (lf 7453277316283856453644) (lf 202317723713584) (lf 202317723713584)) (lf 1080962874132037643)) (node (node (lf 55528894308389) (lf 1035933474257109050) (lf 55528894308389) (lf 55528894308389)) (node (lf 14832738501) (lf 1103478676735262756) (lf 14832738501) (lf 14832738501)) (node (lf 3178761) (lf 1044946174291296278) (lf 3178761) (lf 3178761)) (lf 1035951068658057312))) (node (node (node (lf 11074183301) (lf 8855473069064303984668) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 1117009263874195540) (lf 130304007577741) (lf 130304007577741)) (node (lf 136354476007636) (lf 1130522267014070342) (lf 136354476007636) (lf 136354476007636)) (node (lf 3473749) (lf 1044931881713664038) (lf 3473749) (lf 3473749))) (node (node (lf 11879456909) (lf 1035920280386322472) (lf 11879456909) (lf 11879456909)) (node (lf 991297) (lf 1130511267736879112) (lf 991297) (lf 991297)) (node (lf 1612345298024710182) (lf 7453277314084833198088) (lf 1612345298024710182) (lf 1612345298024710182)) (node (lf 810733703893778460) (lf 1044953873557159998) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 18143888187405) (lf 8486367063997741006900) (lf 18143888187405) (lf 18143888187405)) (node (lf 112163408068740) (lf 1130507970141470742) (lf 112163408068740) (lf 112163408068740)) (node (lf 2007267) (lf 7010456383720266088468) (lf 2007267) (lf 2007267)) (lf 7114014727)) (node (node (lf 2751782947) (lf 126450683002938) (lf 2751782947) (lf 2751782947)) (node (lf 1695943) (lf 1130496976098770982) (lf 1695943) (lf 1695943)) (node (lf 3178773) (lf 7969849208440028119066) (lf 3178773) (lf 3178773)) (lf 6641584557038233780252))) (node (node (node (lf 11342585993) (lf 8264952085320225423400) (lf 11342585993) (lf 11342585993)) (node (lf 7449600047) (lf 1117012562409111638) (lf 7449600047) (lf 7449600047)) (node (lf 14832853197) (lf 138004280361054) (lf 14832853197) (lf 14832853197)) (node (lf 3440993) (lf 1044943976341749798) (lf 3440993) (lf 3440993))) (node (node (lf 46732801187861) (lf 864785690750566444) (lf 46732801187861) (lf 46732801187861)) (node (lf 368669) (lf 134699569905676) (lf 368669) (lf 368669)) (node (lf 131957033582760) (lf 1044957168468213768) (lf 131957033582760) (lf 131957033582760)) (node (lf 1035920282332479528) (lf 1044957173836922968) (lf 1035920282332479528) (lf 1035920282332479528))) (node (node (lf 6375596059) (lf 9150539922645040398388) (lf 6375596059) (lf 6375596059)) (node (lf 5973270597) (lf 1130500273828397082) (lf 5973270597) (lf 5973270597)) (node (lf 16712130791) (lf 855766396733489174) (lf 16712130791) (lf 16712130791)) (lf 105562445267008)) (node (node (lf 26940786647049) (lf 131948912394298) (lf 26940786647049) (lf 26940786647049)) (node (lf 131956429406412) (lf 1130534359494672422) (lf 131956429406412) (lf 131956429406412)) (node (lf 3244321) (lf 891809487940616224) (lf 3244321) (lf 3244321)) (lf 8264916049926136627228)))) (node (node (node (node (lf 1335429) (lf 954848888547131420) (lf 1335429) (lf 1335429)) (node (lf 58827026571307) (lf 8265123235300205346880) (lf 58827026571307) (lf 58827026571307)) (node (lf 9003002018649834406084) (lf 1130525564072607792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244337) (lf 7305658340891777351716) (lf 3244337) (lf 3244337))) (node (node (lf 7526974222789667537028) (lf 864783494545932328) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1080961228892078224) (lf 1117015860944076896) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1008928926708908190) (lf 8781325793804024987656) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375473) (lf 8781559999676346351658) (lf 3375473) (lf 3375473))) (node (node (lf 14563860629) (lf 9150539918246993887276) (lf 14563860629) (lf 14563860629)) (node (lf 12953567408) (lf 1130534357749841932) (lf 12953567408) (lf 12953567408)) (node (lf 61030076833871) (lf 7231862344203410636812) (lf 61030076833871) (lf 61030076833871)) (lf 864790093561856052)) (node (node (lf 2885984291) (lf 1116991671688265780) (lf 2885984291) (lf 2885984291)) (node (lf 981897982156300426) (lf 134703462531104) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3162371) (lf 7231979443291280621590) (lf 3162371) (lf 3162371)) (lf 126450683002891))) (node (node (node (lf 4630585349) (lf 8265096193911231774748) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 9150620994035402981440) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882133) (lf 1130512371275055172) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162443) (lf 1044943976207532068) (lf 3162443) (lf 3162443))) (node (node (lf 1302663) (lf 92366090977320) (lf 1302663) (lf 1302663)) (node (lf 134152566636692) (lf 137997836353544) (lf 134152566636692) (lf 134152566636692)) (node (lf 7181492323) (lf 7231871349203642138632) (lf 7181492323) (lf 7181492323)) (node (lf 3506553) (lf 1044957171152568368) (lf 3506553) (lf 3506553))) (node (node (lf 85232590957989897410068490) (lf 1008905279020417076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 1130534358286712852) (lf 15235375299) (lf 15235375299)) (node (lf 16175194345) (lf 7305793435686459179020) (lf 16175194345) (lf 16175194345)) (lf 105562176487482)) (node (node (lf 88255274414891845003001860) (lf 981896874993221690) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15906480269) (lf 1103489671851704356) (lf 15906480269) (lf 15906480269)) (node (lf 3293449) (lf 855768595756744730) (lf 3293449) (lf 3293449)) (lf 1117015861950873696))) (node (node (node (lf 188423) (lf 7084324435803647606824) (lf 188423) (lf 188423)) (node (lf 1062946280693907596) (lf 1008922871877861460) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1558297154224275482) (lf 138004280164422) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424599) (lf 7453340380972290916390) (lf 3424599) (lf 3424599))) (node (node (lf 1450129) (lf 810742494819418156) (lf 1450129) (lf 1450129)) (node (lf 4228341787) (lf 1130514566271811592) (lf 4228341787) (lf 4228341787)) (node (lf 131407143297191) (lf 7231979435594699227144) (lf 131407143297191) (lf 131407143297191)) (node (lf 864776899422322716) (lf 1044943978355015748) (lf 864776899422322716) (lf 864776899422322716))) (node (node (lf 86321998758028) (lf 7822338320538517733428) (lf 86321998758028) (lf 86321998758028)) (node (lf 1630279) (lf 1130512368188047382) (lf 1630279) (lf 1630279)) (node (lf 2023651) (lf 909808493555613716) (lf 2023651) (lf 2023651)) (lf 136348502523962)) (node (node (lf 92370185240710) (lf 1080983764853276730) (lf 92370185240710) (lf 92370185240710)) (node (lf 14966972619) (lf 1130507971215212582) (lf 14966972619) (lf 14966972619)) (node (lf 3162391) (lf 8191264180520473935898) (lf 3162391) (lf 3162391)) (lf 756690505076899868))) (node (node (node (lf 221195) (lf 8855247895680004816936) (lf 221195) (lf 221195)) (node (lf 62126769446957) (lf 1080987063388209238) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101304989) (lf 138004683096174) (lf 15101304989) (lf 15101304989)) (node (lf 3391845) (lf 1044946175365038118) (lf 3391845) (lf 3391845))) (node (node (lf 12147925139) (lf 1008900880973905964) (lf 12147925139) (lf 12147925139)) (node (lf 4362592303) (lf 1103473177566429196) (lf 4362592303) (lf 4362592303)) (node (lf 61030076604459) (lf 7969660049559096819724) (lf 61030076604459) (lf 61030076604459)) (lf 810742494416699403)) (node (node (lf 10671579287) (lf 1035926877187522612) (lf 10671579287) (lf 10671579287)) (node (lf 180325813108804) (lf 1130512368456482842) (lf 180325813108804) (lf 180325813108804)) (node (lf 1121531563521933528) (lf 7010501420816051503126) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 1116998268757737483)) (node (node (lf 92919941079177) (lf 9150503900445091135552) (lf 92919941079177) (lf 92919941079177)) (node (lf 131956429406352) (lf 1103490771766001706) (lf 131956429406352) (lf 131956429406352)) (node (lf 3195173) (lf 891817184522125344) (lf 3195173) (lf 3195173)) (lf 8855211860285916020764)))) (node (node (node (node (lf 1597575) (lf 85768618328092) (lf 1597575) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 8855419045659984740416) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 52232775721043) (lf 1130534360165761072) (lf 52232775721043) (lf 52232775721043)) (node (lf 3424567) (lf 7453250307880231714852) (lf 3424567) (lf 3424567))) (node (node (lf 253969) (lf 918826689671823400) (lf 253969) (lf 253969)) (node (lf 434227) (lf 1080990361923141732) (lf 434227) (lf 434227)) (node (lf 122610177917086) (lf 1044919785072312328) (lf 122610177917086) (lf 122610177917086)) (node (lf 3482023) (lf 7969849220534656024624) (lf 3482023) (lf 3482023))) (node (node (lf 14496743572) (lf 94565114232876) (lf 14496743572) (lf 14496743572)) (node (lf 1581232) (lf 1130493676355878932) (lf 1581232) (lf 1581232)) (node (lf 131957436235982) (lf 7453232280287582666764) (lf 131957436235982) (lf 131957436235982)) (lf 98961818288139)) (node (node (lf 11476983971) (lf 1080962874132480052) (lf 11476983971) (lf 11476983971)) (node (lf 182524098199620) (lf 134704670638112) (lf 182524098199620) (lf 182524098199620)) (node (lf 3227907) (lf 8191210135125922136086) (lf 3227907) (lf 3227907)) (lf 1035947770123173978))) (node (node (node (lf 4630814725) (lf 1035913683047989276) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 8486457149184428113996) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510288981) (lf 1103503967650562116) (lf 6510288981) (lf 6510288981)) (node (lf 3375437) (lf 7305676356389798494246) (lf 3375437) (lf 3375437))) (node (node (lf 1187857) (lf 981877084857778216) (lf 1187857) (lf 1187857)) (node (lf 516119) (lf 1130494775062216712) (lf 516119) (lf 516119)) (node (lf 195719848542244) (lf 8191102041038283653128) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359103) (lf 1044942878440718398) (lf 3359103) (lf 3359103))) (node (node (lf 981871590655615114) (lf 1080962874132086836) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55531042021443) (lf 1103472078725873686) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175177905) (lf 7453376395475658784780) (lf 16175177905) (lf 16175177905)) (lf 5771837451)) (node (node (lf 99517145063557) (lf 1008922871206674490) (lf 99517145063557) (lf 99517145063557)) (node (lf 1695823) (lf 1103492970386636836) (lf 1695823) (lf 1695823)) (node (lf 3260685) (lf 7231871359099246788634) (lf 3260685) (lf 3260685)) (lf 131948912345099))) (node (node (node (lf 1237127) (lf 8486276985408123666472) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 1035944469642133588) (lf 3288719399) (lf 3288719399)) (node (lf 122610245001371) (lf 1130525565817438282) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391835) (lf 8781505954281794551846) (lf 3391835) (lf 3391835))) (node (node (lf 1812127763) (lf 810742496698466348) (lf 1812127763) (lf 1812127763)) (node (lf 483381) (lf 1130525561388253192) (lf 483381) (lf 483381)) (node (lf 9076843046387410583718) (lf 1044939576281907208) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1035913683047514123) (lf 1044957172494745668) (lf 1035913683047514123) (lf 1035913683047514123))) (node (node (lf 120956816359564) (lf 9150503893848021368884) (lf 120956816359564) (lf 120956816359564)) (node (lf 56630687948871) (lf 1130525562327777302) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056403) (lf 7305658332095684329492) (lf 2056403) (lf 2056403)) (lf 105558888153099)) (node (node (lf 1384489) (lf 123152416636986) (lf 1384489) (lf 1384489)) (node (lf 16040845519) (lf 1130512369261789222) (lf 16040845519) (lf 16040845519)) (node (lf 3326231) (lf 909817289648668704) (lf 3326231) (lf 3326231)) (lf 756690506419077148))) (node (node (node (lf 1269899) (lf 981877083783774248) (lf 1269899) (lf 1269899)) (node (lf 91882494649641645491191824) (lf 131948912394326) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1826911) (lf 1044912088490803208) (lf 1826911) (lf 1826911)) (node (lf 3359079) (lf 1044957170481479718) (lf 3359079) (lf 3359079))) (node (node (lf 12147990677) (lf 1080958476085575724) (lf 12147990677) (lf 12147990677)) (node (lf 1573055) (lf 1130500272888872972) (lf 1573055) (lf 1573055)) (node (lf 16175177933) (lf 1044917586317459468) (lf 16175177933) (lf 16175177933)) (lf 94567328596012)) (node (node (lf 14966579351) (lf 8265123228703135580212) (lf 14966579351) (lf 14966579351)) (node (lf 50033081294923) (lf 138004279803930) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905574121688) (lf 6494001593950499291158) (lf 136905574121688) (lf 136905574121688)) (lf 1117004867103031372)) (node (node (lf 128104447402121) (lf 954868680830386240) (lf 128104447402121) (lf 128104447402121)) (node (lf 6107619411) (lf 1130525563669954602) (lf 6107619411) (lf 6107619411)) (node (lf 3211559) (lf 909834881834975264) (lf 3211559) (lf 3211559)) (lf 7527082315773431414812))))) (node (node (node (node (node (lf 286739) (lf 810733701544968220) (lf 286739) (lf 286739)) (node (lf 792726454291169416) (lf 981890277923536960) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14698569875) (lf 1130507971886301232) (lf 14698569875) (lf 14698569875)) (node (lf 3162411) (lf 1071967769371164704) (lf 3162411) (lf 3162411))) (node (node (lf 80999653353768227677749252) (lf 1116985074618155048) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132504104607917) (lf 8855446081551400173658) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510338135) (lf 6124994647185017716744) (lf 6510338135) (lf 6510338135)) (node (lf 3539303) (lf 7453340383171314171946) (lf 3539303) (lf 3539303))) (node (node (lf 99516339626117) (lf 8486367059599694495788) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362592305) (lf 1103490769752735756) (lf 4362592305) (lf 4362592305)) (node (lf 62129856929895) (lf 8191048000041778364428) (lf 62129856929895) (lf 62129856929895)) (lf 1035922481355735084)) (node (node (lf 10625756950164884652048) (lf 8486511179185817124916) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829979607107) (lf 137999849668640) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007261) (lf 8191102048734865047574) (lf 2007261) (lf 2007261)) (lf 1035944471588290644))) (node (node (node (lf 1597587) (lf 864776896133988380) (lf 1597587) (lf 1597587)) (node (lf 94569476931722) (lf 9150593972437638709312) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232641372183) (lf 1130514569895690302) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162439) (lf 7969849213937586257956) (lf 3162439) (lf 3162439))) (node (node (lf 81605370723245044590002182) (lf 8486457129393218813992) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 434213) (lf 1117024657037197418) (lf 434213) (lf 434213)) (node (lf 15101321433) (lf 6125057697579801018376) (lf 15101321433) (lf 15101321433)) (node (lf 3506547) (lf 7969876242132420296752) (lf 3506547) (lf 3506547))) (node (node (lf 32437539397651) (lf 1116987273641754668) (lf 32437539397651) (lf 32437539397651)) (node (lf 13356277955) (lf 1103490770289606676) (lf 13356277955) (lf 13356277955)) (node (lf 16040902862) (lf 7453250294686092181516) (lf 16040902862) (lf 16040902862)) (lf 98965107064884)) (node (node (lf 1351717) (lf 981890277923356730) (lf 1351717) (lf 1351717)) (node (lf 15906480331) (lf 1103473179177041956) (lf 15906480331) (lf 15906480331)) (node (lf 3318163) (lf 8191246163922941165590) (lf 3318163) (lf 3318163)) (lf 1117012562409111563))) (node (node (node (lf 10000375941) (lf 1008892085552283676) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 1008922871206690900) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101272277) (lf 1130534361507938372) (lf 15101272277) (lf 15101272277)) (node (lf 3375445) (lf 7453277330577507614758) (lf 3375445) (lf 3375445))) (node (node (lf 3288473609) (lf 9150593959243499175976) (lf 3288473609) (lf 3288473609)) (node (lf 434217) (lf 1103486371437723656) (lf 434217) (lf 434217)) (node (lf 61029808136231) (lf 1044928581165465608) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506559) (lf 7969903271426765963326) (lf 3506559) (lf 3506559))) (node (node (lf 18143888236557) (lf 8043645206227906461748) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 1103478675795738646) (lf 55531042086981) (lf 55531042086981)) (node (lf 203416228479026) (lf 8781559983183671934988) (lf 203416228479026) (lf 203416228479026)) (lf 126452897726522)) (node (node (lf 810740302977712260) (lf 119852807929914) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7449731143) (lf 134705745002532) (lf 7449731143) (lf 7449731143)) (node (lf 3260687) (lf 7453250302382673575962) (lf 3260687) (lf 3260687)) (lf 1117019159478976523))) (node (node (node (lf 2751602697) (lf 7822230227550390878248) (lf 2751602697) (lf 2751602697)) (node (lf 7449468971) (lf 1035947767908483158) (lf 7449468971) (lf 7449468971)) (node (lf 9224371956382669815962) (lf 134705745428568) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3342687) (lf 1044942876830105638) (lf 3342687) (lf 3342687))) (node (node (lf 14161207443) (lf 810742498040643628) (lf 14161207443) (lf 14161207443)) (node (lf 532509) (lf 1130484879725854732) (lf 532509) (lf 532509)) (node (lf 136904835915945) (lf 1044946173351772168) (lf 136904835915945) (lf 136904835915945)) (node (lf 92368037134376) (lf 8781623065464292442182) (lf 92368037134376) (lf 92368037134376))) (node (node (lf 6375612447) (lf 8486457135990288580660) (lf 6375612447) (lf 6375612447)) (node (lf 126457193447558) (lf 1130493676758532122) (lf 126457193447558) (lf 126457193447558)) (node (lf 2040053) (lf 7453340371076686266388) (lf 2040053) (lf 2040053)) (lf 1035933474257109003)) (node (node (lf 26940786663433) (lf 126450951569466) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101173905) (lf 134705745018918) (lf 15101173905) (lf 15101173905)) (node (lf 3293467) (lf 972868784883023904) (lf 3293467) (lf 3293467)) (lf 7822194192156302082076)))) (node (node (node (node (lf 1106053) (lf 9150395794262824747036) (lf 1106053) (lf 1106053)) (node (lf 1044931881915941000) (lf 105560230510656) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1531272257522401300) (lf 1130514568956166192) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3309867) (lf 6494001601647080685604) (lf 3309867) (lf 3309867))) (node (node (lf 112710479093893) (lf 8265006128515753967656) (lf 112710479093893) (lf 112710479093893)) (node (lf 132504104607889) (lf 8855473103149164445786) (lf 132504104607889) (lf 132504104607889)) (node (lf 105784551419033653416149022) (lf 7453160220494521352200) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506539) (lf 1044942877098541098) (lf 3506539) (lf 3506539))) (node (node (lf 10256777031044682629126) (lf 954857684774584364) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 532513) (lf 1130525561656688652) (lf 532513) (lf 532513)) (node (lf 7584211047) (lf 909804095509102604) (lf 7584211047) (lf 7584211047)) (lf 98965106671668)) (node (node (lf 10625756967207516209168) (lf 1035926877187637300) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 99740291233317385788735498) (lf 138001460477984) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 25636487262) (lf 7010555464011580047382) (lf 25636487262) (lf 25636487262)) (lf 123154362794070))) (node (node (node (lf 872488965) (lf 8486367050803601473564) (lf 872488965) (lf 872488965)) (node (lf 3288703019) (lf 1116998268758032448) (lf 3288703019) (lf 3288703019)) (node (lf 1777753) (lf 138004280098878) (lf 1777753) (lf 1777753)) (node (lf 3408201) (lf 1044942876695887908) (lf 3408201) (lf 3408201))) (node (node (lf 1695889) (lf 1008898681950879784) (lf 1695889) (lf 1695889)) (node (lf 134152566751396) (lf 1130485978969063432) (lf 134152566751396) (lf 134152566751396)) (node (lf 7181475939) (lf 6272640657369000624136) (lf 7181475939) (lf 7181475939)) (node (lf 3424633) (lf 1044943977012838448) (lf 3424633) (lf 3424633))) (node (node (lf 85231410240267290920763402) (lf 954862082686664756) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624729795) (lf 1130525562193559572) (lf 13624729795) (lf 13624729795)) (node (lf 202317723713584) (lf 7231979437793722482700) (lf 202317723713584) (lf 202317723713584)) (lf 1116991671687872523)) (node (node (lf 55528894341157) (lf 105560230330426) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906480325) (lf 1130500274499485732) (lf 15906480325) (lf 15906480325)) (node (lf 3211529) (lf 8781559988681230073878) (lf 3211529) (lf 3211529)) (lf 1035951066443415563))) (node (node (node (lf 13221666949) (lf 1080949679992946716) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 981901273710936148) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794139) (lf 1103503967784779846) (lf 1794139) (lf 1794139)) (node (lf 3490133) (lf 8781442903887011250214) (lf 3490133) (lf 3490133))) (node (node (lf 1187981) (lf 8855473075661373751336) (lf 1187981) (lf 1187981)) (node (lf 991273) (lf 1103490769484300296) (lf 991273) (lf 991273)) (node (lf 131407277777095) (lf 7969786148149640167432) (lf 131407277777095) (lf 131407277777095)) (node (lf 810733698323546123) (lf 8781623061066245931070) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 86322065875085) (lf 864790091615698996) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561454579844) (lf 1103489670912180246) (lf 116561454579844) (lf 116561454579844)) (node (lf 2007251) (lf 7453178241490100633620) (lf 2007251) (lf 2007251)) (lf 7114014731)) (node (node (lf 3154452519) (lf 131948912230458) (lf 3154452519) (lf 3154452519)) (node (lf 1827023) (lf 1103478676869480486) (lf 1827023) (lf 1827023)) (node (lf 3195157) (lf 7453367395972985421850) (lf 3195157) (lf 3195157)) (lf 756690503197851676))) (node (node (node (lf 756683911430455428) (lf 810740298614734888) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1450033) (lf 123152013983830) (lf 1450033) (lf 1450033)) (node (lf 14832853149) (lf 1103512765488545886) (lf 14832853149) (lf 14832853149)) (node (lf 3490145) (lf 8781541983078813581350) (lf 3490145) (lf 3490145))) (node (node (lf 10182836931262867980292) (lf 954857684640153644) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564735) (lf 137998104789004) (lf 1564735) (lf 1564735)) (node (lf 136355080093864) (lf 1071984263790706696) (lf 136355080093864) (lf 136355080093864)) (lf 92368037298216)) (node (node (lf 4228112407) (lf 981883680853770292) (lf 4228112407) (lf 4228112407)) (node (lf 4765294601) (lf 1130507970409906202) (lf 4765294601) (lf 4765294601)) (node (lf 2039929) (lf 909809593067241494) (lf 2039929) (lf 2039929)) (lf 1080969472745799744)) (node (node (lf 2751766537) (lf 136347495776314) (lf 2751766537) (lf 2751766537)) (node (lf 123159128408208) (lf 1130500274902138922) (lf 123159128408208) (lf 123159128408208)) (node (lf 3277089) (lf 909823886718533664) (lf 3277089) (lf 3277089)) (lf 774704904525938716)))) (node (node (node (node (lf 1597573) (lf 85767678803996) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 981890278594658368) (lf 58827831877675) (lf 58827831877675)) (node (lf 9003002018649834406036) (lf 134705745100848) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260721) (lf 7453232293481722200100) (lf 3260721) (lf 3260721))) (node (node (lf 7527046280383705464964) (lf 8855301938875533361192) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080969475564863632) (lf 1035951066711900256) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123160269373598) (lf 693629111553441800) (lf 123160269373598) (lf 123160269373598)) (node (lf 3408241) (lf 7231979457584931782704) (lf 3408241) (lf 3408241))) (node (node (lf 14563860617) (lf 981879282807259180) (lf 14563860617) (lf 14563860617)) (node (lf 12953567408) (lf 1130485979774369812) (lf 12953567408) (lf 12953567408)) (node (lf 7449960527) (lf 7453223273088327909388) (lf 7449960527) (lf 7449960527)) (lf 864790088797028363)) (node (node (lf 2886000675) (lf 1035926877456089140) (lf 2886000675) (lf 2886000675)) (node (lf 981896882577490058) (lf 138001997414432) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3187075) (lf 7305766419586253045782) (lf 3187075) (lf 3187075)) (lf 131950455947350))) (node (node (node (lf 1409392645) (lf 8486457122796149047324) (lf 1409392645) (lf 1409392645)) (node (lf 3020251149) (lf 1080969471202246720) (lf 3020251149) (lf 3020251149)) (node (lf 6510288983) (lf 1103492972534120516) (lf 6510288983) (lf 6510288983)) (node (lf 3195211) (lf 1044946175230820388) (lf 3195211) (lf 3195211))) (node (node (lf 1695879) (lf 1116985074618384424) (lf 1695879) (lf 1695879)) (node (lf 516147) (lf 1103472077786349576) (lf 516147) (lf 516147)) (node (lf 15504007363) (lf 7305658325498614562824) (lf 15504007363) (lf 15504007363)) (node (lf 3187075) (lf 7305793463174249873470) (lf 3187075) (lf 3187075))) (node (node (lf 120407194837147) (lf 98962757861428) (lf 120407194837147) (lf 120407194837147)) (node (lf 8338874188302428700867) (lf 1130488178931875862) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132507192074417) (lf 7453367388276404027404) (lf 132507192074417) (lf 132507192074417)) (lf 105557411708939)) (node (node (lf 99517145063587) (lf 1035940071326974010) (lf 99517145063587) (lf 99517145063587)) (node (lf 121509793800333) (lf 1130511269615927332) (lf 121509793800333) (lf 121509793800333)) (node (lf 3178765) (lf 909811792090497050) (lf 3178765) (lf 3178765)) (lf 1117015860944044043))) (node (node (node (lf 319495) (lf 7822194198753371848744) (lf 319495) (lf 319495)) (node (lf 1062944631225090188) (lf 8855446078252865290324) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1558297154224209946) (lf 1103512763877933126) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3473751) (lf 7969849215037097885734) (lf 3473751) (lf 3473751))) (node (node (lf 1204243) (lf 7084360466799689891884) (lf 1204243) (lf 1204243)) (node (lf 3959775259) (lf 1103500665089097736) (lf 3959775259) (lf 3959775259)) (node (lf 9076870068535266394310) (lf 7305766411889671651336) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 864776894657298443) (lf 1044946177378304068) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 120956816408724) (lf 8043699249423435006004) (lf 120956816408724) (lf 120956816408724)) (node (lf 6912794691) (lf 1103492969447112726) (lf 6912794691) (lf 6912794691)) (node (lf 2023635) (lf 972858889278324756) (lf 2023635) (lf 2023635)) (lf 136347495383051)) (node (node (lf 1035920284480454790) (lf 1117012562409111610) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16040714443) (lf 1103489671985922086) (lf 16040714443) (lf 16040714443)) (node (lf 3211543) (lf 1044946174559731738) (lf 3211543) (lf 3211543)) (lf 8043537106642709839900))) (node (node (node (lf 352267) (lf 9150395800859894513704) (lf 352267) (lf 352267)) (node (lf 62125695639569) (lf 1117015860944044118) (lf 62125695639569) (lf 62125695639569)) (node (lf 14832804045) (lf 5534653800828964536328) (lf 14832804045) (lf 14832804045)) (node (lf 3424613) (lf 8781559997477323096102) (lf 3424613) (lf 3424613))) (node (node (lf 14295408787) (lf 94564711350316) (lf 14295408787) (lf 14295408787)) (node (lf 532543) (lf 1130494775330652172) (lf 532543) (lf 532543)) (node (lf 1630363545429098538) (lf 675616912067182604) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 810742500255236140)) (node (node (lf 12819095707) (lf 98963160743988) (lf 12819095707) (lf 12819095707)) (node (lf 1477229060987322376) (lf 1103492969715548186) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 136905708437736) (lf 7231862349700968775702) (lf 136905708437736) (lf 136905708437736)) (lf 112156897542155)) (node (node (lf 128104447402149) (lf 954868679890862144) (lf 128104447402149) (lf 128104447402149)) (node (lf 131956429389968) (lf 1130512369530224682) (lf 131956429389968) (lf 131956429389968)) (node (lf 3227941) (lf 909831583300042784) (lf 3227941) (lf 3227941)) (lf 9150359765465805717532)))) (node (node (node (node (lf 1204363) (lf 1035913683047759900) (lf 1204363) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 9150566950839874437184) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48934106587159) (lf 1103489673596534846) (lf 48934106587159) (lf 48934106587159)) (node (lf 3522871) (lf 7453277329477995986980) (lf 3522871) (lf 3522871))) (node (node (lf 385041) (lf 954855485751328808) (lf 385041) (lf 385041)) (node (lf 483379) (lf 131948912394340) (lf 483379) (lf 483379)) (node (lf 1843297) (lf 747672307484590088) (lf 1843297) (lf 1843297)) (node (lf 3506545) (lf 1044939578966261808) (lf 3506545) (lf 3506545))) (node (node (lf 118757323341960) (lf 1116987273641639980) (lf 118757323341960) (lf 118757323341960)) (node (lf 1597507) (lf 1130494775867523092) (lf 1597507) (lf 1597507)) (node (lf 16108085478) (lf 7969741114352389636108) (lf 16108085478) (lf 16108085478)) (lf 1008905281637974068)) (node (node (lf 12013854883) (lf 1116991671688314932) (lf 12013854883) (lf 12013854883)) (node (lf 1495237412451287052) (lf 138003608223776) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3252619) (lf 1044939577221431318) (lf 3252619) (lf 3252619)) (lf 1035947767908483083))) (node (node (node (lf 9463472261) (lf 1080949679992782876) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 8855392030659290234956) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769429) (lf 1130525565414785092) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391821) (lf 7453250308979743342630) (lf 3391821) (lf 3391821))) (node (node (lf 1140957193) (lf 8855419032465845207080) (lf 1140957193) (lf 1140957193)) (node (lf 319511) (lf 1103475376321282056) (lf 319511) (lf 319511)) (node (lf 1603336999258325028) (lf 1044926382142177288) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3383707) (lf 8781532989073698357310) (lf 3383707) (lf 3383707))) (node (node (lf 981870491076804746) (lf 1116991671687921716) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5704884293) (lf 1130493676490096662) (lf 5704884293) (lf 5704884293)) (node (lf 16175145137) (lf 7969885229540465754124) (lf 16175145137) (lf 16175145137)) (lf 119855827861562)) (node (node (lf 99517413499013) (lf 116554944118842) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302214727) (lf 1130514568150859812) (lf 5302214727) (lf 5302214727)) (node (lf 3293453) (lf 7305658335394219212826) (lf 3293453) (lf 3293453)) (lf 136348770959460))) (node (node (node (lf 1368199) (lf 9150359772062875484200) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 9150621005030519259220) (lf 4228259887) (lf 4228259887)) (node (lf 9224371956933029675210) (lf 134705745313866) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440987) (lf 7305793449980110340134) (lf 3440987) (lf 3440987))) (node (node (lf 10134659219) (lf 8043591158634331406380) (lf 10134659219) (lf 10134659219)) (node (lf 483373) (lf 134705744773128) (lf 483373) (lf 483373)) (node (lf 9076870068535266164902) (lf 1044942874816839688) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1116978478823964700) (lf 1071984267817238596) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 1302559) (lf 954862082821095476) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 134705744887830) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056371) (lf 7453232284685629177876) (lf 2056371) (lf 2056371)) (lf 981890277923356683)) (node (node (lf 26940786663461) (lf 1080987063388209210) (lf 26940786663461) (lf 26940786663461)) (node (lf 15101190349) (lf 1103492970520854566) (lf 15101190349) (lf 15101190349)) (node (lf 3162395) (lf 127554354970656) (lf 3162395) (lf 3162395)) (lf 9150341751067296202780))) (node (node (node (lf 1400971) (lf 1008898681950650408) (lf 1400971) (lf 1400971)) (node (lf 91882494649641645491159056) (lf 136347495776342) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53332690034775) (lf 7453151213295266594824) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408231) (lf 8781650069469870669862) (lf 3408231) (lf 3408231))) (node (node (lf 14295474325) (lf 1116987273641410604) (lf 14295474325) (lf 14295474325)) (node (lf 12886466718) (lf 1103486371706159116) (lf 12886466718) (lf 12886466718)) (node (lf 16175177901) (lf 6272586616372495335436) (lf 16175177901) (lf 16175177901)) (lf 864785695515344940)) (node (node (lf 14966841503) (lf 981883681524891700) (lf 14966841503) (lf 14966841503)) (node (lf 50032947060803) (lf 1130534358689366042) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056411) (lf 7010510428015306260502) (lf 2056411) (lf 2056411)) (lf 116557292945492)) (node (node (lf 97318121808009) (lf 8486457142587358347328) (lf 97318121808009) (lf 97318121808009)) (node (lf 14698586323) (lf 134705745051690) (lf 14698586323) (lf 14698586323)) (node (lf 3227943) (lf 127556502716448) (lf 3227943) (lf 3227943)) (lf 7822230220953321111580))))) (node (node (node (node (node (lf 548883) (lf 8486313007608072929308) (lf 548883) (lf 548883)) (node (lf 1044931881915957412) (lf 1008911876090413120) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1531272257522516036) (lf 1103489672657010736) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195179) (lf 999917870841004064) (lf 3195179) (lf 3195179))) (node (node (lf 81000833945388945089052676) (lf 7822284270745919422504) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030833297) (lf 9150593986731289870426) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510338127) (lf 6493929528659879837704) (lf 6510338127) (lf 6510338127)) (node (lf 3359083) (lf 7969849217236121141290) (lf 3359083) (lf 3359083))) (node (node (lf 117110136348821) (lf 864785693569187884) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362592305) (lf 1130512367516958732) (lf 4362592305) (lf 4362592305)) (node (lf 7584211051) (lf 8781343810401557757964) (lf 7584211051) (lf 7584211051)) (lf 1035922479140667403)) (node (node (lf 10625756967207516225564) (lf 1008905279691817012) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 99739700883462732043010058) (lf 138000118136864) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941725) (lf 1044926383081701398) (lf 1941725) (lf 1941725)) (lf 1035944469373550603))) (node (node (node (lf 1597603) (lf 8043645193033766928412) (lf 1597603) (lf 1597603)) (node (lf 11476942986) (lf 1035933474257403968) (lf 11476942986) (lf 11476942986)) (node (lf 12617996333166656897094) (lf 1130522266477199422) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3211591) (lf 7305793448880598712356) (lf 3211591) (lf 3211591))) (node (node (lf 1187979) (lf 954855487093506088) (lf 1187979) (lf 1187979)) (node (lf 434197) (lf 1103458883646619656) (lf 434197) (lf 434197)) (node (lf 15101305049) (lf 6493992579054663139336) (lf 15101305049) (lf 15101305049)) (node (lf 3252619) (lf 1044942877501194288) (lf 3252619) (lf 3252619))) (node (node (lf 50029725442067) (lf 9150620983040286703660) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624713411) (lf 1130512368053829652) (lf 13624713411) (lf 13624713411)) (node (lf 1974385) (lf 8191120057635816423436) (lf 1974385) (lf 1974385)) (lf 98963160465419)) (node (node (lf 29140078370853) (lf 1008911876090232890) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980237) (lf 1130494776941264932) (lf 13758980237) (lf 13758980237)) (node (lf 3482023) (lf 1044943975268007958) (lf 3482023) (lf 3482023)) (lf 123154362826848))) (node (node (node (lf 11074117765) (lf 1035913683048103964) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 116554944135252) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711885013) (lf 1130514570432561222) (lf 16711885013) (lf 16711885013)) (node (lf 3391829) (lf 7969786164642314584102) (lf 3391829) (lf 3391829))) (node (node (lf 3288604689) (lf 1035920280117870632) (lf 3288604689) (lf 3288604689)) (node (lf 991285) (lf 1130507969201946632) (lf 991285) (lf 991285)) (node (lf 1612349146651181126) (lf 7231916385199915925512) (lf 1612349146651181126) (lf 1612349146651181126)) (node (lf 126452897726475) (lf 1044946176975650878) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 2214830107) (lf 8265006135112823734324) (lf 2214830107) (lf 2214830107)) (node (lf 116561924366530) (lf 1130500273559961622) (lf 116561924366530) (lf 116561924366530)) (node (lf 2023669) (lf 8191327223218675843084) (lf 2023669) (lf 2023669)) (lf 126450682773515)) (node (node (lf 810742502000967812) (lf 123151745466426) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7449862223) (lf 138004279885860) (lf 7449862223) (lf 7449862223)) (node (lf 3293455) (lf 7453277323980437848090) (lf 3293455) (lf 3293455)) (lf 131948912394251))) (node (node (node (lf 9740061023700435124228) (lf 810740297675210792) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228243495) (lf 119853881704534) (lf 4228243495) (lf 4228243495)) (node (lf 15101305051) (lf 1103512765085892696) (lf 15101305051) (lf 15101305051)) (node (lf 3375457) (lf 7969885243834116915238) (lf 3375457) (lf 3375457))) (node (node (lf 12013756563) (lf 8855247897879028072492) (lf 12013756563) (lf 12013756563)) (node (lf 434221) (lf 1130485979237498892) (lf 434221) (lf 434221)) (node (lf 136905372803241) (lf 8781559980984648679432) (lf 136905372803241) (lf 136905372803241)) (node (lf 1008898684568207400) (lf 1044957172628963398) (lf 1008898684568207400) (lf 1008898684568207400))) (node (node (lf 2080595991) (lf 954862084163272756) (lf 2080595991) (lf 2080595991)) (node (lf 126457663250566) (lf 1130494776270176282) (lf 126457663250566) (lf 126457663250566)) (node (lf 2007253) (lf 7453178242589612261398) (lf 2007253) (lf 2007253)) (lf 105560230330375)) (node (node (lf 2751782921) (lf 1080990361923141690) (lf 2751782921) (lf 2751782921)) (node (lf 16174915729) (lf 138004279902246) (lf 16174915729) (lf 16174915729)) (node (lf 3178785) (lf 127554489204768) (lf 3178785) (lf 3178785)) (lf 774704903586414620)))) (node (node (node (node (lf 1138821) (lf 864776894657544220) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1080969471202082880) (lf 1400875) (lf 1400875)) (node (lf 119311307415701) (lf 1103500667773452336) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178801) (lf 7010510435711887654948) (lf 3178801) (lf 3178801))) (node (node (lf 112711552966797) (lf 864783494143279144) (lf 112711552966797) (lf 112711552966797)) (node (lf 864788446778294416) (lf 1080983764853407834) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123710025195679) (lf 8191029983444245594120) (lf 123710025195679) (lf 123710025195679)) (node (lf 3285391) (lf 1044943976610185258) (lf 3285391) (lf 3285391))) (node (node (lf 86871553228934) (lf 8265096202707324796972) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362477601) (lf 134705744805900) (lf 4362477601) (lf 4362477601)) (node (lf 7584211023) (lf 972854491231813644) (lf 7584211023) (lf 7584211023)) (lf 98959939239947)) (node (node (lf 1335331) (lf 98963160858676) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 134703328296992) (lf 120410282221763) (lf 120410282221763)) (node (lf 25636487230) (lf 7453277321781414592534) (lf 25636487230) (lf 25636487230)) (lf 123151745466379))) (node (node (node (lf 1409359877) (lf 864776897476165660) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 1035933474525855808) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332287348821) (lf 1130534361105285182) (lf 53332287348821) (lf 53332287348821)) (node (lf 3457353) (lf 7453376408669798318116) (lf 3457353) (lf 3457353))) (node (node (lf 1302667) (lf 92365688324136) (lf 1302667) (lf 1302667)) (node (lf 134152566751380) (lf 1130488177992351752) (lf 134152566751380) (lf 134152566751380)) (node (lf 6778806339) (lf 6494001586253917896712) (lf 6778806339) (lf 6778806339)) (node (lf 3449251) (lf 1044946176036126768) (lf 3449251) (lf 3449251))) (node (node (lf 85232590831888008332066826) (lf 98961818337332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 134705744871444) (lf 14161600707) (lf 14161600707)) (node (lf 24696987696) (lf 7453340366678639755276) (lf 24696987696) (lf 24696987696)) (lf 1116991672963498036)) (node (node (lf 88253503491431971867082756) (lf 1080969471201902650) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758931085) (lf 1103486373316771876) (lf 13758931085) (lf 13758931085)) (node (lf 3227913) (lf 1044953870872805398) (lf 3227913) (lf 3227913)) (lf 123154362876000))) (node (node (node (lf 13221798021) (lf 6641602578033813061672) (lf 13221798021) (lf 13221798021)) (node (lf 792728653582860428) (lf 1008922871475208276) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232909840411) (lf 1130525565549002822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359063) (lf 7231979452087373643814) (lf 3359063) (lf 3359063))) (node (node (lf 11879456905) (lf 9150620980841263448104) (lf 11879456905) (lf 11879456905)) (node (lf 4362510377) (lf 1130512367248523272) (lf 4362510377) (lf 4362510377)) (node (lf 131407277777063) (lf 1044931879700398088) (lf 131407277777063) (lf 131407277777063)) (node (lf 810733704162213916) (lf 1071984267414585406) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 121506572230797) (lf 8855301945472603127860) (lf 121506572230797) (lf 121506572230797)) (node (lf 954875284410613892) (lf 1130511268676403222) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2007219) (lf 7969687075554907602964) (lf 2007219) (lf 2007219)) (lf 9329000506)) (node (node (lf 6912548903) (lf 1035947767908483130) (lf 6912548903) (lf 6912548903)) (node (lf 1958095) (lf 1130500274633703462) (lf 1958095) (lf 1958095)) (node (lf 3227925) (lf 1044942876024799258) (lf 3227925) (lf 3227925)) (lf 7084306414808068325404))) (node (node (node (lf 1138699) (lf 8486313014205142695976) (lf 1138699) (lf 1138699)) (node (lf 62125695688745) (lf 1035951066443415638) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101305045) (lf 1130534363252768862) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 7969903258232626429990) (lf 3514795) (lf 3514795))) (node (node (lf 10182981059645083369476) (lf 94563771826220) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362592315) (lf 1103472078054785036) (lf 4362592315) (lf 4362592315)) (node (lf 1117024664621465768) (lf 7010429357724455305228) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 1080956278606266408)) (node (node (lf 6375596055) (lf 1008905279020646452) (lf 6375596055) (lf 6375596055)) (node (lf 5973270537) (lf 1103489671180615706) (lf 5973270537) (lf 5973270537)) (node (lf 25233924184) (lf 999881586956828694) (lf 25233924184) (lf 25233924184)) (lf 1080969471201902603)) (node (node (lf 3288670217) (lf 7822338327135587500096) (lf 3288670217) (lf 3288670217)) (node (lf 131955221430416) (lf 1130507971483648042) (lf 131955221430416) (lf 131955221430416)) (node (lf 3293473) (lf 972874282441244704) (lf 3293473) (lf 3293473)) (lf 8486276978811053899804)))) (node (node (node (node (lf 1204359) (lf 981870486714007580) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 8486484164185122619456) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9003002017000365523092) (lf 138004279984176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3309873) (lf 7969741127546529169444) (lf 3309873) (lf 3309873))) (node (node (lf 7527046286980976582794) (lf 9150449844055423057960) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1080969475564830864) (lf 1080987063388291168) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1008928926708908190) (lf 6125012661583527231496) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3441009) (lf 7305766433879904206896) (lf 3441009) (lf 3441009))) (node (node (lf 14563844233) (lf 94564711579692) (lf 14563844233) (lf 14563844233)) (node (lf 1581246) (lf 1130488178797658132) (lf 1581246) (lf 1581246)) (node (lf 7449960495) (lf 1044925282898968588) (lf 7449960495) (lf 7449960495)) (lf 918833285130780683)) (node (node (lf 11208532131) (lf 8855473082258443518004) (lf 11208532131) (lf 11208532131)) (node (lf 981897982089117834) (lf 134703730999328) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3195139) (lf 7453340372176197894166) (lf 3195139) (lf 3195139)) (lf 136347495612427))) (node (node (node (lf 2483134469) (lf 8855392004271011168284) (lf 2483134469) (lf 2483134469)) (node (lf 3288703013) (lf 1116998268758081600) (lf 3288703013) (lf 3288703013)) (node (lf 66526963769431) (lf 1103500669115629636) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260747) (lf 1044957170347261988) (lf 3260747) (lf 3260747))) (node (node (lf 1695903) (lf 8265123222106065813544) (lf 1695903) (lf 1695903)) (node (lf 417815) (lf 1130493675550572552) (lf 417815) (lf 417815)) (node (lf 15504007331) (lf 7453232278088559411208) (lf 15504007331) (lf 15504007331)) (node (lf 3219847) (lf 7453367415764194721854) (lf 3219847) (lf 3219847))) (node (node (lf 711654513434574986) (lf 1035926877187293236) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1613893) (lf 134700240994326) (lf 1613893) (lf 1613893)) (node (lf 16175194289) (lf 7969876222341210996748) (lf 16175194289) (lf 16175194289)) (lf 112155286781963)) (node (node (lf 99517413499043) (lf 112157300195386) (lf 99517413499043) (lf 99517413499043)) (node (lf 130305886822541) (lf 1103490771363348516) (lf 130305886822541) (lf 130305886822541)) (node (lf 3195149) (lf 972862187813208090) (lf 3195149) (lf 3195149)) (lf 126452897726564))) (node (node (node (lf 581639) (lf 774711500656181288) (lf 581639) (lf 581639)) (node (lf 1062946280693858444) (lf 9150593983432754987092) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1558295504352788506) (lf 1130534361642156102) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490135) (lf 8191210143922015158310) (lf 3490135) (lf 3490135))) (node (node (lf 1543675923) (lf 7527082324569524437036) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 1130522262853320712) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076870068535266394278) (lf 7453340364479616499720) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 1008892087498440732) (lf 8191327254005001420868) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 120956816408716) (lf 918833286741590068) (lf 120956816408716) (lf 120956816408716)) (node (lf 6912860231) (lf 1130514567211335702) (lf 6912860231) (lf 6912860231)) (node (lf 2023603) (lf 7453223277486374420500) (lf 2023603) (lf 2023603)) (lf 918839882200645643)) (node (node (lf 126455112851590) (lf 123152013983802) (lf 126455112851590) (lf 126455112851590)) (node (lf 14966972615) (lf 1130511269750145062) (lf 14966972615) (lf 14966972615)) (node (lf 3227927) (lf 8781559990880253329434) (lf 3227927) (lf 3227927)) (lf 8264898035527627112476))) (node (node (node (lf 614411) (lf 864783491727310888) (lf 614411) (lf 614411)) (node (lf 91880723694654925561987088) (lf 7114358870) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832803997) (lf 6124949611188743929864) (lf 14832803997) (lf 14832803997)) (node (lf 3457381) (lf 8191327237512327004198) (lf 3457381) (lf 3457381))) (node (node (lf 99516339626131) (lf 1035922479140782124) (lf 99516339626131) (lf 99516339626131)) (node (lf 516155) (lf 1130496974353940492) (lf 516155) (lf 516155)) (node (lf 1630363545428901930) (lf 6272568601973985820684) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 94567060160556)) (node (node (lf 14966579355) (lf 1080962874132316212) (lf 14966579355) (lf 14966579355)) (node (lf 180325813092360) (lf 1130514567479771162) (lf 180325813092360) (lf 180325813092360)) (node (lf 136905708437720) (lf 7453223278585886048278) (lf 136905708437720) (lf 136905708437720)) (lf 1035940071326973963)) (node (node (lf 97318121824393) (lf 8043735284817523802176) (lf 97318121824393) (lf 97318121824393)) (node (lf 5839167571) (lf 1103492970789290026) (lf 5839167571) (lf 5839167571)) (node (lf 3309861) (lf 972881979022753824) (lf 3309861) (lf 3309861)) (lf 810733698726395932)))) (node (node (node (node (lf 1335435) (lf 85769020981276) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 1008911876358930496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 52232775721031) (lf 1130511271360757822) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227961) (lf 1044931881579446308) (lf 3227961) (lf 3227961))) (node (node (lf 385035) (lf 8043735271623384268840) (lf 385035) (lf 385035)) (node (lf 12148170915) (lf 136347495776356) (lf 12148170915) (lf 12148170915)) (node (lf 53332690018337) (lf 909801896485847048) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359091) (lf 8781505959779352690736) (lf 3359091) (lf 3359091))) (node (node (lf 14496743560) (lf 981879283881033772) (lf 14496743560) (lf 14496743560)) (node (lf 4765294659) (lf 1130496974890811412) (lf 4765294659) (lf 4765294659)) (node (lf 131957436235982) (lf 1044926382410612748) (lf 131957436235982) (lf 131957436235982)) (lf 98962757812235)) (node (node (lf 15235080355) (lf 9150666023434607001652) (lf 15235080355) (lf 15235080355)) (node (lf 182524098199564) (lf 16443572256) (lf 182524098199564) (lf 182524098199564)) (node (lf 3260675) (lf 8781505945485701529622) (lf 3260675) (lf 3260675)) (lf 1035947770391609434))) (node (node (node (lf 10000343173) (lf 8486484144393913319452) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577771) (lf 9150539935839179931724) (lf 130304007577771) (lf 130304007577771)) (node (lf 8120901717) (lf 134705745264708) (lf 8120901717) (lf 8120901717)) (node (lf 3440973) (lf 1044928583178731558) (lf 3440973) (lf 3440973))) (node (node (lf 2214731789) (lf 9150566937645734903848) (lf 2214731789) (lf 2214731789)) (node (lf 4228177943) (lf 1130496974085505032) (lf 4228177943) (lf 4228177943)) (node (lf 195719848296484) (lf 8781397851398063046664) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408255) (lf 7453376422963449479230) (lf 3408255) (lf 3408255))) (node (node (lf 981871590588432522) (lf 7527136372163099492404) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 6778626117) (lf 1103473178237517846) (lf 6778626117) (lf 6778626117)) (node (lf 1085498367919587504) (lf 1044943974596919308) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 119852807700491)) (node (node (lf 6641602578041397330052) (lf 1035944469373550650) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6375989323) (lf 1103500666968145956) (lf 6375989323) (lf 6375989323)) (node (lf 3162383) (lf 7453232287984164061210) (lf 3162383) (lf 3162383)) (lf 126450951569419))) (node (node (node (lf 1630343) (lf 810740295796162600) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 1080980466318524500) (lf 7449485359) (lf 7449485359)) (node (lf 9224371956933029675162) (lf 138004280197194) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3473755) (lf 7453367402570055188518) (lf 3473755) (lf 3473755))) (node (node (lf 10403094675) (lf 8264952087519248678956) (lf 10403094675) (lf 10403094675)) (node (lf 483357) (lf 138004279656456) (lf 483357) (lf 483357)) (node (lf 9076870067985174806694) (lf 1044943974328483848) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 864783496492089384) (lf 1044946177512521798) (lf 864783496492089384) (lf 864783496492089384))) (node (node (lf 2214846491) (lf 8043735278220454035508) (lf 2214846491) (lf 2214846491)) (node (lf 127007486173379) (lf 138004279771158) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859763) (lf 1044926382947483668) (lf 1859763) (lf 1859763)) (lf 981890281211904064)) (node (node (lf 2751782949) (lf 1117015860944044090) (lf 2751782949) (lf 2751782949)) (node (lf 16174932173) (lf 1130514568285077542) (lf 16174932173) (lf 16174932173)) (node (lf 3195163) (lf 855775192826560544) (lf 3195163) (lf 3195163)) (lf 6641602571436743295004))) (node (node (node (lf 1663115) (lf 1035920280117526568) (lf 1663115) (lf 1663115)) (node (lf 106114751766697) (lf 1008926170010091610) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332690034767) (lf 1044916486537379848) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424615) (lf 1071984265803972646) (lf 3424615) (lf 3424615))) (node (node (lf 12147925125) (lf 7822284272944942678060) (lf 12147925125) (lf 12147925125)) (node (lf 12886466718) (lf 1130507969470382092) (lf 12886466718) (lf 12886466718)) (node (lf 15906480301) (lf 7010456379322219577356) (lf 15906480301) (lf 15906480301)) (lf 864785690750451723)) (node (node (lf 999903581552459926) (lf 981883681927544884) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 58829040083011) (lf 134701180551200) (lf 58829040083011) (lf 58829040083011)) (node (lf 2056429) (lf 7305658333195195957270) (lf 2056429) (lf 2056429)) (lf 116554004594699)) (node (node (lf 128104984289445) (lf 954868681233039424) (lf 128104984289445) (lf 128104984289445)) (node (lf 14295916739) (lf 138004279935018) (lf 14295916739) (lf 14295916739)) (node (lf 3260711) (lf 909835981346619424) (lf 3260711) (lf 3260711)) (lf 810733700605444124))))))
set_option maxRecDepth 524288 in
private def p28479 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x170c0524fd980aa015c5ed4fd7832a07427c0c0790afa3e027eac3231fa710941ae4fd19e923f3e01182269f9b13cc191844f07193dae03d8f6a9f9700b405e87e89f930f446274fc781aa036c3808b689f8b2dcc1e88b769f870104788427b84f602927e0c08504ee3efe2db8fbd8d6e18427ddc07f1f730f2405c4fb78d4e175a7daca350a2228c27d9c0c706223da27d8c31117293ebe449850711293eb62eb86a70b853eae0f78ade84f7171c13d85a58b4a185a7d4c4f316ad3e9e039807516d13e9635a85d2963701e40a081430122011458d491580a624525dac0530062030c3f4c067014a1fa42d548bd8d1e178a2cccbb5156e0db45dc459586360bea0e4c57f0392166403c85951f3a22f41288f938336089a45ecf9d00ba166403c81c90afa0bb41368f9305f60c0413f8285016e05f40ba81d318de2df4013839718c2113c45e86998d32163a7d1c19300ea0ebc1d38c4518c200ec190800a9f4313041ae4f9f8606060a7c9c5951f3a01745e485991f26076c0f68f8915c53e765f5830102f20af45b0459d84fe01b22cac599039208a412082471802306c03a82590b3a05740be817918de2d845d18f5f00a6031c2ca8beb03c63da47b9c30305f516562ce815d0b3207241208c0100ea091c60d825902fa31bc7af817916c2014c5d180c7014a16fc2ca860f016608a40cb8f7304ee3e660ed81d29ee72e8c2cc81c9048e3dca7b8c02f00cd18de35a85f88b3b16640e482471ea116662cc80af0601166658981c91f322e8c05f80710afe166460082550c6e0c04059817d02f205d46378b6116fa05140298f5f1ee21674052826117d607c40e946378afe07242cc825518022c4c5d180bf1ee201c47c980190046065c3808beb16fa015413081451f222c4c0e48ba300461c045be81450b3230042bf8255032e2fac1308055004e02fc7b880710afa02dc0be8179072e31bc5b08c611ebe036c22786369f371adc2ef4599962607247cc8ba3017e3dc403882290afa08ec1138bc90046009c01b870116fa051404285b50b2a17742cc82fd016e05f40bc839718de2d8463080db089e04ba2ccc701179207241148303162600dc5d180bf1ee201c45be8145010a16dc2cc85e903053e662bf825304ae3e5603e8f949f2f095c7cac199044d3e4e0e480ab05fa0a0c18d4637825e02942ef82138d6e17020e4c1c91f06300403a8ba31ee20c0405580af02fa05e40ba8c6f16c22df47af8f6301b6084c05f80c316262b8c01e809507320e9c1d78c61188a113c190812f070e178c34786368427036c02980750afa16740528211042604b44e885dd090216542f381848b3b036c029859c9f1b01d412c8311018e3e327c8c2fd01720c0c7c7c3bb1f1b060c05287e90bcd3e2e08881549f1300f40364f7d8afa01ec09d4f639ec6051403c8b12922b036c052859d8b7e17042e185950b3216742f385df0bae0614097847d02191c060ba8f488b9b060c07685e90b431adc2e641c99efa0c042be8701039202ac0be817902ea31bc5b08b7d01b6168463083d112293e1e0fc8c72922b315c21289149f0b1af434f4f8380fa088a7c0c3a707253dfe2be849a9efb0c042c0857d015602bc05b817d02ea31bc5be8ba30912113c7b18c6107261f9c1d381568d131ae43444f7b82f20c027bcc6011eef02942d285c69eeb05e417e4f738622306a7b5c57d1ed507267b88ba28383070400981c89ee305742be815f02c22df45b08f6f80f63daa7b6c49b18dd3dae070813e9ed309dc7b3c0a51ecb183c3f4c6b50b7d16865be8ba31ec63d7c03985810afa113c3f4812f02ae05542f18045012a16841cc8637070e0c841d78c449ec705040a1814516662c4c7b0c04501213d7e2be83c3077e3d7662b83d118c13d6e05983009eb302ac1804f5780ba3d560cb81d29ea701647a946998d8614ac2d3c5a70d313d4e03680ab019e3d4618d82fc9deb3bd42b74f4f80863c1a7a6c0c900d93d2e06782929e9315f47a3c07b027d18761eb849a87eb11041fa45a98b5218720cfc19d033e158a7a2c4471e693d0e145831a9e830d642134f3f82fa0bf22b9c5650ae53cf617287ec9e77128479cc6470d7219a279bc0fd02a93cd62b285768c931abc3244f33855e012c0e14f318aca13842b585748cb31af432c457389c215ca797c4271e5b1914327c6bd0c9d1aee14680b88d5b163429486bb0d7a1a4a1fac56f09421ab4357866a87d70fac05683f49e5710c4752c3f7080d34de69b82391d49088603e819904410e46196839087a301fc1e8832d072d3ca62b482ac9e4f17e4792c6b50c1d3c8e02f83609e431a3c2ec4f1f816202d40144f1d80be0f441b04f1b87b602e2195c56b0af10ca601283290656042415585629e3313fc2c4457b8aca15ea78bc3cd07e53c5627884eb0ad615da789c059019e07f40364f1180b20804036439180fe0f441c84f0f879a0fcc05584969e1b2b4c2278ada9e0301fc1938f009e170f2c24ac05f064a0d8a248c495016e1242784c3cb07e53c1e02c8f0581a201b2781c05907960d8a780c3a107920e4277fc3cb06c13bf62ad854d1df711e42c44ef98d5619ce35c86729def11c42c44ef58d52142e35e86ba8a13142428580a488a311f41fd84509de710e42208a069de30b2c1668889086e2232777ca11086a2892776c35906e5) (q (ReplayFast.packedGroup 6 0xdfe7b58b3902ea2d2c185817716b6422c0ae80a50b7e1ad4307827d0a4e41420e5cf6b0aee2b9c016817716b6422c0ba8b4b04ce2ce4061815d00a2423c05285c10d6e165c2df86b50bce16ac2da8123055a02ac057857d00ce076c0e5837f027a05040c18085162b0c0c114828e86ff3dac59c80b7015e15f401280d501be0e5c0058b1516ae0dfc0a580868aef3dac0bb8b5b211605d45a582671672030c0ae8051211e02942df86b50bce16ac81b8b15005e019c0ed81e1167a15dc829508f80ea01c45a1908da0f22b9a845c57d077e0f0c5ab83d116a5027e0ba80af00a215f415f9039171a030c03385ab0b5a1ad435b85bf0ba616dc844809f04b609846028bef208a41e4113822915fe008c0428141027942260ba8b8d018605dc614815d00a215f48448b2101ae04342128c2107a2309403b83bf014942260ba8b8d018605dc614815d016e02bc028857d206e037c57f813d00e2050405283bf0786408c6124f9f980a0afc5a3457782823dac0ae8b3d16723e7c2bb50879f6e1782842c2f51359084e00580a50426165a841c6630c19420629a851ca0ff2eb47ca8beca0fb41f45be423b833208ea83ec2d7180141ee0cc8252a0f301e411e8222a0ef14d42904fe79fce029283ac5c1014941ce0618b84a0e32fb416b8c04a0df01f47c9423b80fa08ec112506da032060a835c2d7025941a6055828ea0cf405c2dc445387f611f4229506582ea0bf2831c2d9127104ee03d85810afa0a3c05580cb02763d2406f815a92ff01ec2c0857d0022012c023897ea0c33edc2f5505f8d1e182a82ec08520b7183433185bca0b3032c123828ea0af13441b3505380f2032c1238ff69deb3bd42c845a38c1a002c33185a2a0a33dac05b81770a422d6c81fc58b16c12786008803d12ff056c09e42ad855a0bd4825876b85da0c5a385c5370a4115de2c080ab207e0a3a156c9e1055a0bec5b6876b0a9215f42ae857712fe0aba156c2ad0e160c5c0ed8f5b060205d40bc8b35057a3d545b3503f848e056a156c5490aba0ab42bb497f81e603ec09e45778e1615242be8551059a0b144bf899d0aee11244ba898707f6122482484530d7e196e35c865a93c30b24385491f8b8e0292459cb6d1ed62d2a385c70b110222cc17682f113c122ce385891f0d7e1ae432d857d0e1622ec45983fb0912114a792c6570cde1b12323c6b90c8d247e2be88bb123e16424f0c3171125247e24488b28e1715f44f0891b123e1c2c81f8f6b1e4a30145a58053171a058482880b702ee30a48298bef044e3e4c0138bd3072e096c6128077077e3eca829c0c700ea09648298c2f0a42149429384c11ece3fcc1e18bd309a63082829c3c720a541467b58f2516962e340b08053180a1c2c2c0857d027e04ec0118017004a037c0ad822717de4144617905307760f0482ac3971849414e12c80751f6541461e780cd0171413e1138bee9e4b0bd418a904a8c0b18147928276a09b23e41788906a0970bdc4d6503f9236247c18a903e8e1715fc03e807904a61c2a81fc91b16d6247c5b6904d123e0bdc5b6491f9236412c8188b6a9237278481f904313c240fc2be82fb060209fc0be891f16f2122448d503fa09e2db417b903ea09f3dac81f82f716960af45e9904183f230b281fc5490aba23e413f89ad05f640fc7b582f516960af41618bd3127207c4156503f85ea2db24f0d03f208640fc82782dd13c23dec82049e18a9215740f88b65055a278449c5041966a0af45b3503f85ba41445b685490aba0bd44d6903f16ca0ab48208938a0a315242ae85511ed60c5c4d682f516960b0c16582bd127227b45e982ad03ea15d2827c2dd0b2a413a4f0c1ad13c1413e18a89ad05ea30141888b8ca09b0c1c4d6504b82ea3d4254ec50d153941262428590a08f30941e08c2ea08b01ec111504382ea0c02820c1ad062e28a281fc2ed062a07c481ec2b916cd40ee1158b649ed705cc7b5503780f615f481b503980f615f4016802f15fe2c8481bc0df029a04f281ac5330a4140ce5b484f316ed3c367868aaea06309b42ca502f879e02e2816c2a9035d40461e183bf20213d860648fe29633037c3804b17815602bc7b04ae596322c5c572814315d12c5e0a58145162d2c6658c8b6302922bb2815c51d0a4a149c1dd827aa053086405282130c0d406e35a8604a00b406c8028af6a04f0f141e083bb00b24024584803d1e9940962be8bf907a22fd2811c57d072640241cc9021805a021a80fc6a70bf940760ee81e5156d406e11c822f175140662f590178d4e16ba80ac57d15a60f445674f7180aa07947b84fd180de01cc03a8b67179605d47e8500da01a014c2be810d05f60c0c0c5849d092212145f1501389e62f7a808cbdf07a22f6a806c0d501b64032807c50704f940363808b66a01702dc18050098afa01fc1e88393074e2c1a803c0c7018a2aca7daca2f0a1a3ed2802c22b15e1400e35b85b69ecf3d9c13c5001818e2e127ffc50b0ce13ff625d8f858a8a3e143384ffb85aa27427fcc0cd1fef011c0484ff59f163f8a7f9c07500aa06547eb82190bf63fc635b86069fdf0f2c05c4fed80aa3f5a7f5c3d71efd3fa60af8145014a021c7f3c5bf0d6a16d27f2c0c1047209e27f1c079007a02427f0c50713c93e2e2c08f8a9fbf160401e803f02b13e061e48f809fbb0f041e28c469fb7) (ReplayFast.packedGroup 6 0x408a581c07317ae2bd40198145010d018e0398051098a3f5c031836d1fd22c0a85ecb9521770db45c850b98afa162c85c8c24a11b15f48468b8ca16f13cc4e850b5a11605e4289809f0afa030c06280bd16c62e345ce8ba317162bb483c8f81170e42365cc82d709e6113c4e8508b8a2618ac04f815d015e014459a8b4116b601cc85b908b216a2d0c113802703322cf40f090bb16c209a485e8f79018a02f48468b46a17b02dc05984c1098a0d8c5a950bb8c56027c59a851316b602bc05b90b51686089c5a08199167a078484590b700e6057402885250a42130485f8f7904b642f27bccf7903a142d6315851316b6422c5a090b7013e2cd4039815d016e014413090b516c2149429084c12176074430086630b8e029485fc0c5217b14dc5a350bb83ca2d1c83b8b5ea16b18ac2898b5b013e2cd42be90b516ae42e62278ffb89e63fea85ac0b7015e15f41e8839716a617e6193836d169d144e315817b1682144c0e7862b02f62d0428981e5168e2d7c83b809f166a05f45a581e1167a08ec5a182d7216e01cc1338b390186057402885f916c215f42ac8551043e279430384df0d6e0f442e08b57078202922fcc17b0c562d0428981e5168e2d7c83b8b61013e2cd40be8b4b03c22cf411d8b4305ae17e4283853d13cd41de05b90768bf315f42ac855116c2137c27983d116ad144e315817b02fa2d2c59c83090c5605ec5a090b7013e2cd4039817d1696099c59c80c302ba02dc028857d0bf2074426085130a4a2d1c5b084c516a60f445ab83c1014a16fc2e086b50d6e16d430390b516860b5c279821e8a2742dc04f8b3500e62ce40618b4b02ba0144136831920963c9c5b085131f6942de057818f032a089c5a145f980a218ac0bd817d1696027c59a8b411672030c039826702ba02dc30085f90cc61ad42e3860f216e3e7c18c827d2096149c284852116c142de0bd862b1672030c04f8b3500e62d040be8b4b04ce057402886010cc6171c05285fd0d4e18242de80b7216a2d0c0ca82d7043e14543858b60a16b027c0bd8b3500e62ce406180af044641e4114907315cd42ce2be83c1078a3f4a858c4f317dd3ed61348051018a02942df85c30d6a1a9c30785fd04fa0744293850509823ed2793c25b016e149429084c10a4e0744793827ca15f089c5c350ab82fa2e32315c2bd0c551a8635c86a10a89424e11482168c5718ac5c2500d8afa0bdc4d24fd18912268a58ec58b17a518ae04f815d016e02bc02885810afa030c849817d057a2d9c7e88be30c5642ac17d90ad17d62c7413f900d1796089c83c823b004e2bd40ab8ba7072e05140f68bdf089e1f52806cfd104ca02942df85c30d6a1a9c2f385d720192c76315815d015e088c5e58265122a05040a18145163a2c5c57a50ad816e148429a8be6a157165484950a980a20784852c03100cd424e15e9092a09f405c309502181b601cc851812c984f02bc0c78195209d174e085809f02fe15f42e98c1f06e2309c25284908ba7027c5b680db00e6042c0bf80c302ba02dc0558051214a04342e986b50b6a179c8548185093a0fb41cc83af20422bfa854c0ab015e050c0a28b2115fe0114853c3af0125429605b80b30afa12442528c27084630841928360a14715f42ef86b70bd242760c2849d0921424e15d8bd2a11300c40f68066a0e700b40a28084a07f300411d8bc8a06f01d4038807720232bdc7eacf8117f13e861318259180918a662d83d1072e313c193836d1879027e81f817702ea027c15d8c288bb302dc1de83c1189e31bc2dbc4d30a490bce2798c5a813f027c0ba815d016e02bc028857d0bb241cc5e98b850c5640443148bcb208a089c1148023004e066409e8397174e05045ef807705e61adc2db808515ea41e45e7830b04ba07ac7b442f38b8217a405282f3030518a604f862b207e05d45e9907302460ab40ae80b700a201d413180a50b861a9c3148fa117be13cc5f5852509823f545ed84cd17cd4046016802f15ea40dc58e4fa1813e02dc057857d07a20e5c5ed832706da2f5a315c57d2021176605b85d90c4b0f1c1e18f5f212614922ecd06f207e05d47d086250c5218ac35a86a70d1e16d42e185d9213a2fbc8448265185e42868478c2ca13f09ac600509d857640fa84cc30b04f9425615d8c249f4340fc0ba8051212a0aec7d04599816e02bc030857d177a0f441cb83270b313e8605b80b3015e15f461283d1072e3084013831d084a3e840ec5095a0de40fc09182ad02ea4254279909785762fba84ad03f02ea014484a9097213213047ea909b09a60aec610509b857630ba84cc0b70166076429281971791425e03b906f207e05d40ae80b72132149403b906f00a213047ea84d318422e5484b8bf4a13330bc5d18c01212f098c5da5095816601440ed81d709823f548498c5709a231ca849c4d3211e314a81fcf6b02ee2d6c0ba8b4b013e2d0481f908f16bd42461818296a11f02dc2678524a0a30f1c7af4fd397320f445ca45778b1630020e6cb8704762e020e5c53d0525027e09182ad02ee05d40ae80b7015e01442be81cb057e027c5c68c2903ca07840e681cf018630145d88c2d04762fbc03a853d0a4230bc1e384f3014a30942e183d1072e1a9c610831d0c523f4a1bfc53d052d072e0ba8f6b00a22ce45a580c304ce072c18c8f9f03ca0c2c1bf82f70e69))) (q (q (ReplayFast.packedGroup 6 0x3fa260bcb1b06a6018c837809f02ba0f141e18af116fa30040e48c6f1f0230bc0bd8b1305ae2e8c5b0814520412c6e7af82708c4b42ac5ce427184e218942ca8c04870b098c16b8007001204cc1c2821e8c4b09c460b827100c6423c60d858b182605ec15d8b468a27162c60942718a26018c84782711741144e1388595171a1894031906f0b2a09c404f8ba316c62e1c18c82d7135a13cc289462584e216541838b8c8a2702dc057857d17320f441cb8b95064e42ea284c3d118b509e6031906f17de027c7d380b7015e01442be80310326002c10c831d09e64152138c31104f2018c05b85210b2a0c64289827120de3d9404f8fa702ba01442be857f0c4a14245be8c0120fa18ac4d289ad04a607bc7b483831f023182284c09f00c641bc7d3815d00a21422312c09f00c641bc7d3815d00a230bc284c50f03de3da2138c0b70a42018c837827304e214246178bef1f5e08ac61681f517611426139904b04e209cc05b852100c641bc28488770a0e30041158bc903ea31ca284c27104e602dc290809f00c641bc7d3815d00a241f410a85091f5e16fc5ff81f50d6a2ea42d590a48a27018c13c8595063241bc2898311135e28d410a82f717dd144e031906f016e09e429085951eca0c6404f815d00a20c447d3827b135e28d428a907d185d09e6031906f016615fc31285130b2a14fc18c8f6504f2314c1284af19fba315c1de8c608a9330a40bd8b4a84f3149c04f806320de3e9c0ae80510b0209e42a48af102f602040ab8b1b045e3ccc2e98b4a9e670c2c315904d04f614545be4b1b813e05ec031906f02ba2da45f78b43028a0bdc810427980a200c40f580670b5e1a9c3098279213208ac5f74af180c641bc04f815d015615240bd8f33167a2ec45b28af116362ea416b90209e67018c0598c53832e07d40e94549978607d42a44b1d8b7e0292289c063211e01847d585131e6608bc031908f016e14942698527013e41bc7d3815d00a2314c58e8b11077a3e0462f507f9f023092799c063211e41bc5ff451380c6423c8378bff0afe018c837907f04a63e0405b852509a61894293809f1f4e057402882590a2605f479990a106162dcc5bb83bd04f5144e03180b70a4a134c847809f20de3e9c0ae80510a26313c62d83bd1ecd428612c857f00c6423c837907f04a63e04293809f1f4e0574028857d06323ccc18582d704f626944d6838318bd41fe031908f20de027c81883191e662dec3158bfe9e674284031462b86160b5c475462580c602dc3128527013e018c8378fa702ba01442ca8f6503de18aa2a4c5490aba065c79981c09ecb3e8412e8bee963b41bc5ff82590c5702942df86b50c1e0c4413e451380c23eaa031c0b700c61484289853317cd144e0318513015e01443158b1d173a030c85a8f5f18260c2c793818f032a3d927e9d07718d53d961138bfa963b2c7405b80630a4a130404f815d015e01442be90b51eca2d8c0618fc51fa6089c013818f072e3de403b8b769fa73e9c5b481951ef13f162be83bf07863f127b2d0b5163a02dc0318525098214840ae80510afa01cc7b2907f215e3de41df83c31fa542be0628537171541fe057818f032a42ba7b2c0c300e642d43158b1d016e018c290852702ba01447af90bd20fe02941858f6504f942f605b8525015e0efc1e190b906163c9c0c78195044e409285ccc17099a302a85ac1e520fd42b65b5908ba0ee2dea83fc0b700c614847af90738a66305a7afc0b70e1518ae58e80b700c61494260908b02f2144c315815d00a222cc5c68c27185201cc0618fc91ef207947af4fc98afa0efc1e18c2507a2308258ec063211605e458e826704b63d7e6028bd7a0ee30b258ec063211605e45e9825d215a2f3a031d08b02f2018c1b1c36304d209ac5e9436397d6099c6174063a16a422c0bc8513013e0574057805100c62fac5be8ba3185e31bc7af8073014a16fc35a85ab06c63004113819921522f221b1c09f16fa01cc0ae80511ebe02942e086b70c0e177c05b80ab015e15f416b8195042e08a47b18131089e31841e8839718ae0c9c0e6c36d1889018e85a908b02f2144c04f857d00c62f8c6148b79039a2fec16b836307820f14314cfc918b50d8e0e68bfb032a027c5bc807302ba02dc05780510afa02942e086b70c0e087c2798628839b027c5bc807302ba02dc05980af00a215f41138027031e06641cb8bc318b607841e08f79098213141b18c4e80c742d48458179039a018c5eb8b1d217241cc0f281e120fd42e60bc858b184d41ce1e3815d00a201cc05285bf0d6a183c0bc8f790b1602bc5f78c05044608a428682789f6b113c6064bd7a11605e404f858b16d9018e8458179039a0c641e3809f02ba01d40318b6716da2d8c5b5819503ca0c2c7da41cd878e42d404f80b7015e15f40e682ad16ce2f5c81983d1072e2dcc811c32706da2dc25ebc09f02ba02dc05980af00a2089c83c823b004e063c5748b6500e207847bc84c1098a0d8c5b941cd878e42d40ae805100e602942df86b50b56018c5eb8b85215207325ebc3c7216a05740288073014a018c2df86b50b6a422c0bc858b00e602bc5f7822320f208a48398afe9607162c5f74063878e42d40ae805100e602942e186a70bfa16fc35a85b5211605e405b80af0afa42e41e88393072e0e641938f81217a2c0c0318b07028a) (ReplayFast.packedGroup 6 0x3d7c7ae8fa306f60f442db904705ae3ea48108c169f532d841e08b5686f705ec0be812b013e018c8378fa702ba2e54851837a9f4741bc5fa85b7169d3d7e7af826304ca30842db8c2e9ebf41bc5f78bf50b6e31127aec14704f205ec0be812b013e018c8378fa702ba02dc028857d014a170435b85df0c0e0dec1e885b71e663d74096800501b6087c7d48b609ebb09e40a38f330b7e1ad42f3817d02ba15f416b909d17193cce2df86b50bce05f4031906f17de3ccc5c3437b96a62fd461080db20d5051e0a38b1b06f6305e8598ba286f7018c837812b169e028c0938129028209c404f8fa7016e02ac0598051028605141bd83c120122ca45848c4720a62c5c5de82290062064c10b86090d4e166c0058361863a0d821bdc1450146049c09489d31ec62c4c1c1837b0452091c4db821b17923e8c3048bc38d4e166a5a7d025078230020a3c27902fa018c8378b1b028e2cb662290bc828f09e40be817b163604a40a0812b04e2027c031906f1f4e057405580af00a215f405285c10d6e177c30386350b322c9c1e88147174642ac5cc838509e60e2410d8399010608a404b8aec964f05045ca8143028a2c9c5839053162e3d7c5dc459980c641bc84b8b4284f304ac138809f00c641bc7d3815d00a209e45f88b4f02fe2c6c0e48265014a16fc35a85e70b322cb47b98b9c965b1664031906f025609e404f8b4f02fe2c6c0e4826504e22fc47d3815d0afa113c59683d1173224545ab4b2d8256027c031906f1f4e05745ca891516a5166604f806320de3e9c138812b17e205740288279169e05fc58d81c904ca02942e086b70c0e15f40a081290b322cb462745998252050404f806320de3e9c138812b17e205740288279169e05fc58d81c904ca02942e186a70bae170435b86070afa113c5e183d11732050c0a28b291612414c2cc8b169787049c0ae8b5309122f1a5a7c06304e204ac5f8906f04f2027c7d3815d00a215f40bc85f905ae098c0528bc30b821adc2ef8607163604b4002821f169e313c63783d105e52d3e0958b4e97e302dc2be870b20a2313c2ec850897870504031906f025609e40bc85f904c60b5c04f8fa702ba01442be80a50b821adc3038b1b1786313c6378b2d973a0f440a1814518b62cb458684f3162e08a410d4bc38bf22d3e227858b13a715f47ae45f98afa308461483d1089e309213cd025089e2fea095d093169e2c6c031906f0afa04ac13c89d10bf205f45f78c2f217613cc61245f98afa04ac13c89d11f9a2c6c1a98271013e15642a8817f0392144428389cf211e274a13cc12b1f9a2d3c0ae82790bf205f48559021169517e67e68c171636027c031906f1f4e057402885f917e202922fcc279214a036c2fc42799f9a2c6c093827902fa2fc45e1412ba16a3f345a78c171636027c031906f1f4e0574028812b2182029485f857d02fe429c0e450c19f9a09c404f806320de3e9c0ae80b7015616fc2e086b50d6e179c2ef812f01b62ce40c2849d07e614f45af412ba16a3f345a78c171636027c031906f1f4e0574028812b214a02945f890bf82fa42f65f78265185d2fc6031906f013e02dc057857d02fe07241328bfb089e2fe41cb832717e142965a7815d0afa16fc35a85e7214a427485550a58b861a9c2eb85bf0d6a179c7e68b4f013e05740bf90a51ee73dcc0c145f99f9a02dc057857d16b6113c5ab85f9072d3f365a78c171636027c031906f1f4e0574028810b02f215245f78c2f04ca02942e086b70c6a42ec7e68c24a1772d3c05b80af0afa0e5c1b68327183d42d6094812504f205f458d8279039205e4031906f0afa2f0c853c26516862fec212851714cd2f0e13c817904e2018c0a08b4f182e027c8378fa702ba014405285bf0b861ad435385ab0bae42940a28ae7178e10945869053178642260f68bb495cf0144573905321122cf2852c15d00a2189459c90a1884a043213cc141169e305c58d8271013e018c8378fa702ba01445f78c2f171a09940a18145014a2c8457f85c120a62c5c35b8bb10452165c30382788b3308a404f806320de3e9c10b821b03262f24279859898a7314c600509f83e23d52849cb1b013e02dc057857d20fa408c1cb4fdd87320e4a7d5cb8702862c7a7afc19321252f1e028810c969f027c031906f1f4e305c0ae80511636311405285bf0d6a179c5a7907d178e30045c38f5f1f56018c837814102862c7c0228fdd17e12f1e58d8b4f20fa027c031906f1f4e305c0ae8051188a02942e086b70c0e0b5c5e382170452427a5e3cb1b013e018c8378fa7182e05740288c45014a16fc35a85ab04e202cc0c78bc703a5427e58d809f00c641bc7d38c1702ba014462280a50b7e1ad42d5835304e202ac05985590aa22f1c14981d7211f14f426a4bc780a2076c0f881f9214a2f1a83ec06320de027c82ac2ad20662df2826cb091626113c7f4c4f307193f7605580af214d3ebe2c58c609f57314c799c09f00c641bc5b4815d1e653d7e031906f170e027c5b4815d15ee05142c58bfb1e6705ec5a1902105de060a629c58b17f53116131909e969f018c83780b7015e15f41c983a11f020e645a78bf186da2fc25a7cb1b169e0db42c58c44969f42ec1318c17013e018c8378fa700a22d3c0bd8b79187a314c5864b4f84c6305c04f806320de3e9c02882bb169e2b9c59a8c538066)) (q (ReplayFast.packedGroup 6 0x2e27eacb8720f22bb27d5c5590aa23eaa7dac5df0c0e3ed261cc4a506de0db461c4b9585da302c5ca83191f8f0c2c4d64fa98ab2154429085251fd63ea27dcc05109823de40f290b89f6b0b5c131816900e613cc10f821b000a0bac0964fab8a4214947d4c53509b5049e7b181268c3b018c2be861d17b53e8e03e85bf0d6a16ac028822703322e9c01881eb00cd3e4e02884c503c23de27b1c0631ebf15f461ec3cd093530be2df86b50b56300403e8f9317d642a481f4b278a4a133c5ff427184ba099c5e7412784e2049c573c57d07a2313c1b68f011879049e138812701862e724dbcbe318de15642a88c4f09be145e26289e4824f09c462d806315ce2c9c1388c6f078201cc028816904d602942e086b70bbe181c093906f17f613cc16b8fa306fb087c002812c824f2c9c1388c6f078201cc0b4805104d602942e086b70c0e2f8c0938bfb09e60b5c0ca821e824f09c45f18b2718de0f04039816900a209ac05281271826079403e806300a2089c319818f07963de42628c4e86c30c1413e412780fa170435b85970b7e1ad42da827100e6014483c8223044e2c34114818f005a2e84042837d024e002a138cb2700c626dc1388517185e02f41b08bf10b2930be1388b27136e145c1ca826500fe41440b5807300a215f405285bf0d6a16d46178595180a3d8c1b04c6b845e3d7a617cc2f136d145e0b5807318d630bc2c5905104c6014405285bf0d6a16d460d807f0afa145c7b1c22f07923d7e7ee8ba09e6702b414b4c6b817a162c28b4bf180fe15f45f84c2f8afa01fc0318bf18792034c583cb07072d09c613889b700fe15f41138027177b0f241cb4bb98a0e14347f0812910910e560e48c2e84e309c45a78bee839b073462b4271936e2c9c138839520de15da138c07f00c602ec05e8271044e00647dc4395964e0bb41b189b720a205ac0398051014a16fc35a85b50b160e525d0c02d01110e5603f80730afa300411182270452009c0cc839517920e641d3803101122c4a4dbcb27089e018c7d789b697230ae45ef43e787ce1482593c3cf164e14842998c6a9703031405e8afa964f113c03183cf0a4214cc62f857d164d2d3e0318300964f01fc1cb801b07cd18ce03e8227003218ca584cb0904a62c6e117862a87cf15f403f83e7072518ce2bf807d0446089c05c81990c652c1e00d80b895cf0c0461449b7860230921f3c3e7017118ce06682568c4b01f411380270afa0f541cb412b879e15642a8807d1f26027e29085250a66136a031c0b7013e04ac06280bd00c62dac5748f810e1641f22e9c53d1859168e29085b70a6e302a2cccc6f084a2d8228bcf8116250dee7e68c6086c330a457f844f20fd09c65fd8af7089e3f520a3c53715f6304c7c08fb480c704ac05e80c50186018c837857d17162e1c5768f811732051c5d184f304e20bb4312844f00ca22ec0fc8ba084e304ac06180bd15da3e045cc806320de2e1c0a38ba309e615f45c6827105ae0c844e88b9106fa0ebc4db42718256030c05e8aed1f022e64031906f170e051c5d184f3018a2e2c04e809f1f4e02cc5c6908d05ae2e740bd8b3901b609c484f8b8084e3014401881930b46087a0a3c12b018602dc85785208257018c04f80b70afa04ac0a38b7307a216dc83e4147828e04ac04f806320de3e9c0ae80b700a215f41b0817d02f63d7c58d827106f60f4428b85990bbe1adc2e080a51f52411c16b89d1204214545d14599825e04c406d82d71695145e05b8063025605f47af809f20de3e9c0ae8051169e3ccc052427196360d840bd817d028e04ac05b857d0a2e09c42cc83d11f52411c16b89d10a2a426a2cccb9515e2051480442718282145c58d80b700c604ac1b0817d1ebe05ec0a38271013e41bc7d3815d015601442be80a50b821adc2ef86070c6a3d8c2cc83d10c66036c09982d70ba62e32319cb4b16ae0e147f4459998420b5c593451786c205f40bd859886c3051c095809f00c641bc7d3815d016e2c6c1b08f5f02f207241328b8716863f1c28b812f0bbe1adc2f48f728a2f018c8378361163602dc0958f5f039209945c38271204a2fc40a3809f1f4e02ac057805102823eac0a28af720a601145d48093006207b41cc80670b561ad4319851707150d8658d806304e204ac5f88147013e41bc7d3815d00a215f405285c10d6e177c31a906b02f207241b0812f000e036c5a98b4307a23fa45ab43618afa2c1c1e88271211e027c031906f1f4e057402880a50b821adc31a814715ce2e641b08fe895cf15f41e88141013e018c8378fa702ba014405285c10d6e18d42df86b50b56051c138814515ce0d847f48b0920a642245de4361816e02cc1b04b07828204ac138809f00c641bc7d3815d172a2d4c0a28b0720a642245dc508f8282027c031906f1f4e05745c38b43028a2bdc8299089175141ae2e086b70c6a181c2ef8fa702ba15f48358131025e001c62982d7184230bc1e88fe9184941ae0ae80ab015e15f40a08c531ec641ac6108b8d07a2050c0a28c2516422bfc279804507160e64049506b8afa0b5c59389d107a20bce2c582f29ec72e8c6178f6305ae08a40998005042d314e6298bee8b9317240524fcd8b16316a7d1c2d709e60bac10d4f5d96b6113c5ab4c1798de113c4e9427998ae162c62741478256018c0ae80b70afa09e40be817b028e) (ReplayFast.packedGroup 6 0x187628a81cd0b4601cc0288513010604ac8378f65014a170435b86350c0e177c09380630afa0b5c3a081330262001c00280d90282085c114822f045618742ca858b09362b9a2cacb3316262f2402585948c3b15f409382d70e8201cc05683cd07922b9c826858b01222ccc0258bc88a2b07342d1807300a2144c041812b20de3d9405285bf0d6a183c09385151801146e02e90568a2b2fbc7b2857d062a0c1c0f7900f143107362d1807300a2144c041812b20de3d9405285c10d6e181c2ef81cd0a2a0f3c29284cf1859145602e812700e6018c2be82d70e8204cc0028217045e0f3c29280b9099e033458841cda0de0f3c593412b8b46144c093807300a215f40958363014a16fc2e085c30d6a1adc35385ab0bbe181c31a85fd039a145428d8c2117a60e541e881e5184a3f5c7f484c106423c2c60f451b824e083c84783630b4601cc2be82d713a204cc0028217045e402428d901317d5146e2d18073024e0b5c099800100a207940334515839a020c031851520d6312a28ac1cd025614545f5861d0f3514562d1812b06c614540e6812b024e30047b1908c8a2b01f428d8512839b168c039805102560d8c05285c30d4e17f42e086b70c0e177c28983530a2a073416b8bd3072a07942628fd6839b15442ac84df024e01cc2be89d10e8204cc09889cf000a03640a08511042e2ccc0e68229045e01345898595819a024228ac551025615641a984df06c6168c289812700e601442be851517a62fbc1ca81e500fa13145458f79031e141c11282291ecd145609585a300e601441b180a50a2614547d18bca8a2b049c041812b0aa215641a984df00c61454319857d214a300228ac12b0b4601cc0288363014a170435b86350a2602c41e685150a371654111451598022c0c573412b8b46020c039812b079e14547d087a317a606547dc851b1e0314cc61647a380e6014405285c10d6e181c2ef83cf0a26020c093857d05ae1d040998131000a050410b8229045e08ac3d1836180a202942df86b50c1e07947dc83610a3514561e7808300c61454625c63317dd14562d183cf0a26020c039805104ba02942df86b50c1e14545e581e506c22a361e785208b4705a40af8b8c825704ac0418fa10a26049c03980510afa02942e086b70bbe181c2d18bd305ae1d040998131000a050410b8229045e08ac3d1caf51ff22e9a2d1c5c30d4e17f42df86b50c1e0f3c02881e51fae130428d85270a6609f417a8c2c82570d4c1e7812b206a2ffa2cac2290b45144e041859501061e8c7b185128f47020c1e790730a411e7e1118bee8f37162c5f145a380e601440f282f51ed11456031863286c3149c1b04513980a144c60d43878afa2a3c2888a8c8107049c031857d04da020c02e906f0f360eec3cf85a3070e0e5406980b90a2a1e8a1c3d051024e018c1c38c388f3f0eec1a98bf10e162bc23cdc0631e02018c180879f010641bc02e826d024e018c84785a30f36312c7fd909c8f370e540698bf10f353fee2be8ffaa13b2c0c600508f879a0f3c7d4906b211b162c61c506b879630827d4c3cf0796315a5fac3cb17e91e7e03183010f3d30be05290970b811e7e041906f024e01cc03180510f3e1c2c59680a50b821adc31a8fa9185e3d8c5734c2f80e60144041906f0f3e1c2c59680a500ba049c031857d185e3fee16b874101a602e23cfc08320de01cc028879f079e2cb405285c10d6e18d41e7808320de0f34573479f810641bc093807300c601441e78b2d014a170435b86350f3e3ea65f7839517e22a0c612479f80e6014405285c10d6e181c2ef8127185e0b5c3cf4f0182d241aa625d06f024e018c2be849b187315f46278bfb18de0f4416b90b718b52b9e093807318de2fec5738c5b15070c8c7f44a67950612145334c339ff63092617c58b185d1e7e0988133000a427213cc16902d630a2041c0630602020c069812700c615f413c870b072a0e14610805f07a21e6e61285d3817214262be807d21621e8a1c2c39517a615f42ac855106a6131426f879b0f3e02e213cc08317a6049c2be85590aa20f2c1e78c2109be0e542628a8b0a0e174c546408380c6020c1dd82791f520e141c3cfeb0afa0eec031849715e23c042528c3306e2312a1c2c57d0776018c24b835315e23c0461c42798afa0e148288c6f078a0f042848278870b0eec38540839ec6428c385908d02d201cc02890a30e160d8c05281270afa423c1a983d101060e1416b82f313a10e1602f80630b162fec0699092810705a40398051014a170435b86350c0e177c093857d185e274c06982d7032a0e141c387410262085c1cc8083028208a404b8b12a11f0d8c09380630afa15642a884df04f2427c262879b1516273c16b858b0a0e2fec8478a8ca13f170435b86070bbe05a40938073213d428e1e7836321460f2c13c50a38ab215441a984df211a049c2be90a3214b131417b89cea14705a40398051014a170435b86070bbe049c84fcc2f05ae0654098909d85d6085a84dc627212f1adc31a509380fa02e21c9c07f0725423e03e8223050e02e2846cbe30b162faa844cbcb20f22bd283fcaff20f22fba83ec5e703153d460318f509f5b02947d6810ca0d7057c1808b8ca07f032c7ee50258afa408603f839693cf149c28689e6919b232c28388cc9fc3279c28689ea93cf3f844f34fdd80ba)))) (q (q (q (ReplayFast.packedGroup 6 0xae4289451585ea203a289c2bb1681142615f8b5316c2187428b43e7840601b21cbc00715760afc556438580da080c26b436397a604ae15e8b4a81ab113c7ae82bf17c5027e04f817120aa0e5c1b18feb06a60354067805b025630942fc85d3072904ae7f5835320aa0e1409582d7019e016c279874f01710e1616b8feb06a6033c02d857d182e1d0405c43638aa2156426f80d5019e0d8c6128bd318420e541c284c509e60f9a1b1c57d06c631842c585c286c715f424d82d706c613cc2c589b686c715442ac84df18de049c1b1439782e2027c06a83cd072d0f9e4f281291f1621221cbc3cb0ab2154426f8127072e0dec6124397872e30a463782d709e626da1cbc44f06c61654279839486c7162c6394127840614f427540d5800e15f42ac855115762b1c5698ae305ae13cc4e88f0d1fd6137c28b8ace813f05c404f857d0936314a04fcc0116060f345fd4063a07a2db200bc2031859002622782b917c5001e5a7800700c615f40048b6d00f604fc0128363000e00244598b6d0afa01ec031813f002e008c0938b1320720ab403b809f17a641bc5f782f309e60e540b680d500a2144c052416d87760ef42db8c20813f001c00488b3013e03560b08b8c813f049c0048c05000e2db42be807b00c604fc06f8b2116263dc42d586b50b7e096c03b8051014a0eec1df85088013018c004809f07ce15f41e8807f06f2001c03180d513a62dcc09f8025072e0f4c09540d58afa01fc031816d01a90f9e02e83d507cd027e2be800907a2001c04f8b7317b63dac588409f801215f403f8063013e05b609f80251779027e04f80d5800e0354811902481ab0f4c2d1409f8afa0f44003806307aa409401283271e922dc41b68b728013001c1568009013e41bc3148f6b02da002404f906f0c5215f403d8063027e037c01181271626311402880d516522fe401780750a2a02941dd90510b87126c62d451580ba144e02885bf0d6a16ac28940d58012027c83786290afa01ec031813f01be009401181271626311406a805100ee145405283bb077e0f047b64515800e0ab4837805d00a216fc35a85ab0b8613cc28a8b1e8b87017462b8c7309a20d922ccc2bf166903560048127000e0ab404f906f0c523dac589816d188a3d8c314857d00f6018c09f80d51ed60d4c5788007055a01443198077014a170c35385d70c3a2c9c279859902192c9e02890a117f5187630e8b608c6701445fc8b5718b601d42128fac86c330345f684f31835027e004809f00f63dac2be8063164d027e003903c8013001c031857d079e027c004805d0b6e2dcc03d8f7d027e02e406f83608013049c1e7809f001201ec0318f7d0afa04fc00b80df00c602e41b0c58116650026138800700c615f45bb8b670936001c031863316d2065403b8b6b018a00245bc8fc506c1027e1e780630b0215f404f807b1efa04fc00b80df01722cce066815a9627030c0628b8a813f0f3c003809f0a4a2b9e2678b7a813f0d4c2ac8551013d0bce7d08f6517d9049e00382ad00c615f40b882f316da0e5403d813f004a049c2798363977a3092093c12705e70d8c2be8063093605c41b180630b4616042be82f28c53001c82a4363800e0ab4031836320de18a47d48bf509e62fc41e58c468c5302d40b8906f15ce15f40588063027e008c0ec85590aa20d4c3144ae7800e0ab40318b7d17e240ca1b1c007079a02c40b880630afa0d8c5898f6b027e008c1138bf115cd2c4e1e58b7286c7018c5f88007001205c41b180b100c615f45898f6b164f04fc011822715cd2c4e1dd80b1000e0ab45be8b6716ee40cc03b823b20f2089c5b28ae9031e02f47c9412b8b1604aa588c2bf16a52b9e00382ad0e7a1e8c2798bdf11770afc5ab47a396c21e6e15f8bea8e7b2f2c15f8b428c5313540fc81d282db05b45b08b570c3b13cc5a145a3800e2df42c58b7885e701ec7be813f002e037c17980b88a2b00bc289cf9900cd0bce065815a82e30f3c3854127800e018c2be8b6d17de020e03d8fcf027d00260b6817116b63dac5bc4007969e001c06280c31716144c0318127001215f428a8bf105e60e5461284f30106410445d42f380c6049c003851517e2144c05d857d05ae27443a08fdd079a0bcc09380090a2a15f40418f8710f514562898127000e02f4004857d0a2a2bfc1ca8f81186516565e983950afa15642a884df1842131454545158afa018c00380bb024e144c16b87410e7a002405c857d13a215642a883cb09be273c28882b917d5144e00380c501862e2c00380bd01863f52004c063079e1c2c00380c50012301416b81270afa02ec5c080790e7a02e2041c065000f020c7a8800687170c2c4d24007800e0eec031857d07163f24284c49b18510e2e0938083042f0c540e6c2f5201904ae2be8628812f0eec31940098c662fb2003c00701063d42003c5130106049c039806300a215f42d1812b20de3d9405285c10d6e177c3038635039a145430e8217072a30841e88c250a1213cc7f4838b000e00241cc812f04320504114822f15fe033404b4217a11e3d942d180730afa0b5c4e88741026604c400280d90282085c114822f045640242ca858b09e630e47f58c468c3b14540e685a300e601442898083025641bc7b280a50b821adc31a85bf0d6a16d4093857d0c3a0e545418c2500fe3e041e48c6b15fd) (ReplayFast.packedGroup 6 0x2b1a031c2790012017400385590aa2018c569836183ee0f9c1cb853d09aa07540098f0680c70024031827906c207dc02e83e7019e07dc1df853d072d0f9e067806d002a3bfa1dfc05d0ab2154426a83e703a90e5e06781f7062e0a5a1b0d06f00ba001c5718abf09e60b5c3a78fb50d6e189c319817b155a0d845678397000e41bc55f82d709e627ac4f384d115bd0d861e0800706460d841cbc53d15bd0d863a580070afa27ac286835d08463c3c2528ad684f3002403183db0a4214d41208271819e07dc02e83e703a509060038ade80c700248378fa700ba001c2be827900c62b1c6128bef171a30a40fb80cf077e113c0b88395165a13cc3d085a318422a0c31a86b70b82029405f8f8915fd018e0318c5b02e23eba031c00920de05c418b8063173a2fec16b83090b89018e2bb82d70b1617141848ba2802f0f642db400980c6005c5e98009180a096c02a8c2500e615f45c6815f018e09c482380a50b7e1ad42f3860f04820c440f1827d0a4e15247874241971a057c0398c05018e2f4c02a825b208e02942df86b50c1e0e5418c8c25000e2b1c2be8c29089e03446168fc304822ec40c883111ef209f42828a1884e330145c680c702be0c645e9825b00aa0c440f1827118520f6c1b08195184e312a1b0c3db018e01547938f7e84e301cc2be83bf089e3da43af89a5143208a410a879e8483001c563805903b6077403680411761088e17b89ae80330b5c2e9401780320d842cc8361015e002418c8019002e05ec2e38223072e09042eb8229039a09c40b480730a260c2c063904b070617e43008b4100a617f2300d04b00aa17f6283827a8bf32fac5e4805503ba3da22e3c319012e171c2ebc5f91709171e185904b0c3a1e6c27982bf179517162be89a5135a113c2cec4f318dd0d86004801904e205a403980070afa0d845698bdf181a31845cc80550616031c2ce8faf18b60e5c04083cd092e15242f6868f0b8a185405290270a1e076c84c459d981a2e64185800715a6016418c8bf906c60b5c03c80c90c520e2a2a4c49d03150b4e0a282d3101d0e5e03e857f1f2e088a1b0cf5f002d099e16e880e840f001c5718abf156613cc16b8fc6812f0d84838908480330024133807d044e06640c780190026025c05580b70a4a14841cb85490a12081c0364549800e2aec5599007203a01541858f26872f009c00c8013000e15642a88ac30a123bfc26d40978afe01f411182270332095c00c8229012e09c40b480730a920e5c0038abb1566401c80e805506163da22a4c00715860e5e064902e84cf00241338397000e2b4c05b85210a4a02ac059831917320d8c2eb8c5e872f099c05b85210a4e149426080ab01660024138816900e60c6400b817b039a15242ce82d7072e00f403681db0a26171c5c2900116820c2c84c8053135a185c1c18f768b8f0b5c0b4807300aa06547eb86010bfa198c35385c70c12087c1c180a5018e17e615f8b388baf00f4284459d82f61cf22a4c0090632099c05b8521002e05ec2bf82530a662ffc2898549170a2c6c57a45139f3e2f3a00bc0090572005a284c4e300d9099e1338b90871715f44d28fd118b50d8e5fc8c0d0afe2c22133c3cf001209c40b480730afa0c6415c8bcb179e2e1416b830b018e1cc44d689a50706113c0528be30b7e125c35a849d20f9085e2e280a4825716042bf825302ae04ac16b821704ce113c5ce8b1b1619099e2be89a511e20c2c1178aec842f15f45c58afb182605142278816825715f45f68af7170e2fec0a2830b089e209a06ac0070afa2afc5618ab31e1a0b5c1c5409f859a26c200bcbe3089e085a004c09f015e02ac05b815d00122db45bb8b6700ee0154133908b20aa2df411d90790446089c1e08b6515d208a40098037002e170c05f8b62802f001c55783991e0e0a041f74009813e02bc0038009158e005c5f7859d044d005e0048363072a027c5e98c2501aa13cc0958007158e02ac0bd80170b450f9e009806c86c700245eb809e801300245ef88bb06c600246308509013d00261b180d5013e02bc2ac85510012144c113802707ce0e5a289c00906c6144a2e9c4f32109144e39e82d70f4613cc17a831713590f9e1f384d71e050d8e04f907718be027c83b83630a26152615f8b5e86c7027c1b1844f062e07321b1c17b1fa5035604f80d5184a15241b14595857a2f4a2a4cbd3016e3eac1ca8c21098a15442ac84df0b0215f40858549171a113c2ca84f317de41fc83c814502ae20fa06ac09f016e3eac2cc809f016e3eac2a8855909be3f6403980af00120354107823b0446089c114818f0ba62f6c5a08b8521122e9c19180db028a00dc05f800b0bae02122e9c007057e2ab40938b5e81ab15442ac84df072e049c06a8be68013027c0bd8317001207322cccbdf18c222ec284c17b1f99035615f850905ae2d0a04fc09f16ce2db42e98598813f027c03e8227000e0354563859d985a0f9e067801900260f9a1c2c5590aa20e121bdc0d31fdd035604f807d044e0064319817106f6027c03e82270032088c0b885f9019e174c00980d50b3917e62fc863381a618a61e680b88ba7027c03e85d3044d17e60038ae30b162b6a2cec59d0399175e5e185b88ba7008c00c810e8b873f9c044409f813e145c1b145a3800e2b1c1a9805f0afa17e4036803f007a3f7c57288408a2f)) (q (ReplayFast.packedGroup 6 0x294055817b1ce2127c0c585ed06fa1a3c0a0860b039902960f7825d018a05a416b830b00a201d4287821f000a000c03385ab0b5e1ad435385bf0bba17ac052813303160eec226848b093a125c738450f83de0c2c062805100ea097430386b70b82184428b80a52132143c356451780a217042f480a5090e062a289c143072914260628f708437086c1f3c2b91c89086e09d82b904350efe27f8250872f0e5c0a2814319e10e5e68681491aa50e2e03a82d7043e183433185bd02e20004042438384ba031c185827682e301d40b482d702e204b210dc25d1c7a36fc03a816905ae378c063838b1a3608bc0a2821b0c1a198c2de85e507050e2e18580c705ae05a412e80c9071608a47f18141072b060c1bec0750bda17a434786b70c16177c1be438b84ba0b5c063830b02d201d410d86070d6e17a40888183028635721c3cfbd0c0d0e1682e821a87070214000812c86d305146f1436380ea03242f58609030608640a082291fc504ee04b813a855b031403380331d6e09e603c8229075e025211dc027038d073603a8079043e086c0c982291fee38520e4c05f06d105c610f813fa0be178a06ac1e301a904ee7298123857a365a06ac1e71995025e15c82bb1b0101b60049043001201dc2c083011eb23d6c17d80af016e05740bc817d00da08ec83c8f83044e055c1148285002614840e48097070a035413c82ac81ab00247ac8f5b060202dc17d806d1f060a1429080af044e004c03b815d02f205f411d90790452025c1c281c901aa04ea04bc007012e2ab206ac00906020bec0368f83015e089c009827f02fa001c7838f0c80db00241808179016e0bec2be85590aa201b406a812305e604fc14582030a422a3c26b81cd039104fe004830102f20d8c179412380da0e0c15640d580da0ab4004830102fa16042be815701aa0e0c4208ae5070e045c2548a6681ab001c78680d480db0024180817d02f202dc17d8f5b1eb20bcc091803d027e05c482a8521051601b209fc009060205e417980b705f615642a8813f00120c040bc82f302460d8e01e8f5282e3113c7e9836282470024180826d024642b482a412380120c040bc82f3016e0bec2ac85510706048c09fc28b0406148409f41238b0200240ab8383060205e41798f59024613cc0b88f9c8247048c5c34387973a0514586438380120c040be81791eba113c15e8be285e7001c55682bd157509e62be82791fc204a45dc884c84f30e1c0e6c50d151505b63118638827f135c0e4813b8a0e0e1a091c57d17962bdc0a287d503be2ffc7e18ba881ab001c55982ad0b0215f40ab8aa9028a210204bc007155e2acc7868ab71552036c01b8145017e021409785b500c71ad42ee400980123dac031909516ad018e03b800902460ab404b838b01aa076c03188b3171a3014029816102762f4c83781f305e62fbc5d884f304560e540b68fb28277048c15e88b280c703540ed8009012e0e2c09182ad062a07341c1806320de07cc17982bb00ee3dac59c8b4704f20c2c09d40d580120e2c00480d500b204fc055806c827f002406a805900f616042be8f7d027e037c7a6815a87173dac0038ac705762ab21c0c071018208e401b808484f33dac59c8b47167a058c063830b1ed208a41159045168504ee83780570ece2d4c00b861c812f002409182790276246c0fb8096827709e4837805d0012048c2bf831702760ab47aa81d304aa025c00980cb00d9025e13c906f000e2b4c55f809709e62b8a1b1c59d17f50d8603d81770c650b4e0128011069909e60048063024616544594207819e051e02c806c81ab00fc03d85810afa2782031c0091ed6145a00cc0411e250026004906f00322ddc82a801716e60ef403180d482570b6c47540d596d6005c5b9805716da41bc5b48263000e2abc7d38b6302c6031c18580d503b607cc81d8f6881ab41bc5b68b6302c62da41318b6b018e0c2c02e8f5516d6005c5b9805720de2da47d38b6504562b9c815406380320024837905500c62dea04bc00715be018e267908080330024837805d000e15fc0318019158e30946028bef012e0e5427980d101aa01b401f8041007a3f7c128900515ca1fc206ac007158e07ec6164097879e3c04290401980c60c64004906f00ba001c2bf801915a630345cc8bf906c60c2c16b803d019226b41c5809718c2141c28889af1356142429f4097807a41bc02e857f07b6148413c8f0503e6094200cc06306320024837805d0afe035409580d1040e0b5c0a3806d03e6094404b801917462f24115862a84f7065c0e1420781a20c64837805d17da2e1c1858207007a01b40fd8bfe840f2e1c2c0815705a62bda095c00900c60c6406a816920de0bcc7d3805d0afe005c1e785210a4e14cc0958bff05ae051c78281db03e60734128827b06c209e41038381171603045764381818e02fc57d4361877a0e0c5ca427b80ae1cc47d88c0a84f303442be8079012a0f8c2484207814a16fc35a85b5040e2e2c5d68afb028a00dc1198084840f40147b341478b0215f42bf803f007a3f7c0218ae50772205c40f8381102104ae1e785210a4e034400b8169063241bc1798fa700ba04ac0408079017205fc0e6844f028e2e7462785d90616031c02b827b04523fd206ad06f000e2b0c06a820707b614842998ade80c7002402e80070ab2154413c806306c2) (ReplayFast.packedGroup 6 0x330c12c8d2504f300b40a2849684b3096c0f180c702be0c4407780c7019a09640a08183092e17bc01985a51d1609e413b4259819a02440498229075e09dc745861300661982117cde91b8a096c0f18311057a362c0af80c7022235840a181830bd217bc7cd85a509160b7413b41b387ae0d9a077c07300aa00ac02280470092019c6b08e1b1d1616b406c8191055216842de859701de0cec0d9422b82660654115822f018201d412c81e3061e0c446da422b8266096468080a50ece08ac33dc15d060108ae06381e3062208ac6dc8047032a01d4187822916ee1e7c64c86a51a9a033433d46a5805e1a923cfc1e3032a031c03a8311061e08a403c805500b203247b081411f1a0eec15e8d670f3705e405c47679b6a0966099825903c60c44063819500ea08b4187475f82220e5a33dc311008a079404880950282054424b8033075e0ecc61a85888caf08cc33d435b832a015403385ab1f4a18dc30285930c463fb41dd831d06b6195a099cdbf026638f20e6c1cd0d21002e0868f2100151d3e29c85888e9703340a883b1012519fe114867e8e830c94791473d804e0d2a398c5650b111af624f8421030a41840864483890611fc0869087025d096609981e304b1103e207834c8caf13040e48d3a84b304cc0528259057a35b406e850982f2043a09fc12d027e087a12cc6570266065412c8d530a1216ac80d822d0431195e0998c9f0cae376c2bb8e028caf0af432b8d6d0222354a35cc3b301291a9e15e86a68d6f0af467c46b582221abe15e8d6c8d4f2d545ab85888cdf2d5c5aa813a8267378c099866f03b607a470a80410622031c0af82590d46346c0a281830bd2400c7f8822f010a000c10c46a38192051a34dc15f0b7616fc317c183039b0c0c17c41339bc6031c0998cb70c5e031c0af831104563854023869b04521a940198e5f0d460c4402880c704b23e340c183bb0bde169413e852703991a9624b86a382821a7e06680908d37096403a8277061e184c00186608d23057c0a1802f092d1a3e0668687875e0252340c3250699073606681cc8cff420c10c4663832600c433141339bc6031c099862f9a360514188822f04b201d43178003061d19ee01b8193010a416c10c41339bc6031c064803d062208ac09946778452086e7b0821b012919d611481411ec108ae03a822b03260c3a337c1ef196d19b62c4824d808e09341db80948ccb09342c442a7854e03b2331c2190c12198680b80668caf096411580390c99194e1d885888c9b064c1548219035e17d43044643829218d2320c02d092d18f630084a08c73030401b82390c5d18d606c81708c6305ac48a430f84b20c3a1c5c263071508ee00a823a8c5f01c47e045c380e2170a194c04d065118ae0b08bb482e3098c0b8462984ba4262313cef31ddd0dee02f837a8c4705845e3462180e22e8230fc2611fe518760038f0c80cf0144033412d80e604b2044c0710111087603a821c843301d410c412f80e604ba042c07101090e2603b838886bb015c1ae413180e604c20e8c05503a10436029810c810f01c4043421f80ea087a1c6c0770719186e357867e8c2f1abc32946118d5e186a307c6af0ce9183635c863c8b371a9c2cd46078d4e187a2fac6a70be9173e35385ce8c0b1ad458e45938d6a164a300c66f0cd917f633786608bf319bc32b45f78cde19322f9c66f0c8517b633786308bcb1a6c34045e38d3619022efc69b0c5d177634d86768b3f1af42cf45d98d7a1a1a2ebc6bd0cf5174e31186908b8f188c33245c58cc617da2e0c68f0c4116fe34785ec8b2f1adc2cb45bd8d6e17ca2a2c6a50a8916de35185448b3f1a7c2a2400b8b3e002a2cdc59b0015165e2cb800a8b27164c00544978186014424b45af88ee3cda245c15f0915146e1e5851a8657159419545a380be3bfa2cec0d11e11025603c8094856315a415841d380ba074a0ecc05d03b1075602e81d483af01740eb422780fa089a112c07d044910562b3841488bf15f422f44618afa1182231c57d08c511762be845c821f016c087409380f2024a048c079012110662b384188827159c20944178ace105a157c569055d0ace2b482b28aeb15942ba45798aca15e209cc07b027104de03d8136827b01ec09e44658afa11921b2c05f06c90d9e02f836680db0de40364599800e40522b9c56b0ae516561968f1c8aef03447e14549800e2b8a28bc00715ad144e0038ad28a1f001c56543e7800e2b0a1c3c00715750e160038ab6855b001c563413b87661622099ce151e2239ca052c13b014a394c74c8dc91d0a096c03981951bea031c0998d2f045e078c188830e82673a646fa80c71b92057c742819500e6096c02a8079070a335c0f281331aca0114188830f0452033415680910b5e050435385eb03050c3e30282188267057c1878132870b01e474c8df5018e37240af8e85032a01cc12d80c9007a04446b283110286060c2f6868f0c1608641148fe3012a086e23c8154814b086c05283e704ba0e146df8c991a0237146da81e500e208bc0ca8219070e0e0a1c2c2b90709125e8368066870b01cc12e8e3d196e378c68d82d7018a0514016822f0709029605283e6891701cc06c81430259029605282b91c7907361d783ee826703140a1906d1ee1029610d813b0572097465b8dbf1bc603140b482d70616144c6ae81131cde))) (q (q (ReplayFast.packedGroup 6 0xeec01e8261032a01d402a824d123e0504841837d043208a404a84790d6a055219dc33b0d6d0e2e0ef80191a290da65cb8b99039a077c6ed433b80f20cec02c826100ea01541b482bd1ada0df41c582170b7e3dca1c5c17d1b5202dc1e383c31b5a368c29b859d07de11c4337437d84c201d42f74369807a0504051809304960af45aa8b570ca50cee0af81671ad9093602c807500f23d8405c823584520eec8144131814a034c002813104230ae46e4416982223532098c005032a029409881690422335c11a838a8423098432b82110032388a108c1950c860afc19d4169810205141cb8c9f1bea0afc0888d6c82630014130819500ea01540b481250422335c63c8c9f05ae0afc03c837d043e32340c2860b1fe2016c45e907502620eec23f8ce302f602e2108c24d1a5e0844686424d800a02941b4803d049a051a1b4c19502e20afc06c833b867604441088d52867708446b6424d84063b1a0e4c1db028d05a6052800504c2065403a8055024a05a466b8c7905ae01e410f8ff120ea0afc1dd8c8d00b602e40bd8ce3078e1c2c6734169857237d40a18d6502470444091412582d2057c6fa40a382823d840488c9f008a050c63e4005814a36fc71e80a3196e049468d83691bc6093400280d304ca39d405e802d039216b48018235010900160528dbf1c7a028c65b81251a3600146f1824d06760d8e05582fc867738f40528dbf014632dc0928d1b000a0da405e8de302be00b40288073067616ac2d685b10c0a400c2df83bb010e06141cc849d07d90cee126815f06d202f4016805100e6019c0e481db1cea0a3c11480850b6a18141e38e7102fa1a6a126c15f06d202f4016805100e60c0c24b818303b617a42df90031ce602140438229049a085c1328e750a6a098e0698292849b0e641dd80d30a7a0fba10ec53b0b11072603381db0f4100160518cb7024a346c05e802d1c7a36fc0528e5304c60b5c0e48005000216d40ed80850452034c6f1839506060a3a0e4cdbf024a0da468d4125814632dc5ef8bdd014a032c09281db03da38548298047039104be29e83f2824b02940658079014632dc6df8bdf1c7a2f746f180c3024a0004729812f006200cc0178e151cbe357482981b1849a05442c4412f8186057c0288073092e019c18185ab0b62405c7d280630b7e06140d88d8101b6188c097847d1e7e39c20d8c05b02f202e41dd8fdb04ca08bc73a412d88ea1622000c0050b56019c000800302e1001616b826300c6406c0968005043d049606180cb00a201cc0a0814320a6357470a8045032600c4048809300ce08a42d585ad0cc6406c2de8263043a06c47298129024a164c17d824b17be2f7413f858908ea11ac1da889f0676397a09dc675052904b616b81690259028e0528e3d019e028c09d8d1b1b7e378c0af814506c61e7a167c5b90b76173c2df80ed059e060a1b1c0bf03b600dc1198657010a39cc13285bb1cea16fc29a90910305084613182d706120e5209dc0a303b60294099c0cf007a051a086c2af0389028e6df8e3d1bc6028c68d80a5021a1e7a00fc01f0d9203ec0e2410d817e05140af8193006e08cc04285b90b7617d42df81af0586060a051c0a51b7e38f46f181331ca6057c067805917be2f7403c803d039a38540c980a3013a063c73882110222045c3a58d811cde036c210810d0baa3fc410c822902760252108cbdd17be073470a803d019e357401c86770c99063e0be863281472f745ef81cd1c2a01e40af80cf00b2028c0c782651cea08446ae8111022e360473780db0d7a171a108c19301b200e4154822b0b96174403185c5091608440d741cd807a033c0fe90530393091c149809509f63bea0c7c0a300f2057c0678059039a357408881171b0239bc06d818f0d7a0eec0e441cd8326057c06780d9007208ac32685cf04520d8c181828f040639ca051c07902be033c02c80730282050c7b090531aba08a470a8111022e064c6c08e6f01b6073405182651cea12342e3ce71093f05f478d448d81b6057c210849f021a17542ed8ff10b8e0874094848c839b014c10c86091fe23edc83a810d077610840e4c1c90171063e0af807300a618c43028e710bce05f4317413384c60b5c18481331a36051405f83948267209c3d1803d05ae036424581cd02e2178470a818f0006173c0fe8132904f050c3d1cd5d012f044404b439582be0e5212cc03504b11e8614b85351ce51e7e00c8e148ceb13ec2c441cd8326098c06c803902e219d432641c982fa39c2099c0ed048e0a8c0df40a58266371c72280a50392332c06a82bd1b1e37b40bc81cd1ac61d9e06e810e8d4b169c2db466187960d9a117c17900b640ba0e4c1331c8a07240ef8660839304cc6f68e451d0206546e3807304c2015405282bd1b1e08bc05d80bf1a5600f40888d6301b2050c0e48ea90cc200e4326822b0452172c04a8593075e0c7c75141c99b8e37b46b1814301b23a0403983cb0392198670e85771d5d07260ca826100aa00e411585cb0c6e164c7f6831d09820722117ce451b8e0af46c78ded02be01cc13081111ac6050c3308d2b0cae3874068822f028e0804757466182f2016403c80c904c217be02a8f908b4b400c2f4430f8082051a12cc2330c9908be01f80411ac638740a48656845700e415480ec826704cc11581e31b8a37a40af8311045e) (ReplayFast.packedGroup 6 0x140ca80990136027402a80a51bea354c16b80d9005e087c09f86090282407c2cd9053063a376c0f08fed06aa13041b28dfe810f000405280871932025c5ba8b77017600f4098803d025a2ddc5ba81cd1b72353401c809d0176193411480ec812f340405f8db4810f000400280a5010e028409180970222028a091c0a102462b442898045017604c63a580ef0b11048e0888122825b02ec0e44123817601143a586a701df092c35c40a18142065404d809d072e04b406c80ee81471adc05f86ae8143065404d809d014631f406c80a101df0b5409f40a38176028c0bc80ed05f200f413f814681db00f410d40a3807a02ec0a3820301d9025e63c80bf193d021e00280870146025c0914087800a06540008099013a02ec052808701de04c415c8d6501b2006471181df007a065402a80390c9a08ac11485cb012a18dc2c983af1fda0c7475b84c11e060c7c75f4131825a03640b88d2f017e37d2096cd53017e33c2077ccd70c6a31f2043c2b9010d028e15c8cd6814331f40a18c9e810f35940a18df48003001405280011b8a021c05081e7014634946f4815f061a09e2051c0a31ac2079c6e28bf917ee01e406580ef02a237a409690a900ce386c019866d1d1504b60af807300aa405c15e8d8b024a0eec7ed8269045e3a4a077c0a31ac2079c6e28bf917ee032c07790530122024c70d82290496064401890a90b5a16f415e81af1b160a8c06e812d0211028e0f38dc501b200bc03385ad0b420a9c0f3802f00ce16b42de81410292349406580ef20a6024470d8229032240b2043c001000a02946618087198604c4051813302220af46c541339b8a34941da81451bd104c60988133198504c666180a384063a42043c1df010d0286000800505723a12043c0191c35007e06c822a80030014052801f0002021c0508d0103ce00b4130819500ce16ac80d821f05ba0862050c1e70196021c5ba80070142028c2d590a900ce36e4019802f20a637340d88d4c8147032c03c82610c6e3fb415e8db51ace05940928dd307b60f5c6eb84c51ba102860658079014216ac2f390a91b72414c6da814103060c0c82c81ff1ba90286130807500aa18141dd82bd024a359a043c67b03ce021c7ac819504c2028410c8f7b04521adc35780a304f20da4181828f03fe03b615e8daa8147098403a8031046633e468680db06b5021e0f380790196098402a8075010e16ac30283bb024a065480d8219045216c42df80070d5e028c0768216814701e406583bb024a0114048814103060c0c14a82f902fa028a092c05b0f35028e0228b1702a202540a084fb0b122e5c5aa8c59030a036c241408783ce42a4065800700ce00ac01980870146414c1238095052611e427d85890ad20702051c07904c2065403a805506d2376c02d817901720df41dd8141123e19fc04840878196021c829824703fe025423c80071daa31743364087819601e41b48ddb00b605e41be814105f209fc0484001800208440024001814a034c00f800503ce04940528005003e09840ca807500aa0004050821f05ae34bc01680670b5616b42d88605200616fc1dd8df5028a021c0c28399093a0fc429e8ec68143098403a80550c123fc480b901f20ea019c7f683bb006600b41ab84c11a6a125469d4001814a001400f80a1000e09840008c23014637d40768d65008a024404a8151027503b606c8691005e050c03385ad0b420b0c07640a18606028415c8d2f04f237d2050c30304c200046fa86911aca028c050400184c2065403a805505ae000410f81410c123fc48299017203e41d485480671fda0eec0198357098238a424a8e2e814708a412386631c4502866118007008a024404a814102a2125c2c48033076e3ada00fc005014a04c400f8c9901460af46b38169014205e4067805904c236d40b28dd3046a04440b580b91e360f5c6eb8dd1098a187c7f682290c060cec1494235840637520b4c179019e0164130819500aa36d40b481111a9a05ac1be814102960934680416b9a9a36d403c8d0102a6052c36441699b6a033c0bc805904c2065403a805503fa36e40b480b906fa0eec0a09075049a3fc46808233043105a603c8d0104b205a2051c1df003236e200fc0d304c2065403a805502d60af4646805b02f2327c0af801f03b6077c6548ce5014631e40a2823503060c0c1bf42358bd23fc416740a380f2416482980b9060605047c7401f82d6327c0af8261057a32340bc805b014631e40a2865706fa32a4007801f03fe3392051c15f04c2065403a805500f20df405c823501450cee2e985270a310b3e23f821882d709840b5808106760e2c32b839502220b3c0af80191bb50b3e13086570032076c6ed8d5701b200d471a82cf010a11fe11481ca872b11fc6ed815f072911fe0fe8111076b054c3ed439582f201646ed837d0222054c36482031c690e2e040875e8677098419d865700320da200fc6c9003e054a1b4c2bd1aed0cee0a286ae842f0af46a4416b867605ac1c5816b1a1a057c0bc80590ebe0df408881530d92080c6a1416b82f20164130819500ea015403c80b9077605ac0ed836902be093448f82170282420c2df8183162a08620b5c05902f201e405c83bb04c20e540af816b1c023c6c1eb8e051bfe131430f8fed0452180c2e985190a4e0a4c1018e02872b01640bc80790172)) (q (ReplayFast.packedGroup 6 0x1f840dc82c90f9914660d282e505d6268c47581b910ee26a40e784ab0a3e19c42eb8359099511562428f40856f204c17289a0813b155c794810306ae03a422a82eb05be027415b851911de156e3b583b48a330d5c08185571e52115417582df013a0adc0d2831b01d209b4142876b076a272428c851e8a830aec6c1451f895612ea28cc6790ce617dc34a8395139a1236286852a872b0fdc2178408856f06944dc88ed090a26f425584bb0ce2142c824858d05da143418a82851381027622a82df05d6155c79481a502060d5c04e82b7137a12ac25d8317063619c417682850a1611fc4e042b786ae155c794845505be0bac04e81b90ad606dc0ea85470aa20e544e3831b056e09241fc858908ce271223fc50d0b1d027647984490af60c5c18d8301015602721cac3f7037206dc0ea82b7834a0c5c18d8285060202dc0bc8523072a21f44eb89dd039e143420782b71b1111562ab8f29034a040c1c5835701d215ac18b831b05da0c0405b817d02f20e5423f82dd091a146441983f7053a115228cc2dd05da0ed43f2848503720a143e88f57106e148c27bc1cf0a1a39f2246c1a50fce06e414287d3107220f40e7848b8956143425d84c90907175c338447f902a204c1da8818872b11241ca857a876b0fdc1da44598d7e12ac33984ba88ab210c207c4ab1ff90d5e2b5855706ae0b6416f82dd081e0e2c08187ef105a20ec41a829d07ee115222bc6010d891156423831b04da0a1442588490a0e12b4352852a881f0b6c16f82d901d2252c4b9880701fa0bdc18b896507ee0c040be839d130a0ed6217904908120e9632486c0873b11241cbc47309510d5e2b58397126e0ba4170881d06ae26aa1cbc56b074a040c4df435786ae15ac4e580e901fa0c5c4df82ed07ee102432586450bc6142c1ce859086af15ac3a28749085a0e5c1ab893713b20ba4170881d135611cc1d44331876a26fc2238330876b0e9449b82e905ce0b8440e88f71356022e18b831b050609fc180817502f2054c08c808b028d0e962ab82af072e272c1fb80e90812192c32285e30a160e742c882ed05ea0c5c4d5439d9396151c2a8855508f6122424289cf13b2119c22e858906f20e944da833d07350e5e4e58557067610c44df43958aee047a1c5c0fb055d065623b819486af10b44e5842f137e0cc408180fd06ad0cc62aa8415066211dc1abc93705d2207219dc103055d0cc62ab82ae851f11bc2c4425981be04da115c5070b1d060e12c818304561e7414787c5066211243d64331885a01cc03b8481063f072411ac65b039505c634685f302e108ae236857d051e1f142b282350f86162427e822a846b11b42be828f0f8a15942c4823502e20d5c3bb423580ee01d431d85d90469060e039807700e20e2c3d6831f03061e1c23a84690eee0cc43ce431f872a0a3c3e2839707160c7c383828f0f8a159419d879d0afa162427f84fd07d50e2e363806f073a0e2c38382e30eca0ea6254818f8636063c18b438b8f720e7414787c50aca01dc038838b0b1213fc3bb87bf06d30cfc1b4438b872a156c1c5841306821e1a1cec46f03061e1a1cbc7870826155479a43958f720cdc1c5c7bf095a05a425c837f8c1e1a2a19dc07300ee0cec0a8431f863e0b9c391431f863e0bac07d86da86a306947944347868e00541a8437d874e0faa1b4c39d042205a21adc0cd01290d561d4832706910c7e18f878703060a3c3e2856500e601dc1aa81510f3a15f42c4831f0f0e01dc038836906af13fc1154355863e1e1c19dc33b06b619720c1c3550f5a060c238865d0eee192419e835686ab01cc03b807106aa05443ce846b06d31ddc19e839d0c7e0d6e32483579e561e4a1aac07700e2197c2f183550f3a11ac3bb833d07390d5632e864908760fe4203833b86821ee218fc07300ee01c4186879d063e11d423787770f5a0cc60e4865f0bc60e7a18fc4150aaa0a3c79a87c4851f0a3c21c8792861b11a41fe8414851f06fc3dc8689051d0b5e32386730972150420342d589121162167c3fd082d0a9e047815a851f05a43df42598db60b7c3a3424d8ad2162211ac2170f7d08ae38382dd0e8d087e204821b8bee1acc2b742178a0e13da108c5d90c7507363238485039719a425041c9890211520dfc6ab0add06c608382b0832b03f420a418380e601dc233846f03050616142831a83071e740a8878682e301dc038839e82d301dc03a816882d7041c1594169895a13e20a8c3f908ad04fe03b83c10c0904ee00881be826711ac23141318bca16da096c1830b4a0212091c049012503be239815a81db00f404940a58a6e0f3c28f40a382e6038409b40a189fe0ee204ec1ff0395026633a8292812f039c09b40878616058c24b40638382070c14f82ae80730134207401f88ee1622002c331065e158a000c001010e001466180c31bd100160438001000a02946f4801f017e34945fb80bb007a03bc5fc8098803f37a46e28d610032050c70d8039003e0aa42e585d100c6171424581df03220b740d740878002021c06180971b6902663a58588812f000404380bd0186343400080870186001c05d80a5012e01145cb8130812f00040438005014a025c0f380790186065404c809d017601546a980d9005e1abc0bc822f06f638146ff84c51fda187c2fd82290b2e0c7c6fd80490d0d025e00080870186) (ReplayFast.packedGroup 6 0x39aa353c3590dc91a961ac869b8682397234cc01b001a0d3402c86990f0a1edc375834103c6079c663469980b21a6426283590dca078c0f38cd08d331a6437286e30dd20fdc1a08f4106e6177c32a469980be01640f181e71991072e33781ca8d23193c3334603816a02a4301468d88da056a343c19104d207420cfc19f03a50396072810e8cff15a478c43ff87fe0d2a33dc3410cef12b425c4675867e12e2337c43b0cdb0d0416b46638d2a14ba32fc15702aa011404a465b89fe023c12946578c1e1a5a329c27f063519362b08f288c8713cc726463f8576383a31acd9f05723622319cd9f0c630af472d462f8352188e6ba82bd1c21187e29e831a84f3057c13c460b8ad615d2304cd9b057a395a301c53307e517d62248f348be7142c2c745ef868a12e22a2c5450bee101a2f3c341080d178e05785e186020c5a2edc3f90811175601680668ba706a428f45bb895a12ea2dcc1b904a905262dd85b91aa2052468545bb8b7636ca2e8c0190635173e00e800f0ad2159c08445cb9b9637dc0a28d308b8f01e403d847302ad16ee6a5814b19fd16e60a1814519dd16de0a48d0e8b6b065c0f881d48ac7012404a41a391460cfc44c41a18342068c2b1435d877a0c8c1ae909b07190cc606d83308b4b07840c881ae8b3b03fc159459787b20d9a2adc53d07960fba28cc519199e079c725451983c607bc65e44f78a5612362d386b0882313cc1c44357a0ce0212073c0e71e8d0cc60298fac854f02b429040e182e60384087409d88f20a9a045c557013a0abc19882df05b60b741ab84110b2e200c04588de88230b6c16f82d90aae0abc2b585551296250c3fc894708e60bdc14e84490952105423d89410b220fdc4a686bf09661a821abc09d0aae0abc19882d905be0b6c16e856b0a8e15441ab894b12861fe446a848505ee412436286010822162427e8518882311dc208894086af0b7416d82df06ae156c3ef435785be0b6c04588070ffe0bdc82486c30b4e0c6c1368285091a202a198c357066213da1abc09d06ae165c2ab82af066224ca2cbc4490236164e7bd831689ef0d5c2ab809d055e0ba427b808b0b3a206227bc2e705d21bdc37d85b90fc2063c1ce433186ae027419882e905ce13dc3f0855b862e0c04055817502f205540a9811908f200f404a44f786620ba41ab809d01160c6c13f85a486630d5c2b5809d0662155c157892f090a156c27b87f705d6234c2cb8315050a164c49d86930a1a16d22cbc7f705d6234c17690490d86169c18d859384da0a14246893a89ef121418b82ed20921b1430084f68ab7155c04e82af125e12141ab856b0662151c2a885890b26234c17587f7062e130e821815486af15ac04e83310aae0abc2a3855106ae0b8c17282e111a61fdc49782f5098624cc24290490d8a18042c9858909ef11dc208892c8987155c04e82af06ae0b8417287f705c6234c2b583310a8e1544239839d0b1211ec2c943578aae0274157892909860d5c4d344c385ce23ac174880f134615ac19885470aa2121427b858d0d8a1804261858909fa103c4d744f78a2226b2261c4771342104621784a086af155c04e82af12520b9c47582e9101e15ac19885470aa211cc2c484fd0ab50276074835709ee1044261809d05d20b8440789a3135e03f428689a10b6e165c4d345b7872a121432285b58a1616322cbc35709ee1044261809d05c2156e4d7850d05d2203c1ce847b0d590276261809d09ee10441ab80e90a8e1544497893b12520bd428682e305ca163c46987f70d7e03f4323892d072a0fdc499840b08e6162427f892b068a24d2261c09d09ee104407485470aa2130c497892905ea0b8c17288d30fee13f407e8589125a11cc1da8932898713dc208835701d2151c2a882e905ce0b8440788eb134603f427e829b134216241fb846d08e626944d3847d072a10bc322850b0c9e167c2c684c3084d104627b809d06ae03a420880fd062e0c6c176826d060205f41ce8597050a16d42db855b0b7324cc17388f28b6f23bc173892e8b6b24b417388ec8b2f165c4e689c10ab62772208c4f706ae03a420882e905ce20543f0859d103212142ad8813088e15ec207882109ce169616287cc882313dc04e80e9125e1fdc17588d3082224b42ad89330b3b0c5c18d8283050a0c0405b817d0b3a1686224857a8b3b15c42cdc4a908e20fba208c09d09ee24bc388870d06ae151c2a88447075224cc24284110b12164e27e840f127510464978933090a11a423a8411092224ac49a8435067e3b5a27bc09d06ae0b7c16d859309ee03f422386cf0ffe1b2c17b829d0752200c82486bf0ce6166c234880107f61a8425588048b37155420983371012201425984b8875311bc1d444f786ae02742c982dd05b60b7c07484f70fbe1ffc3fe82f7076a200c224831706360a0c13f830102f2047c01f814689ef0d5c04e859301d20c5c18d8301016e05f41ce82db05ba0bb427b88df11b60ed446c44f784da0bb42b5828504fe148c0eb84f70b2e25da27bc59b076a13da2cdc9890b2f143434c44f792c225a4432848509ed164e16e82db05be0b6407485470aa223543fc894305ee03f44a083b5128e11242398589095213f423d8519929e103e28686ac813b0d5c2ab838b02063ca40d2809d0a320b6416f8823104a0a741fb840f1055146628c880f05c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b424c4af5816e0fb2578c69d09410fc605b83f095db1a5c295448d891a14ba1e9c3d307252ba61e4839295cf10ec0e6c1cd1e552b9619e843b1e761d2a571c4850f851a76300869c95bf175c34949e1867a3caa4eec9e113ba254245dc2cb11752b6e16288a895af11044fc4ad395a6262c21d896a95a7110421f896094eb0b0c16288969497016402d811e948b291421d844114952916522843f14e92ab6070811a948b291421c8a5694eb10c453a4a4b886a292a229c47701fa111c5568414846b114c23e823491b7236c1718942959f148426a496d890a12044b6484d909a2542430c86105c6213a565c0cb0525124e056849282b301ec03c8158958f11f411a84508c7b10d431e4ac381fa056a55fc3cf07e52aee1638a8e956f136c26b83d91e452ace272832a955f0d643864aad8aaa3d12554c4fb0e6120fe240883e95270bd48244a8f85862892545c04501960242541c489090229d253cc2c31439201e47182eb100d247e174891e90b306b442c4a6d891229b2537c72f1019286622283a893d70fdc4f3c341080d179e21d85e68feb0b9c3fa49e185c227822c6c5110b1927961a282d6936b0b344364407936a192c20349e185ce242a4eec2e311d1274e1708a2c939f151c2a584d48ffb236417587fc8bef17dc33c480585d620124e6c29b0b3d272e0e78e188f7312cc28887b8939310e452449c58c02121425049bd8c9e26e615d8428936f22f433d49b58bba19da4d2c4e70ae9261617387e4923f0b9c3f6491b901e25ac1618a02901f0b1c40749158a22252a3e4c9150f92203248ac2e505d22542477c0cd012522f677c856e8bef17dc20648bb859a2182459cf311329228e549842f14f122661a28ea4909b0b2443a470f99fe341c2c58d048d9b1b3417482db0da11b3636682df0e1d21262b584de908702dc17f483f890a298a41dc2cb129920d616387708fcf02dc3f3482d85c220b2419c93305b2251a416c2db1361209e1fb8a04903b0b2c4a5480f85962502405c2cb129120261658946900312244b7477585be2002351c7750d45200e0ef84c88ff317dc33c47ef87aa1f9e113802720411f261708830860b0c1429547c787aa14823e2c6950a511f0e286858c8f7f122453747bd809e0d323bdc77b023d1eee166885e8f730d6426347a181d60e523bcc3411e551dd616d82e9103d0dfe1bf84ba8dd31ba437b472b81be0422384c94f0596267a36bc71d05d21b5a381c2db05d20b8440746f78ff20b7c49446f3926a0b7c40246e985ca0b643fb46a392720b7c404462982f6043a044c0370111172602a85c88c4b1ba437b45a5806216922adc0d30ab50b561fd82d48c43031c3144369817a18820c1c0730afa01dc5bb83d116e601d45b4906f16ce18945be85590aa2060a0b8c03d0d4505a60b881690de5060e26284df030505a6173870902d201dc038872b06d21c0a395c16900ee01c427e83690f751c263e384fd0e1105c6379817105b61d32345c26d063105c6345817102d305a43ba84ff05ce1c0a345c07700ea085a0b4c2e70d1613fc0b487088e4f14bc38bc26d06351a2e3bc816982d212b4345860f054a12ea379c72b0e2e1bcc38f872702d212b43d0868a8e2f01dc03884ff0e2d1e86307823709751cae03b80710f421cac27d87178e4e1c5c1b4871e8f431c9c3d087270d121a54283852a8f6f12ac33a47ad89ca182a3d1c4ad0ce91e860b4871e8f3f065c0ea479d8abe136a3cdc1f11ead1dee3b38120856f0adc16c82df10451d1616c82df10491cbe17482eb11d11b7639787bd0dba1dec0758345164516de3a285b71b6d1e4e23784148f23033c14b4357805a0d5a3c3c6570a5503b606480ec896f12dc0144785864a168a3bec19b04490d5e05e835700cd1dde06180668ecb1d943bb87df03561fb23bbc1a7035220123b2c7c90fb206b43e5421388e61b3a06dc07301b6059c10944378eca1e0c21b877c8ecb10f4219878c8ebf11e40ad447588ea105a3a5c3f9080d1d262b3844a894f129c2c44747829604b605f812c8e8b052c0a18d028e470d042188ed08b9301c412d80c10b91022611c80888e1b143426347078a1a0bd42c746f79da60dc477146e986da0dbc76c46e584c23fb2371c2391ecd1b6e66f836b19b91b3e27e85888d9705840c545538ace0d32289c06d0a2513762b48efa89b313742a984d88663059c19846b786820fdc35b8f408d8f12ac25c4699887610c43c646678f56073c373412f80ba016c02c8699025e323c15e8cba825f199c79a86670d3202d4054856b0af604bc36386c989ce0fca363c6e50dd60d64363412f816a02a402e81e703de04bc7244699816a02cc24c46678d92199c05a80b300be017402c84990d96139c34c8cbb1cd214f472481ef0d4d1a6633386c90d96139c260842d0c0614f422386988d9702d405483f28d93199c05a80b3088e126405a80a900ba016c00d800d07e613843c287b7069a0d0473182bd1b41199e30580b3016a1264216805d00b61b1c36482ff0c121b2c1ac86668d970bd43b146c9816602d424c86c7085a15d42b586c9062d199e05980b5093201743c687910942199c285858d098a39ea364c2ed0d920d6435e878c8d931af43d546c780be017402d8da5057a39a235ec5910c7a1b1235cc46d0b111ade79684068d6b017c02e86af86b2) (ReplayFast.packedGroup 6 0x151c2b284f109d207e426f4bd3822a31925e8c27f02e10da68338368979f137c27447498aca1d225a4c36d186d2cfe59f8bd1057a2d225e5c53509e12cfe15d82b9167d2b6e2b285670ad22f2c56d896a97970b1c2b3856917930b34432427da09e09f25e3c44111412f0e2b2856910991d960a58764833315a402081c5033207042c181710032094a5dec53d09e12ee61d380cd07920fba5dacf85097109a6134825b18312ec60c8825b03a12eb61b78c3097530ebc1a34123875e048a490c58502fa12a2451c5650ace29120d6c5690aca159c5698921035a228c52c4ba780861a025d1c5670d012e860b88120803f159c00f419f833e137a0cec1d3033a3ca20dfc2d7037d1cf6009873c973b0a7c7944b0d83da07bc58684be9733014402980571915059e0b3815f190518e6185825d0c712e5e2c381568817159c2be840a96370fdc8248485085e2c6a064c03d01912e56023835a972319ec21f88bc971b3a941fb8f2e882f11dc20b494785ee26aa42ec85d03be07a4725485d9c3e078c70c484989ce15ea40cccf31a9e05146aa47eb804a043a3d8c8c910ea06b442e41a7834e06a44c9461580621ec20c4c1890b7e18523d9c567051d0d2e010834a80cf406403347b183d6019a3d7c0d307dd1eae05580b707dd04de0bb81368f4f01d40398cfc8f1b033c18d4787857235c22cfc2bd0b3d1e0e16482c5128d066e0cd81d28e3b0b2c163893e838f013c0e3471796be00a407982ae8dcf15f423687308caf14a432b84b88daf040c15946c98aae3ca2352c4590d161a9235ac8bd097d1a9628687870a3d131e24582b908b104c609884c68d3720a43eb869b04fe1fac16e88188d370c6c41446998bca1b0a22cc45908fd199e283831705da08ac36185a70e2d180e51982c3133104be323862c801b00343b8812f090a1d62213c3f7084d167e15d8e50886f017c02e805b1b3e35f42628d94881711a42c4421f85760ae46c2400d801a1e3208ec2990b3d003600687b3023a0b1c38e411d823a003402d80590232040c225411d801a1ecc02d8059023a03a4205821f0f05102e02d8059023a040c07e86d6801b102c006878c8817102c02f805d00b635fc21b8d86801b102c097805f00ba10942108e67088e1e0c02f805d003600343d3834d0d35102e15e840b0dce180c02e8059041602d405980a900b60ae41f9828b05fe3672301c40b0dce02d405486c8886f102c37384e50f560d643c6440b859a1ecc0ed805f00ba0b1438e878d0816155c2b5833b0f56199c3c183590d6a1a642b88e6688170b343d9878d0816076c02f805d003600342ba8f4509c21e0c1a687ab0cce1a943d3421f886e0fdc10f440b8f62102c30587ae8817180c20547b1881602d4291440b8f62102c3d7c2cd0f65102e02f805d171a21242b587a70abe3cd43d7878d058a1c7422382af0f0603a41fb834108152e36097805f00ba016c3d5850d172236245c68e6c972304bc02f805b00b2079c6498ce1171b10943c640a1811e0282044c0c1011117fe2ff85b10007019c00181d085070a0c05c4b8b83723ca21a4c04d06912e1e0d284be970b11143c94b81888a12a25bec4810b212d2e05b8520957701e403f83b8950f189467440c981920252541cb4b1d360c446fb480995762022200c3fd08023d1a4f6ca8313da2a1a5bdc22704a92de616c88d2967b10fc59e4b77a0620f9a5b4c07f16d12dd607d815a96e70f9c818800888c311845b8c3cd09312db624c846095eb02ac57a4b1996320c5a5b5c1751e8d04ee011813a96d30c9c01448f385ce0b6c4794b67850a095a10cc4f304311c0601380230afa3d1c38080b7204a00225b2c561055d2d8e1f1835a8663109419846b98afa1ae209ac13508bd2d86454843b118926c617a89b081ef03dc0144b5f853e0a84014468f80921a3a490c9210876244a5adc17b023d2d5e1e683ec94d70bd417b887693630bdc4d849ed890a29aa48ac915129927a64f6851113d12d5621d843512b92d4e07d82b2969f2b4c1618ad7140610ec5124ad7887e2b5a5a5c307061237ba360c2f71341184630886c0968f11cc39840a188f20282572c46d08b929d62408ae4909b22ec53a884c91770b1c45d4b43887225d25a0c2c312b9243621f84391219272621f89c8967b10e44fa4b3981c2055227cc20f09f12cd6239858889f30de427c4b33835a06ac42e4b078aae3cd21eac3d5160d1a2e176868a965b0b2c163894c962f2c5c794482787f2209a27bc50709ee15ba594cd371c551c5e38b852a964f179432a422d8a0a08b2590c3e507ba02e258fc2c712f9202e163880a846308c42b74b1d85761642356c5070d5912de25a84b692df10e44b741c3804e070a58dcf2508511dae3b59048962f06d40dd8028962b0b2c44549f38596221a4adc95b13e52a3e547898a96270b2c16389449217242c16188e892b70b0c4ad4a7994f2260a118c9e50d5508b611686950ce61a242dd823109e92c462b78ef90b750dfe33986470b760dfc20445f38be61a4a046c08d0ebd2c1e03f8b0690b306ac42c41cb8876072a554c47915510dfe07481a5056109ee025827a845b12b4295822d046e0dfc27a4a698902121453444f5895a13d2586c6570a5d1f1633787c496130fe420344c9839e1322205c40b0ff219da581c43b13cd2bfe3fc84be95f7)) (q (ReplayFast.packedGroup 6 0x82c6ce8533086d082e006876301660be402f805d123e167a006c00d00be017402c82cd0dbe138c105853709b10036059805f00ba016c3b88759001a15ac17f876306b230d62cf8d95057235fa006c7710bea003248fc3590eb1201648f880511c1309e5508ece97f338fc0f38cc48677040c159833b05420c6c00c81190a120c5a5c0c1f5179d2d9e47a82eb10352d0e0aa8b1382b62b8e0708c2692f711dc20c496d8b0e056a4abc963067a255a400c96d100225ea565c2db11d907ce8218008832f065c0f981d2954b01c403b8d008643425c1904aa380ea01c403b8d2494f311bc20c4a1194f22844166888894f30b2c16488b494830fec4fb487786120c446c64405880a100c014409f85ca0b7c04f8876947728ec46482c9145928ee16682cb111d27564ea82c9059a20c24eac7dd05961f3a456c433087a22b2308c611058127160f6877682cf059c64a8161190126760dc82b2812f05d404b499b818a014412f83c50fd1265651d8341148118fe15e863e931f3b7474684f31da91f8615e8d9c80c70b6c3f040418082018a4c3c2eb11d925d60bc831720d1259e0a9868d0ce9256e06983f292b301d40388d22929b155c2af84d6927310c4795812f06e521c60448fbf1fc90d2e007834a8a2b0bdc28a45d5817a175238ec71d12b5153e2ab854f10e1239616389909167038c28448718aba15840d0483b85ee16423fcc2c7000d1ece4ea82db13051e9e50882e112f11cf621889c482670e3c0994729847a2b2a392c22917f11b8e03c903e8dbb017484946b589fa2d9a351c0710f4d19d60b98f6e8247033409146518ad21b7231ec4fd16f5036e02980da8c432c4c53c456381821b8a221c175212506fe1a2843d037d001e003906312990fd624286bc803f13f400f41c786b212ac0e784ca800f071c4ce8007130e25d424283f4838f25d40038987090a110c0e3453985120c6a24dc3411719123e1ac84851719110e0c28938851f13f4142862116cd071e4cd8007130e071c3628ae3132a0fa4223898f0396259a0e3c0070c7a261a003c007051e17d44ce400792ea0a3c4ce81c708f6001c4cd856b132a0d64616898e8817102c3bc43a988de110c072c0e50ece1052147c9750752259c219828f10750ea622287250e520b2c1d4894c838f071c4a682f5000e266c2f9850d132a123c4ce844907d1123e41d81c7838e12a42168449133a0a3e2b786b10b4e001c393899a838f11cc351418989561322003c189000e26720c4c449038d001e003846f08e2259c4ac843f051d001e0c484a9085a15bc35885df091e263c1f18959067e08c41bb8967000e1eca247c4fb131e256435a8587031212a2205c7f909710fa62b58f3487c311bc5c0418987c625640c489670a720fa44ce828f8462263a0c4c56707c606241f0848f02fa2ba4004828e87c306241f0840b093514e61f48b4313390fa67988975038e110c4b383f7085a11ec4ca8f410ca2191c3bc898e838f263c4ba81c707c625620e3c573132a0d6425586750ce2175c265857b09ce073c438418988f613ec27e898f12b223944ba8189133a0cfc45985730a760fa429c899503660d647698ead0ac61cf469f81c7047238ca459c33f085a110c4b38b8d06b222ca0c4c97509f625644c781890d6b10b4118844512cd06264c784fd11ca13ec4ac849d0a4e14ec29c833f08720bac35a8ef51d6238240d480c7031128e621f82309273239416e89388e131c2416182c714712a865508aa30a222a92550c5070a1a2a82619c07100a23f2a616c4ab0f861c3634c870c8be717cc29446578a1a195a583cb071e5117be25585ee984f032408c4a3d853a1a82310c1c1038a13f483d4189831218823f1c341067e28f2133c2670fc60b643f0426785c6099a190c3c10641226e61381a3113530a60028f2283470cf40d14c278682068a612cfff0ced2a3e0fb81d484fb03143bb831104f923be06f8138808b0114477480990122a3a611c60903ce077c6554c21804e089260dc4fb1ded2a0627f825687270f241d3839294cb29942428a80950b29a454246578956195a60bc3371179304e2828528913310cc44c4b87866e2e1a606c8df05ba24ca59ccb390231302e2ab838a8c7305f424c45c5829618e2208c17502a50c8619084108b6717142d9426181a20982602c0d3205d08661328218834306841134c01816e02ac1f94615818a18525ffc10b023109867818015028d07460c9826103c207425fdc059019e02e21c1c16304ba1812185c38303130c2c0b1818897bf13f41408bde97f304ac16e82e312512fde17a82f71351251e17a894697eb0bd417b88ea87870bdc4d34355940620c40758950826b11b409a412b85c20b9c0954331878601d41328330809301242b383548213159c5d4404d809a0422021c043028d2f0e140828517851c460248ba28c1338640f68cbc843f087c30443a5874a1d2a37dc44909211bd637d871105ba1bd25f8c0fb02b120661fb8433081116e603c807d0b7116de2db88188df70b6c17386fa96db02c4057807f00f62db25f7c4ff1df52fb62ab855f09a91e762ab879c97d7045c1574be7995a13cc65f445d83722d4a09bc4fd0e6104ce0128403026604dc22e48bd917a19da5f1c0cb01252f7e0dc825080cf019c0c64bdd82e204625edc5650ace112c0904bd78a96) (ReplayFast.packedGroup 6 0x1fc43f685bb0d4e06945a9812a823b05ac56b856f0d5604740d88a08823b15b40b582cd0fe62b5c2b786ab0c8e1aa4163839501d21fb408e87e48fe7246c44380fb133a23b23f8c64701d203ec1638941072a250a0d8c9f113ca27d20b5cef30ade1aac344867301fa15b43f684ad162219dc0b581a5066e04ac0d887a30e391fb62b687051016267451d416b91d605aa3f4c4691e510a1e27e82870a9e09423f2c943127e22644a0474585b226fa353cb11095a22f40d283370361194607182ae870715941c14603888a063a2e7c2dd106913e601889c4826711ac09944c380e62a92257c0510fd1019e06180668707173c328427d83de09f20d1c3990345031e06383828617031c185425984b2180a0d8c1b109f2028219cc339095e12e20fec1fd032a0cec2b686a709862912353c1fd032a0cec7a1865311c21fca0fec195067615b4353838b01f62d4c261844b0242046c0fe88b30625130e07d831708e6130a353c19506761d1417586a7136e1fb23a2c65303291a9e35382df130d1a9e40982dd0fc90bae35382eb05ba207a353c8f905be1fc20cac83d085a1a9c09e838b0ac2065459e82e312191a9e0dc845d0dae10fc15b437f8e8a1a9c1bf483d907a04f44838b5311ce1c1241ec1b908ba1b5c48182b7136e20f2476c8ed11fe0b744d048ed85c60b64476411d895a0472414c82905be269a1bfc745134504761fb811d06fd241e484890705ba26b2484c2e305b223e2482c8ff05d6208a481c903105f26b416f882e92070b9416c881e91f73b6c773836d19d523de11381b091eb15745c5456380e2158a475cb870035239e0d28b1091c3199c4e448d582062d945c248d3876e03ba430ca4113e9061e234818690a721cc16d888290a3218417382e110a520fe41f88d905ba24b241fc2e715951fb65b382dd05be1fb241ec83d10360b944d447878f0e208649d82dd11cd1fce41f882105ba1fca41fc2df05d623ea41ec2d905be20aa0c3c4e10046061a40ec91105ba27023fbc17d06011f8618b81798ef605e408f47df837616723e0c8d30fbe0b743fb47039d4a20f2375c83f0dd51ba638186e88ddf1bbc17182d911ed1c163f087048f7f299424087be8e271c4c428882a84b30b1c40e4105812e05d412c82ae81ef04140dd81b501ed041679482b3020a11a2392c7c1126a0b7447040f788d203dc157412b82561c945bc88d491a70bac16f88d28f2b009427047938f261e52456c47701fa2d0a440cae302a921ae0bb849890a30bac481484f909e0b6417188fa909f242416e89ae906b0bac17387f68fb7220416f87da902b10e421f8a468fc30b6417188f48c6315a41c580fb16a6157431847c185b60b9c47a404b808e012c0ad479591c60b7449b479385ce0b6c47b478785ce0b6c47d47719e9e04823b6c48917191d8e05582928eb322b45e34753854e2afa390cd471bb205147034717911a0b84435471385c63cf2382c90305ba26a2377c90505ba26aa376c3b5163603a45ff426788ce162209ec267027a0b7c17588ea8dd729b453f46df8236047c01f8f068db31b6417382db10a11b6642f82dd109d1b4e42c8868892702ac24946bb81562bea353c2e5102918fe0c087d28c6b12640bb8462827b0b9413340df81be04f2319c2c715a518c6077821318362e52311c08f08f2055a2ecc4fb09b90e5e23887aa831f171c0c7839689eb11cc0aa867502350ffe238867e820f19c42ec84f4813711dc083809b12f61e4c02783fe8403080459c45a782ea1eac1d98b96880b05d40aa400d801a1012221c00d0885063e006818e896f003425b459f801a3eea291c00d18090a0e006828289c3003438b449f801a2da2234c00d16bd10de0068b20882f003450c440b801a127a1b0c00d06c10be600686ba8173003405c4029801a00a2177c5a70e4d0b3e0f78cb284e713fc39841b189fe023c12a418d819a0fba0c3c00d162d03de006810501ed02d631f87871ae502ce1a08622815311c4126409b820e06c42b08414801b003405985e080bf077455c405d831a026c0c3405b868212ac205405988d20b3a01cc08f1501006e0838b65082d003600682cb001a02a452580b305f21d4c177805f0c6a0db402e805b00b2006c01c811880bb017402d86df1b2502a600680b301520bfc05a84e109ce0bd402f82c90d4e1baa05ac0b305fe003417a80a9016a0b2427286ef04e6140c2f9405f80be017402d86d284e7017402d86ed0a0e18ca05ac0b305fe003417a80a9016a017c02e852304e61f0421b859f06b21e52139c4eb001a0bd4161805d00b6016431887210db208140dc870504e6363415e8e408db313ac00681ff16a60b9436c463180ba18c236fc2bd1c9d18c62868631086d1b4e2cf8d948c6b017402d805919620af464440a9816602a2006c0b3001a02a617f8c390fc1003600680a9106a1c4a006c6d309ca1d8c006876d016a02cc02f805d00b60bfc29187590a1a0d642cf86348da702a438982c50dbd02a600680b501521b4c36f8c47059a1dc422483f2988f1b4c6234c4b83c6329a623cc47001a1cce27886fd87d213aa369c6d303721bf416e87328da71ccc5a982df0da5311e00680a900ba016436f82970a31311627e824c9873017402d891f85760ae46c347e180ba016c105c7e11cb10036059805b001a1d8c39982f905ee))) (q (q (ReplayFast.packedGroup 6 0x30c30585b50ada414c1468317030a088418182a3000205d4477844d00f602e41dd853706c219841ef859f173201941a4831d017a32f415e8c90817b02f40f382d10b8216c42ea82bd19f502f65518d1f1cf6379c7398e3f1cfe02f40b284f3071a0994617406580ca1aa465e846f19ba337c676833d03f9019603281e71136263c7698edd098a232a032ce6506da39aa000c0990636030c30585b50aea15442b69053062e0614110830104c60c5c80585250fee0c0c2b482a3043a2bd423583a3075601940dd86a9000223ec0798c9a8377079c0dd87da80cb092403286a9197603cc65b406580ca0b442e085b10baa347a032cbf900ca23ec6c38e7f066239aa14cc5d1056600fc7a1882684ef0eac1a34263a0160d9a124cdbd1b760db464b41fd898a265206ac1e303ce03520dac79b03de190a0cfc19f03c6079c666419f997207bc72340a9815232e2082c105057a0ae46cc41058a823952061c61f0133030c04c8771033e0c6c18b8019019e3ca41598271116600fc08b8147040606d2061c0c30ca604120cfc9c908722982061c0c30fc1041604c82ea818704141598f2901860414794829f0aae02642ba81d31846067c46840c38aae15742b084eb09e20c5c04b831b04da0c5c1768099089203fc07484190fee030c2ca846506fe294c14c8a908387070c1a64105820a02640cfc2cd0fb504160d28099020a29f45308395153d041608280990892182c2ba8557055e03a418b831b05da09b42198418820b13c4224871281e7113c53340c381e60c5c18d83010fda067c05784b6815339841b68e66813302a404c85d1056603fc3c681fd028d026605481fd0152041406182b301fe3ca414f83030636074c04c8c23068e2f8c44d83171bfa34e466e809704f2373a04ccf29053e15742b6856903a609241ff847101a60262124ca45089639e40bc82b91d95030e06180a883b305e440983128007031412d82770c26405c80f8002820b04140fe80a88377263c1b6867a820b1f84054831b04c615b4225831b0492030e2b681fd09e102a605482b30186045c3c68105062e0c04805817d0b35041605482b301fe030c3c68147022e04442978105148a0c6c0fb81b59b5e0af473c40c3860602a429782b301fe3ca414f81050546030c0ed820d04120b44144827f0efa181c2e081d9012217ac2d8883503b6157c2ab8303093a0c5c180900b0fda2b3c0ae85950db61aa2061c2b301d23ca414f87e1085a074c61185f681531a9c0dd81b503721a8418d8317003207c43f2822105561f8418183170fca127415181db05a2181c2f581050a5e044c0548aa10a3a382c6d88ced01861b2a054c3170fca03cc18d8539012204141bd810501510dee78f8f230a421362054c241093a076c1818569054612d437b837b068e0eb4054437b8aaa008416885c10b62181c2f58819151a16541bd86a902ba1b6e2ea86db1a21206625a84d90f8e0cd237bc81909b51a9e2e886a106361f84082824904c51a8629785d1106917de45485f71191092612085690492129a0b3c3cb12b5041618d86a70a5e207c13f87df051202440fc820309d2076c18182a305a217042d886070bd63ca42af8557106a127418b810511661fb40b384df0d42175434086f6906b112c3f046a78d4e207a413c78d028d207e29784f09033001478f8c289027047c4ba877a8fe7300418047718ba21dc23f8c1ef03da079c70646f780621bda3f6d00b0a411f9615788b30231035606a8cd109e63302321ce390c8639123cdcbe7196d14be29787128db7030c0c546a185a217042d887770baa33d415e8d0882cf059c35086db017e062a3b8cb07022e0aca389cc010bc11bde0198d128db731d415e8c768d53339466284f319d91a9e0ff831a8d43320c15e8c9c8c4b189436d4689879a12a233dcee91dbe13cc74745f38a0e17ca264ca69099119362af83348c7b175c32245f7868217dc33d4215842a244a297c31b08922c1c00c87e0899329cc2448a84833f15a426f819f0f361932256caf10a5d116622c8a5a88df229c0e78a5a887310c453e443386fe29c45298a9500b62a4220cca9714f60ed452f439586822bfc3bc437f8a5e1a54349850b209229243378a7686a30fac33083a306690a661a882df108a0a64420435193b6274414cc48103950a1e18d83170ec60c020cac33d1271024e14380930c7901f617b847e80f301f403c80a7052e094a08ec2cb023a0a64166819511250a6608e8b2c850312cc28884c8813f027c4ea411d859604720b5c8f502d504ae23784450ee2106208ec56d025604740ca8a3a82d715a427e899d03720a045c58c1b01fe095c1438092823b05ac095811d0ada0d4414c86ab0ade10cc0ca8a1086a30b341a8429985320fdc1bf4351832a221a14cc4ad0ce61a842dd829906a10ade413886082d704ac46a816a836312b45da416b823a04ac16682b71de615bc3558673072a05ac389867b120905ae779856f0d5619cc0d8864702d50e562b68a3b0cf6221a15bc12b1de6047409e81030ada267436b88e7147506c6504867b13e905ae4ce80e910320ada095c11d058e1bda08ec11d08e604ac07d815b02aa038408c819502e104ae163811d1286202c21c856d1722246c07e8445182e25ea08ec2cd023a15b44048195111904760b58ad70ade1aac3448673023a) (ReplayFast.packedGroup 6 0x24aa1a6c2e905b61f320dfc8df11ae06fc46c433585d20b6c40d43318ce61e8c003432f8f6e1104250833f0f461204242839b06ba0dca18ec66d04c50bae23b8ac2853f1e1c27b800705ce0a7a168c4730cbd018e3e085cf05d2018a150c2db11e10a7e16d88f884f3235c16e892a84cb0b341324267887e098a132c2c710e5098e3fe82e91309093e1638249888225ba116c3690ba9088606f8359128d086e0bb80b8842b10fc3a5420982ba1722100c2cd13e506e605583f0820f041c2dd41b38fae0b7c43e41a1801a07543cf8b9c8043003c010834d1575065e2b68a4483270bd41e140e788da039a0c3c3cb0f5d0566016827c81ff111c424402981fe00a411040ff9d6a334c1b78eb881ef2d6c3bd402986e20dac66a401b9be60c4474b400d80520034318801a80ff35ac15e8dde803700a4006801b0b8e03da00dc01b001a00a42b480ff0806092403f8159133a0abc280838f11a6061a0acc0fb005101fe03f81b315c903fe07f800d005203ec22484f481ff006c28e8001023a0bec4d88330803700a41c5800d005211cc2b082a1003603ec5a9815501c2046408d8197129a1e7403f8b4b1e8e1294572401b8052003423980fb04022d4a006c029001a03dc5f884790162029c1f6400d801a006c5c5854f17bd006e0008029001a064c0ac80ff023a26c417d801b064a086c0dc8ece8037009c1128001023a0bec00d81931362099c522844b1d72082474340ff801a000417d80290ad203fc23c81a1064e08b20dcc9e903720b7449341a1801a03fc0148479004e11740008159044a04740d084e709c60bec2b4801b04ce08541278341183e1d3a127ca610a22297210acebd1d1208261a0821481ff00a4006845d000205640d084e709c60bec2b48209064e03fc116c0090e9d082608e82fb0036099c13c8ebd0dde06e6288890683430004273824e801b0fac01480270372000438283eb0052009c0dc81a1001a0cdc000820916a6069425f86730d2a14a4427421594c208544e141a180520fac01381b900021c14014815907d6009c0dc800d045a000417d81a104123af20d0c22d07d600a4006801b004e06e4000834116a606940d085bb05d506863398695068220741758c13034108b6000802907d6009c0dc800d045906e60dc88f6845b2fdc4a38bf5109e08b4483400d82b200340148001023a0bec3d689b104360c9400d8a4508963b2a10dcbed071500361f580290002056408e82fb09ca26c4006807f064a028400d8a450896308413382651d720d04530400d800200a41f5811d09ca26c417d800d064e00241d684dc801b139425a80150042009c00d821b066a003418e421b89ca0e3c18e4209909e241c28286ee83431d144fe41878ac219320bfcc0b0af1056600082fb0052056403f800902fe11e45f880f7064a006c2ec8001023a0cbc17d851d0f5a26c40c3831c80ff01fc19680f682b3000417d81a1001200a40bf847909ba05641db8b7482b300a41c580fb0ac2157c0ac833501ed06860bf80290f8e06840d7caa90aa226920d0c02900fe03dc01382270f8e2f7c000811d064e006c17d89b104c60b4429983411d7505fe014817f07d6064e60589a4830f11b4572846307b621aa0bfc00100520fac08e89b105f6000422e811d01f614cc0bf801b04f63aea0bfc34701fe2c4c2d740df85ee0bd44d14045816e1dea014c13d1716155c02289a500521f7c0c984ff0b72061c0dc816b0aba19fc2af856107560d42014c7df027a064c27f85b9030e26745c5829f037201140b5802901be00042ab89a505f61394559854f022e044c37d83bf04aa08240bf86e306be1d4c5f64193827a06e45c58557008a26941f5816b88922c1a049cdf906223a7a022c13d01262e2c2ae83ff008903ce079820c808b024c09e816b027a267407481b90dae000417d83470436047413d804509d22a8428e8edc808b2e2c14f85570aba15844ce81b90fbe15a415184c1008a064c7104045808a06820c9c22903b62f8c1138d2d1d0600dc0c981af0be216f431b85ad0dca1754727827119a5024e09e8b8b012600043ef829f005206e436b899d01d20bec10d811d06390cc62748c26863b112c522849113da3b2214cc2d70d29086e5fb89b102660a641a0821b0819024e09e81b917160a7c3ef809307d509ee13c827b14b10c4e224884885d7116452f42d1823a099a14cc9b1087e04ce17a86c0805300a4099801d09c109ee19e8341148509e619f8341147d099e4f182dd1249098e1318912827b000409e42659d8a3a1c2798ecc84c70b744e1424f823a26c2124c57d04cd088666c836d1d8100a6099846b16da00a210ec03f056506860d0824e836b1d645b040d581aa06d20fec20d09a208120ecc0ad0525036606c85cc8387013c0e140658c4a2a1a000c00100ca1744159400181f600020ddc34115cd03fe23b8479068d019600080fb00c9000619d800081e7133c10240c3814e0a4a05eccb506d632ca04ccceb03ce39ea04bc5b30b49000604c8299018602642b48065000203fc7948557053e15d42ae8303030a3d0c18d831703b20a340e98097089602446118c1b068e226c03dcdfd1b9e34e413c8cdc800302640328f43000101963f28316800302640c281d90ad2026418d8001030a09ec1f1853b094e15f457485128003044c22580990636)) (q (ReplayFast.packedGroup 6 0x225416c8882891b11e40aa875f01c22f721bfc37f1175028e051899e838b1c044bf81c4800707940014487889212a407b8f070dbe0044314448399b6079c72c435f9066120c4c4818506bd120e00381ab05ee17ca1abc507000d0a7e2e984830501099e3c187168357099c0d5835713bd06ae0d58267053e24ca133c00d10fa000413341ab811606aa1abc2c712650a7e16189a6835706ac79a42678592269a0d5c9c7088e099c1ff81ab06ae276432585dd053e275a133c9c7088e0ffc00089330c162764243864504cd121e4e383ff07ee273425589d686af0ffc133c77913ad06ae000893307fe06ac272887c835706ac4eb425195ba067e628836d187d04f61cc813c833714341338adf0a5106260c484830d8d04d60cd8f5704a1048e1628982820b15d442640a3932204d42b68708812f03ec246819f14d6025c25b8cd8812f123420b819f14d6395402a80971d36096c0628a831bee1b843e781050146372c2e5815f024616ac2d886050b7e062c24386bc82471ddc01981231d71025e0cf8a6b091a0a8c20b8e551bee025c0828a6b091a34c405185cb06ae08a48348766812f414c5458e250452025c27c419f882e12dc25a8417091a12dc25380fb033e145415c8cb903da385c829811f1a3a028c0a28dc0896f123420b8111020912d66f281e71941129e72a81e719b112361b1848d028e004401f85090235127e43782c3112112367ba811e882f105c7ab819d1099105e1f481d687ff105c24f83fe882f12344fc43ff9142105c25a89f90f5a129c487818507fe293a25ac8a1001a0b0c4b044a785ba26ea20bca57058e0b3420b449f80020b144b0448d85860b2420bc961001a22821ffca5514a2105c1ff88a0882f003420b448b93160b1446244398c6a12421f3c23904590f565988b2f0b110dfe09a837e84f30b0c432403984f200e47ca865a87a310c41a8428f851e09641e8800d119d0f4614782c914650a3e14783d10ca60b1446743d1924e0b9c14743a5874a2df2147c0011331012e23986b500960a3a1e4c02d006a31fa1c3c2c5059a25e21bcc8b5058e219a1a8c3510f4d082e48f820a854f07045e281a78f620a9c0d38b3311d10a9e46481a71249090621c8a6e80db00540138f0700da074c120851316e509061c3857d0ab215441bc83d10b32090429e853316ee152426f82ad098a0c644a3406d804e074c00a8f070afa15642a88025004e0a9c1ea851300da0f4424f859909be143c1b580d307920fcc1208517089213ba1eac0151e0e0e1c15383e703c62dcc2a483870afa15642a8837907a2166426f84c511990a9e2be87ed16960a9c1ea800888ff10a415d904888ef11242fa857b0ad613aa23ac449031d11be161886688cb06fc08e4463899a165a22ec0ab052d0fb61f6888e867b0cf457343bf877e20b449e4455890a115222cc9d31325115e067804288ab163434c87b8889f0d9c770444d890a128422b87c28883078c759443d85be203221cc72f0fe910ce07588a8883315945f74401887610020d5c1ab0729105e4b082db1375103639e86c50ed50e3e24283f50d1612b2124c50d04921a5c29581e9071d100e348842887ff14341ff86a488030d04337862d161a0dda1ffc24903d22bb21f8c6950e4d0fb61a0888683531b4c42c81a911b90f6e000883e87870f0c3f88c4b19490f0e0f481df03da32ba1dfc2d905b62542094c12913050eee1a0895286f70d041bd422b984a08aa1dcc3f70862279a1d6c3ad076f23a416e893c875b0b9c16d88fc8747128434e852887370fdc2a2437b8876123a1b4c5950f0a0ee2175c6c70ce219cc28586950a1a0baa182c3f708a90bae182847e85a3111c55940fd81fa2e84175429f86821b1a132c341067e27ba0dfc001026b04d418d818504fe0da41324135813e06fc09a8317115a0dec29c82d1042b05d42f041bf813e04d44568135058e06fa09ac135013e03f423c815501c2046c2168215066e0e6c2028316842b22f43fc4135853e0f8c14f809f031e10b418d826d062e17842d3813502fa15bc3558647058e08520bec48d0add04d61808efd02fa04d2078c4790ebe055c0788b6a853f0a7c7a183ac853f0e8c18d826d053d0eb616686d8873711e40aa840108e909e65a58522811b03e40464231969231220dfc1bf05ba0e6c0df827905ba08c449643a38ada18ca1cdc933087a24b21c7c1e309150da61638368813f0e3c2b6809f0dd20e3e00082c7059a0e3c3dd82df0f950e3e329800d00c50e3625589cc842b26044b48341042904f609e856d071a027e006809e871b04f43744351858e0b2c4a1433590da0ba43ec413d80020b3409e82c7065f1f2c16f885e849312ac307861b1006147a09ec13d001a0cd209ec32f0882092409e81db06060cc6174869a84930cbc09e800d04910cbe19882e905b6204409e81db06060cc4174869b0ade1acc30086b10bbe1aac3068673065d0cc600683510ade1aac006833086c30cfc4ca426789562aba09ec13d06c2099a1bdc37f058e0dea133c001058e099c1bf837b979228e41bd437f858e26d21bdc2cd10c5099e09e826706c311141f083cd06c203da133c00d0ca6099a19ac3350de50da6333800686c303441f7413d830a04f4133831d8bc6105a133c267100a15bc18e86aa86bf23cc606435d970213c21a8c7fb05be) (ReplayFast.packedGroup 6 0x1cc1af812308fa072c4c9409989ee0f8203ac0750892111c2168123058a0264798816912e225cc4ae834109560fe42a2829d125d05a679882c506be11f41fd82c5030605a44c681cf06b23d0432a85e5099612cc003418392c625940e38b271e81026603a8447058a11241af80db024610b404c41698bce1914285864f08fd026623e83fb0131036e4bb89710802257203ac2c503b60dfc0ed80db00e6111403a896b09e2264c0c281a70729036e216812303b60d7c03983fb08fa01cc1af80998d7a128415d840280eb076c1bf8075030a02640d382c51326036c222818312d5036e0ed837f091606140d381c1024601cc23e84911c6d0266224860b0df605a404c4075824601d4224860b0df6026437584c904921efa04cc1db03ae026203ac1db06fe10b403a82c513260634245897907f611f411a8ac7094212b41d186690cd607a41378275078219cc30b8339097612fc21484b10686036a0c6c1db06fe0b144c9842d088a25ac4bc83410cda1de41ca86190c5a1afc32581df03da17741ba84b9062e150c17682c1084a20ec49e4183872a01ca0bbc9e105de192a0b4c2c51001026673d81df013238da091c2c5024625f4000816882470b3416281690002048c0938447089220044af81cb06bd05a6164816914360b3450e81db142a11dc1248a13142e10042b58f4513ed05a61648177058a2514364816882ef0b341648a1d02ee17d47a289f7142605a450d8401142905a616682c9143a17d47a289f714263cc40b48a1506f628120bbc2c9142a0b341648a1d0ad605a42558557034a0b241628a05128a071c33e8673097a0abc1a0810313ed026604c8e7b003211020b4c2c9142d05460538296829f25f416288b8826f0b9c15040c9865a0ccc26f409b886621d2041c317109901de49e82c5110901d618e80a280e70e1c1bc407188b20d0448d406f879a086a032c08f01dd007e00f82cb00ca000400f81bf058e1c7a032c01f00ca1c54166800d0dc10196163801f82a2007c03286d505be1cd2032c2e5003e054436882d90da9007e0a8801f0ee60194396800d05921bc2032c151003e0b0c3b9401f82a2019400f806f0dfe0b6437c406f85ba0b8c39a4039874e0d6a00fc06f003e00e4261807100ee01d469280731a5e0d8c221407380ee00e4038801f010601cc6a24083803e01c403b80390986419469780c90cea33e40bb8d410136109469d859700e201dc26982bf1a3501ce0bb813680df032400f803902ee01c403b84c30cea33e46a090651a5e01bc1ec81691a7501be03b8071029d00e60bb80c9003e01cc04186a300e201d457b806f20ca34840c18aa90071060e03a80710d4619d467b8d27072225640b4c4250135020e00f86a320ca007c0bb816880e703243f7818305fa020c0bb801f00e601c4387418381921f9a0bbc0c9092105a603880751a52349c2c58d20829f351409bc58b1a8103262be84190afa11b409b814e81371d6c178873a803f032427e86e70136060c00f808f031a05dc0398077039212042fe86c502d220ec39a416985b21cdc53a87388193023c0d5818d00ee01c40b4863b073e03220d5c09b011e11b41be81b908c106363b082d9035505a60b481778eba0b6439f41698cb201cc03b81c8829f03240a7876f05b21d420a7c2110e9a0b643b440c98eae0b6439b409b829a053c2b2809b0b121994159816880cb15940a8807300ee01d4239806501362d1c0648665048a05dc6e2814d0136089a0bbc09b08e604dc5dc40c98aca026c5f781770d462a8c0648ae9154505de2248473095201c403b818d0986026c5a382431a2a08fc695822920ca34bc261817700e201dc239849d0282077468d8d0d0d120c2c36e81eb01a231e20eec49d028201dc03881dd061634320c6c473031a055a113c2b305a9063604180c988b60e72041c7e70105026e0c18701044e40da032c07700e201d40328183208a4042032cb47056a01941d980ee80cb112416a809b068e0cec06484730aca06342b9806516c600541b2433b856a03ba0c6c4730d12063215ac0fb05a905460a882b5063f112409342d582d22d1a10bc4050171054628282d502a21e5c16a850502a20cec03b80730f4a085c3c4842f063d0cee28282d502a212043d242178a0a0b540a8833b042d05460008151024e111c3c0840d0f150546093844702a20b6c228415182a21974324871b0e320fec2f3871e88a3054432e86490e720fe42f3874282a301cc03b815108a21dfa16ac5050f6a1e643c7812700e601dc16a865d0c92111c1ff87790f51141615a850500021b32282c5650d7200040b442b58002085e15a872c842301dc0388075073e084410b42b585b61d520d8c2b5036111664058458825304a449e4501813e1f22263c91d037e245a1fec3fd18790fa60e78e7e80cb1d3c03242a585d21f4a05ec2a5098d02a605480bd06e20dbc72e412787d215ec18d81270fc113fe090817109eb046c07085b6863b0b1425341b589ea06d418e811c89ef03dc7a78a7902023c1a27ac4651029093e0068a10836b093c00681b506763bc20dac56d001a0b340da44f384fe248a277c4ef03c6079c64344ef990a07bc6bd42cf859e331c0f38e42859f078c167401d821e008c00e80110f29136614781bf04b1133621a83f4896f19bc33144b585ee163a253c8530002)))) (q (q (q (ReplayFast.packedGroup 6 0x4408c844708920a4407d8bef1282250c1af833d127d008e022803503b6001418b805905920b140b8803f0236054c223844900460c3c05a8b5303d2253c4a08949096e0d7a01fc0f91e0d008e35d821f0046250c242835e804702ac1c580e716e9004600284ef057a0aec03e4005804600040118041010600fc00881db006a0114275856b000a161c79a81150226038408782af02aa02bc0548468800b076c0118041008a01e401f8477002202b41f580410046011401f803503b613ac2b5809700da001404e8023008a00fc01a81db09d615ac0368005055e00442bb80a9859220bc2b5804503b6043c22e8b4b0a9e032406a4005804600fc04585690222044c07d83290556001405440ad83b60114159811107861174087409781061fa40db84e0810706f42ce407d996207bc72040418082044c0118569006a01140ed8f14808300fc0228011008204842248c01021d01060ed802300820aca01fc0590069008e011810b006a011416482c5007e016602281db09e1008e18b804503b60b14011835f0592253c4a4840112820b3416282c91e8a2542008c10b059a0b2416280e301ba0044158807d062e254449489430bea3d1417b805906bd01f616281db006a0114164803f0105008e2fa80828023037407180110046076c086403f8ae215ac093894f129624a40e7807d053a0bdc3084035808a00d40f182b9007e025c056848300323a72056c045006a00fc04b82bd03c6076c05685191b22044405d8651027502ee056803503c60af42848d90815b011401a803f057a079c0ed876303b2030c1498bfb0176032c6488c7b0ece00d40f38ca305920b1463f83c9029602b464d815f01b102b601a81e7057a0384648409783b621747a58c22807f00d415e81df008a0b3416281db007e21746118d7902221e446ee82b3022a049c04b81711ab2345c12a814b12da203204bcd591bba1ca468b814b12ce203202ccb1b128100fe01f82fb007e00d415c81e3008a076c24187911d3900fe01a82bd03ce078c2c98d910032324201ac035062e00fa01ac03500c2146430480450592076c6f380d3052608a404b82471a3e00b402c40978bc200fa02cc15d02ea04b40a28dc2807f00d40308519008a076c22e82ff006a01841668483136200d4030820b03b614640228f3308ba0a440a8860905920b142d08059128612641af84851cf500d616482c503b632f401a803f109a16844a1835f090a39ec24880970416044408a8e79061a10bc4a04097908618e201fc035007e038401a8cbd059a370c04b81111bce357c17d81431cb226c428a811502fd025e01a803f85f6082a01ac001197a0b2416281db02e2347c01f8127022a045c6c38de71abe058406b80bf029600d42e6403f997a1e340ed8cbd02e2347c1628075059a051c01f8de70d1a357c0a5880c80b306dc0de87eb09c1011602c8001008a01640ed8097020604ac16682c9144a26c40ed8a110c4e0fd204bc2cd0592011450181db008a284416682c9145a0ee451b404580b204a42ab80450af62fac79880450116040417d81db03ae120c06f894701fa04ca022c059008a048c09481010aa2022c79880590ad20b240d08c1b04ca0d1c29e82ce808b04a42b8805903b6155c157809701163cc416481a11e5201141878111015a0d8c35d8367043e30d420f89f50876281a022c0590252155c7948f31034215c40ed8551011605e4022836702d202a462281c282d309dc054c0a9057200a2080c2c90252282402c808b13f6155c0ed843102d2112408041698592282450f84850e7a1b145fb859082533cc416485f50252282450f8a2708aa28a2094cf35085a022c2fa8f31059204a45108a0b13fa04e6242873d07ee1de43628645137a1642094c08b059204a44fa8341141a14440c441299e6a10b42fa808b01fa0ffc0e38359090a1a0c2f285f90d862c7421540fd838e18f43bc4059858a0b34164805912922544798894b1286073c2558359038e19f434286470b521de44a084470cc20bec494829d05ee28f4160841d1d81016602c82c503b604a4276812708920d7c0c280fd0272001c33b86710bae0a043c94139858a016409481db09da0264093844906be03f40c280070682259414f88d8826b0cfc1dd40fd931a03f44b8412983b604a40c281c082533cc416282cd076e076c14284fd0d6a04d40b883c280b30b1416681db00b23cc44268185076d01660ed81d705920b140ed812909fa070442e853100b2252c48a83e880b3076c09484fd0382308c42e80cf028e00fc22b817109f60b14166807500b225b409c828f131a049c4718361022a18ba094c2c5059a0b240ed8129030a01d40e08169034e272c147416983b606140e0885d18460a340a3803f02e2159435c88070273076c0e781c11c32347c6af87651bcd04a64a581cf1286198435741238b4215dc0b54101812e0aba07ec455000d03d6000837e8117022c7a24099888e049a03ac1db00ea049c03982c5059a02644b58431024603f440683fb09fe03a42ed86450c9e1224214810b023e0c6c01f8206813301d40ed8099024601d409382cd058a03f40ed807306be11f421a8127101a04a40b884f502e2040407a81470156124c09c87208253049c40680f70ef6047c0b981291bb103f60ed8075024e0b34162818f02d203f44b5416983b6) (ReplayFast.packedGroup 6 0xe6401083af0476094c553820f15ba07d41ae8ab90a06009c384845912361f140838809071210dc0b682088007159c1a38569006a019c11d8229000a002c2b28399075e08b457c8b0f03ea13a457984c115d60c440014067809e154a01ec567064e0e841a740358ad2002c2b28034807715942b38569004e01c201cc5650ace15a4038402780160c6a012c5650ace15a422c891b068a1c72005c0390aca002c01281f917950096005802704e22b72005c039001615942b4803b004a165c01e8c5100ce09fc263835909b2248a033c5650ad2035c1a8403d8072159429a84e8804b00ec01c8027014e00941018ab9007a0a2415e82b9155608bc562403d804e15942b3856908b2246c1a08ac905a6009c15e82b91556142456240258076152c2a385650ace15a426d8ab717ca00941928c3f007a019c13f807080cf009c56e80cf052a0af418b850916b900ee013854b0a8e00ec05a8ab715ba0054103403b814a00e601385650ad200e401d84ed15ba31c4067814700260054547836517ca3144262837f051d00ee013806703f200ea033c0390cc2019c1018039001615942b48c5118e22f94262825909b213ca033c0b10072009c2b2828f0cc201e201cc027001616142a385650b061304033808103b607fc0fc820309c6007c5708ab5157216540c8868715a217ec7f88219157a02c401c8369047a0352040c0b500cf009c2a5854709ae273c033808115b900e601385650ace00e2040c0cf028e00542d14067804e00ee0fb8adc80730d1c13d8ac8804f00e42c2858300ce0da43888595007602842b4802704fe1ba201dc0390b06161403383690b4602040138569047600ea033c039030e009c01ec5650ad22f0c145811d13b9009e01c854b0a8e034c05a85a30cc20f2c013803d07de14dc0e984d6807b159c2b280390f0a02d402a8c650896034c1f182930072168c05a85650ace1e1402a8c6508960f8c2a580270796198406980a70a8e030c063828303a62d2c26b4039807202d4002803c8073002c053856503b600f40ff81f900ce2edc5ec853d09d22f5c26085230f560e645c9822d09f200e458285ab047a18dc0e88bf280cf0db41b781db007a07fc00580a704da15942b385690a7a2f5c28185230f560e64116803904fe1164384891b053214b201ec00b0ace067c1a38399075e08b45874019875e08b4582400b8a96151c2b385690452002c11d81c100321ef40ff81f1156e0d94128400b845202bc04e81db001600e42d185950f0a198400a84c100762a9c55a8ac915a20d6c1cc8add03f2118c55c8ae118421a1c55e83210bf500ee01c85a3002a1e1406981db0aca159c01e803b00aa319422584a5161e31a45cf809116c605940a080a90606125a02ac371187d00ee2d180150796034c2c2858303f214f42ad816706d202440a0849d01a6076c053805501520c5c092803a80ab034c0338303052900f60198031176500ee5c182bd166d00e600580390a7a2a345eb4039961e1a3c128400b840607dc06c800b161e00f401c400b8b0a15942b38583178a2c3c5f28c5118ba1a3c02a8191064630fc1b5803b001503660fb82030a96151c1e586610e16135a06bc35904b1027611480b5013902be05782291f0502762b4837f0139035661085a2801731942258117094a04541ea8c69173e2d740b280d7084a002a057c0af01aa08cc05a8bc481ab02d45fe40cb87a2246a057c0b1045202ba058c26d0ad206d408e8465051605f447240a7814e15a437a40a78162159c2c185850042029c5e183ee8193069c5df40c7813a2f0c14b40c38ad20dfa05dc5650ad220242b28569090a0d4205ac565177902be2b28569075902b62b28569121502a60698294813b15942b482a68107144454e407d9532141c54d407995722b342628ae080ef11c4010401b80360c1c1848dea80eb01d403b8a0b001a0b0c4b9407780ee25cc03c82e7123101e60028653116101de0068075800a22c2039c9fb000a221c006891b00e627f4559844913ea0ffc09984cc80e701cc5008005110e003405e894080e701d41ff807313fa27d422a89fe80eb01d450180050626221a03ac80f001a0802039c073001a001444340739e62246a00fc54b179d002e00f800a80b3007c4cd4045803e031a020c01f095d00fe00f862a8023007c7d94005802200140ed80239eae0672008c1db0046213418b81db00460b3403b82c500220c040ba85af087900d618d884c8047004400281db0132111c20b401180220b140228023014625a4093844912ee26441af83f71606001a011c011058a01d40ed82cd0046119c243896b00e60fdc0038993068206c41154023808a0044162835f0046049c216838f01b5008e16682c50069004616282cd0592254400882c5008a0b2401140118ad617d4008403592d610044c94005808200fc0028035008a076c03a8467090e13c2002c2c5008200141768045000e0d7c26685f312ed0106000803f85f60012011c94f129609244a44005806a01140ed84f1008a076c01a8005088e1bf2002c045062e0b240028a2b1402283c1dc8a34800b0c5c00282c90046208c16f89a080470c5c02281db08ee00141648829062e0014164840110560b7c4d44011808a0b24162894f12822524200835e800b011401a81db000a2cfc18b805905920b1401182f3023e)) (q (ReplayFast.packedGroup 6 0xce001856700720d1c0768b01171e002c60380030ad2159442680690ace0c441aa8831164605143958b6e805f159c2c180770b8e0d2c1c140198ace1594225801880432d3415d8c1c803315942b38a450aca15a400c8465004e116200cc019004e159c01c8ba9186d00660058003003201ac2c18b0b005e008412b402f8016303c0178bbf04720c6c056402f800600867e18c6480330014001800b0aca159c2c1856902e206641bf825716c2032200bc0030ace2e9a001c01700060f5c01a817b0fd63c8a001c033003200bc1b8800307c6008201ac019085a047a019c8a3003100be00c8003005e0f8c451402f803215942b38347159206d413d4019802e15942b38019005e2b52012c3e30895006600b800b0ace00941eb8033006a303c61b83470e220c9424a839916161ef400c83e7177d00f625287488067005c00585650ace00cc0178c0e806700cc00b80250006149c01f8c65173614cc01e8c66807f0f5c2c2854d0b2a129421c40258006149c0058567004a0d1c0cf802100660db460485331726315401ec25f04f900862b383470042067c00b80030a4e002c60384a516ae14cc5c780cd18862c0412f8158804b009401080358ace005c2b2802f894a112a012c017000616142a683cd07c60e8421c402184620dc45d6401983d600642688bc4802f002c18d8567004a005c01d8035068e002c6038c3b0b0a15942b38569171e059418880211646044c2548b4f186d00862b48565000a159c01784970282008201ac003001615942b3856907c62d3c01a844b181d00d62b385650ad2000c1f18b4f004a005c01d8005006a03740898c3718c62e6c1d7804d02ca0c4458581410c8100d600183e317b5005e0128003002e00d4631803d189a15942b3844b06da0f8c1a38c3a807b002c2b285670f0a112c61d83e30636047413d4035802e00941b78c4d0f0a0dc461d4017804a005c01a803d06de2d4201ec78506e22d3201ac017004a000c2b28567006a2d6401e844b06da0f8c1a38b4c802f000c0058583006a1084212803d18920af45f080170a3614fa01ec5650ace112c00585650ace15a41f1831b0e3a065448d403580160c6c2b2856906a100962c285650ace009456a84a914890096001800b0aca159c22583e3068e2b2418d8024806312a405d4021813e0d5200cc01900422ad40f28ba4804307ac02f401980162b045d581e11799004600284a680070044001800b0aca006401884e909e200d456a802115920dac0fe8acc80432ad456a800b0b0a159c2c18347075e008412b804107ba0f9449080b8806b15940018019006213c400584e903fa076c00585670092013c6078067189100c656e8bc518ca00d402740198006002c2c285650ace160c00c8051007a13c460a8bc5173e07ac0628031007e067c61f889b03461984010877709820f2c0058c150b5616b431b9003176202245f28b0f09a603345dc8c710172317412f815d027d00fe0058c1503d6159c1a383af07320f9c587403d802200640ed8003001615942b38569041a0c6c10284e908b2246c26784d1007a072c40484a5178230446268c6d00620bfc0ae8058807b16142b285690a9a11ec17f817506a2117c2448620803300442b28add09d21d242528ad900321344566800b0aca15a418d83511eea109455540198aca2b74278800300160812008c03d15ba15942788003156a002c00c820500162ac456281631582076c12e8add099e13445708acd078a015c11b8010807b002c2a38569007a00fc18a8104807f00f4001800b041900f602a801900061594278803d0232002c0fe800b0632076c2b285670ad203cc038800b007e302403c8c30807f002c0228c03171230645a283c504d600fa022c0510c2a16ac03c8c1d171e310c1e2804480f3159c2b4834705a60ebc02681410c2a16b4801803107022bf40438aea807b159427881db00aa00c401e80190006002c089831503fa03cc03c811d01020db460e8c0718862e3c0b180588103002c18a85650ad2006c59282a912a101e600583150aca159c2b48347075e1d7c28040558032000c00585650ace2eac5e28baf09e209740ed8055176e0db45d9834707420ebc5dd8aef077a30cc0b18b7e80ab002c0fe403d807a000c00585670092015456a8c0f189207ac033c36d186e0d1c1d7839907ce2c2a02ac00b0ace013c5608ac5159a097402b836b15920d1c1d083af07322b4455383bd006e030411c85c302c62ac2027c00b0ace0dc41b78c3118120d1c1d781eb07320f9c5824049956a2edc1b78bbe807b002c00c8003007a15940fe84f08083159c0cb81ac807b2b74632803587961d0402a4019806a30ac3308add00062f146288019033d00d62b284e880332b74018800b182a07ac12e85850ace160c5cf816300320ef462e8049064e0e8458783490b8a0f5200ccadd0016305406280408007069401d803500062b2400c8353004e15942b3856908b2246c25f86790bda0f441b940198016301c0628569000a152c2a385650ace067c61881f509d20d741b78bd50982140c61b825b0bfe0c6c5c785bf0e12116448d83110f8a20240c584a502ca30ea001c5670ad2013c5d18003159a019c11d8229068e00141cc80188007000c027803d15a20c8c1de800b15822e8c01a81a50b0a152c2a385650ace160c2b483470f7a) (ReplayFast.packedGroup 6 0xbec0068193029200143eb40178002003400b403d80360dac54140398116004a01bc32b002700f40288037007200040094039807200dc329800505b6012201cc2a300a100260048038807b000401bc053001a001401e82d9009100d621d83a480573ce475240279d4a04bc7764025800a0bec53582ac803f0c7c012801f001a194c027401f804e0094000831f000a007c026402581d203bc2398155004a3e040f9402581d203bc2398025006a0ecc440402787c203a45c2802707f9002e236800a8043119c00540158afa002a009c0130146061402940138a4e00dc29486930a1612d4025400f81163d3c00a8f3104c2003c29e85771e0e004c01581d502e20114002852700ae0d640108435086221541ff83e31136010a010ce311da2399c7558d3d0346008202bc8c710b622941a08431165101167a780151e620984007853d0056001409380448057111c2248005063600aa022c03f05c6215a015c2fb14d6015c015803f113a0114457402b86b200aa02bc01b07da3ad2007c01501a2003c00285750af6155c08b830f05622142015c87f11860bdc266400f801e14dc18d400f800a049c068814700263cc40ea82610056003c2248171061e045408b8303002a015c27d83df0a7e0be4112815d00ba21fc16e885a80bb001402e83591b4e0af468c8d5b1c76378470982330e8d017642b82dd10f1015e57a85e0802b061402e80d1028e003c00a857b0892025c02b405d89fa14f42bb817104ad016606f822102661c8c5fb4057800a099c53584cd08de00fa021c0431d41015617a83f4803f007c04d4053803e0efa028c01f0759013e00f8240809b007c3ee404b803e24f2024c01f110900f600f8896806f0d5c0514031810601f2016c703106d002618d802d0afa002c018808f006e00f400483930c3900f60168bd1006100de8218316806316042bf8b7b0e02055a016c5810aba194c1c5831b048e07140ab40098afa0f4c3fb8008804b180c3298025005a001444d402d8c0600941a380010ca611d4239849d04520504181803d09e237f4620805d006217ac2f490172006012469c80bf010a00dc0168e2d0ba23372024cc4102e200cc1258cdd1c5a1854753403d807a012c0b8850e808b0d0402040439c4e08e469940419d2a0c446f8403f8082283c0028889001a250c01f8075017a282201fc00511121eb401f4041800a22240068943053600fc798884901fe282403a842d00e612ac1a0854505ce0adc48084fd05d21b9c412403f849e0d42001c0030d9d00f600182128077000c60d403980062fba01ac003166900ce00186648063000c2c4402f88d6002a00fc465003e15b4405800d1475009e1f0817b088a046a012c00300ca2fbc58c8622803f03d432981bf003300043924017800a29aa005c00b003e28540128a1b003e002c00c80170016007c18980ff142628140dd8072804b002c00f8a15140a009450b8027002e002c00f84e505a2168403981bb1425009e00f800b00310096005801f03362812005c027004a002c0178a89149a05dc531402f801600147a188b880170094002800b00623d0c01788b68063009c1cc800b07d500be002889f037622aa005c01708ea002a013c017001611d4013802f0062002c18b848d01e20a1c0a68622806314e418b900b07e500be000895505b626ca013c001002e049c0058f43030a07040a781a9004e123455481170709009e09b8954804b005c229800a803f001400f82d910f5007e161800d05b224c200bc017003e009400681bf163d009600282c7000221a200fc005002e18840068b14802f005c3d94019800a222a00bc00d000a22fa005c017000a002c006888b05ca1f5200bc0010017002c16d87748017205c17489308007000c2b285670ad2009c06540038006009408a80190016160c00b853f0006009408885770aca15a46078bbf16560aa45cd831b062211642328950802f0094001800b005e007c00b8115063600e461b402f804a2f4c0014025804a31940188025003e005c0174031803200940058b590006160c29f857701a200fc0fd82bd17c100be01d8c36803f006400f4025807a009400c800b0b0614fc001854b0a8e15942b3856906361c24426803908b201a432b8c3f09b21a0426a4025800603442bb803f03f600bc0128b3b057a2e92017c0030016161408b831b0062318a012c00301a215dc01f8025021207ec0174025800615940688577007e00d4274852703f6076c00585850ace010418d815b006600941a34033808600cc01c8b008087002c01c8c0680670064005803304be09a45f4403390e20e6409e80328083000c2b280d10aee00fc01a84e90a4e076c00c800b18ce303c5ac8c631616097c1e3805302de158a01fc00302e2051c02180130b06002c12b85650ad200141bf8adb1192069c0e980b2806b000c00c854b0a8e07ec26f8017005f009c01c8bd5057a2d3200fc0030a8e159427881fb003d008612d88708033000c030800b0aca159c2b4831b0072246c00c843f0ade1ac42ef83768033000c2b485650016006418d884d00d6159c48d80390b0a00bc01a803f022e0444254840b004204240378156807f006401a85650ad2159c005831b123600bc001884d00d600e42c280ef007e04541e78109042e008201fc0350b0a2ab40aa40358ad21594005831b0a01))) (q (q (ReplayFast.packedGroup 6 0x3b8200dc009094601c200cc025000e0d643308073086a121403780811d820ae47334007800a001a006c01f00910026004805f00ca00fc00d87f318022dc4006804d086a12147758ec9057239dc0fd877a801b019400d8c01001200fc02f8661001a00041ac850d0ef603441f983cf00323b9200dc01b001200fc006805f002a1ab4025401b801200fc006840f002b11ec24480210951002600e802301a2017c330801500362a0c0068065005e00ac23d8f1700da15540048413082a0444018803d0846103c03a403d90ee0c1c6b440318a3a198400d8093006201f421188771ad50026032805f002a2a0c0008008805f017c3308015007a00e413b8059008100ae032805f0cc2005400d8a83007a00ac0178423083e21dc6b7402f800201fa015c0650952300402f800101ca015c03f402380ca03dc3bd80ab016e166c600401580ca00543d5805104061dea00ac0150406014200ac065002a30043bd401588e203dc254400d80be0194000800d0046014403c8039002a0074541820301ee1dec1cb84a880470004032800d00be00e4161835f12d210ec011400d80ca000402f8077001a00ac60087f3005e198403c8b7106b21214761400d80ee0004032805f005e0144330807906b2020c07b8061003a3b04006801502f6019a041c02f06b2011c25483e108e2008402480150fc61db203bc06500ed020680587f7089d006600c803e801b30d40fd800c8013005403f807b0682002203fc03f00ea01e4175807a80fb01d419b8656802b10c400a407b807e0b0c4b84079807e0b0c4bb4057886210d41ff4037806e00b402b8732804b009401f4013869a0cba003c007093d003e007801280b3001c02c4077800e088a039c00704cd01c6243801280df001c20b406d8bea004a035c00714d501a64d2801280cf0ea400940659092004a031c00717ed017e559801280bb001c46d40578ae6004a029c449002501462bd8012809f15ac009404d800e2882025c007145d00fe003803e8093001c0394047800e28aa022c007143d010e003894a8077001c4a44033800e289a017c007146100b627280128057001c5114029888e004a013c95d16aa0fd2012c00508dd008e4c8899712ee0d04013401f800a09e200ec00705f50066003843506be288c50f8a21185a143414d84ab083604c200bc575002500560038073058625a44b2896306b21c1c255870c8023001c16180728013001c03980011681001e003800906820054329801880130054329801707b5001e00b80150ca600040048263003e001c1748013003a005c0088009024e10b4012884b004600b2012c01300220024093842d004a211c22688388047192c32285dd0c9e0c143638838803f001c0048303002a008c0ed8330803b3d0c00ac009000e00141528005002e00240038029003a00140048015002619141fb801d024e10b4327850b090a11fa00ec013000a005c18f8011000e049c21688c3003a0ffc1fb84090c8a0e3446040158026001c093842d0029004600987ad1e62004400987ad0012001c00b8005003e0094014c2e90fa1007e00987ad001200140008334803b007c0048007002e0c0c1ff80eb0d35005675287a106821f62004c0130bc20c7c6008013001211e40d78aa9062e023400e4009830a004c00484e7000a000436c40098bc60c5c18d828d201604940098317063606141468f431e62075c00081c10012308c00b889b068e0c0c08c80f9012a085403d400980260c5c7a1812702e2045c20885e0800f000400b80071e8600244ae8977004a25c2004c0071e86004c000831f06be002400387ad002e049c216801512d2123c4cb40158026000418f835f0012001c3d68017024e10b4242844d094200ac4b24007800a004c0048017000e049c216800110c6219c432886d1d4a192c2ee80151e6217bc4374015802e00044328025094d00260038001002e04d44ab4007800e000400a8017001220fc0128724800f00a400980170002001c093842d1e8625a44bb89eb132100a60098015011a0c5c004800108f200745548820803b15fc0368f530039005600a80010de5008e18f8012802b008c7a18013000200a41a08127085a00bc0198273000e2c2400a40338002018a017c01300020c7c1af8029068200bc000800510ce004c23e8127085a1d2c322864f07f226e401a40298046005c000818504c5008e0098001063e0d7c01180250026000400b895d024e10b41c740258026049c216834105ae0fc2011c0130002005c093842d12ee25a41fb8341080e001a00ec0130e62402c3fb8215002a409430e40178132004a006cc8b05763352000c0490026012c045802301c2042c0008005002e00ec0068045004a013400e80b706ce00a408982b318022bd427d84dd0086011c1d880330d3d010e00b803b001a052402187d316361f42026c0130116008c02682d3021d0136009800d00020114012808b009a0d1c27d801301160d1c1d5824c809b00ec600404b802600ec7988c01003b0074011c0230096004c01d800d000a022c0008017008a046407480fb0366003402683b50c7e00fa026c07303021f42025c01700fd008e00680228093000417d403b802e004c02280010bea15ac22482fb000a1544045800d08ee00ec1a3889b1d72334c1b786611d69011600680d1061e08740a340438002) (ReplayFast.packedGroup 3 0x3c0068007001210b4001803f000a002c026804509560d0414d839a801712140e6834100660d6421385f90d8a018c8244005800e10b4000835f008600ec24286b6800700140348551001e0024000801106820b841af8ae705ea00d402e82e50006002c3ff4011801e00340038009085a0004161835f131a25c41ac848515263c94213400f801200e41ff804900020bd40088026801b013c002802d002d001600780090002001c0128029001a01cc002806b0dd9003e0098009000e045c00781710ebe0faa009c001000a004a004c053000f00dc33080090002009400383590032006c012801508620f840064015802a)) (q (ReplayFast.packedGroup 1 0x24001800f001a0004002800705c20d7a003c005000e10b402a4005800e10b4002800b027200ca005c485089a0d6424d8046800b013402d80448007) (ReplayFast.packedGroup 0 0xd001e000c002800100f600041a0807e800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28479 : (runProg 6 (evenMask 217) (s28479,get4 s28479 0) p28479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h87 h93 h94 h100 h104 h107 h114 h117 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have good : Claims4 f s28479 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4944,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1012,Z5614,Z1012,Z1012⟩,⟨(R u121 Z2119 121),Z6492,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3505,(R Z7476 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z247,(R (R Z5111 u93 93) u117 117),Z247,Z247⟩,⟨Z1221,Z5818,Z1221,Z1221⟩,⟨(R u63 Z2404 63),Z6748,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3789,Z7637,Z3789,Z3789⟩⟩,⟨⟨(R u76 Z481 76),(R Z5238 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R (R Z1605 u87 87) u91 91) u93 93) u127 127),Z6070,(R (R (R (R Z1605 u87 87) u91 91) u93 93) u127 127),(R (R (R (R Z1605 u87 87) u91 91) u93 93) u127 127)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6926,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,Z4224⟩,⟨⟨Z774,Z5394,Z774,Z774⟩,⟨Z1879,(R Z6296 u80 80),Z1879,Z1879⟩,⟨(R u126 Z3198 126),Z7221,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4559⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4976 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5633,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2196,Z6576,Z2196,Z2196⟩,⟨Z3585,Z7531,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z315 7),Z5150,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1271 121),(R Z5864 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6789 u80 80),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3835,Z7705,Z3835,Z3835⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z5296,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u1 Z1666 1),Z6136,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6973,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,Z4294⟩,⟨⟨(R u65 Z854 65),(R Z5511 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1951 104),(R (R Z6344 u52 52) u80 80),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3324,Z7269,Z3324,Z3324⟩,(R Z4633 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5032 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R Z5738 u114 114),Z1108,Z1108⟩,⟨(R u36 Z2259 36),(R Z6624 u52 52),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3675,Z7579,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z337 7),(R Z5172 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u27 Z1367 27) u59 59),Z5986,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2613,Z6818,Z2613,Z2613⟩,⟨Z3883,Z7778,Z3883,Z3883⟩⟩,⟨⟨Z652,Z5342,Z652,Z652⟩,⟨(R u36 Z1726 36),Z6184,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z2945 57),Z7024,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4392 u93 93)⟩,⟨⟨(R Z912 u114 114),(R Z5548 u93 93),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u7 Z1993 7),Z6390,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3384,Z7328,Z3384,Z3384⟩,Z4698⟩⟩,⟨⟨⟨Z141,Z5075,Z141,Z141⟩,⟨(R u7 Z1141 7),(R Z5784 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2345,Z6672,Z2345,Z2345⟩,⟨Z3739,Z7608,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z424 65),(R Z5202 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6026,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2697,Z6868,Z2697,Z2697⟩,⟨Z4139,Z7827,Z4139,Z4139⟩⟩,⟨⟨(R u7 Z710 7),Z5375,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6232,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2963 121),Z7112,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4443⟩,⟨⟨Z973,(R (R (R Z5573 u93 93) u114 114) u117 117),Z973,Z973⟩,⟨(R u104 Z2064 104),Z6434,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3445,(R Z7416 u80 80),Z3445,Z3445⟩,(R Z4923 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4948 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1020 u92 92),(R (R Z5619 u107 107) u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6506,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3521,(R (R Z7484 u52 52) u80 80),Z3521,Z3521⟩⟩,⟨⟨Z270,(R Z5118 u107 107),Z270,Z270⟩,⟨Z1225,(R Z5825 u114 114),Z1225,Z1225⟩,⟨(R u63 Z2413 63),Z6755,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3803,Z7659,Z3803,Z3803⟩⟩,⟨⟨Z491,Z5244,Z491,Z491⟩,⟨(R u28 Z1612 28),Z6080,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2828,(R Z6933 u80 80),Z2828,Z2828⟩,(R Z4239 u117 117)⟩,⟨⟨Z782,Z5400,Z782,Z782⟩,⟨Z1894,(R Z6306 u80 80),Z1894,Z1894⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7226,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,Z4583⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4984,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R (R Z5639 u114 114) u117 117),Z1076,Z1076⟩,⟨(R Z2212 u59 59),Z6592,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3645,Z7540,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z319 71),Z5155,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z1302 28),Z5956,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6800,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3858,Z7712,Z3858,Z3858⟩⟩,⟨⟨Z609,(R Z5327 u93 93),Z609,Z609⟩,⟨(R u65 Z1694 65),Z6148,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6981,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,(R Z4300 u117 117)⟩,⟨⟨Z877,(R (R Z5515 u93 93) u114 114),Z877,Z877⟩,⟨Z1957,Z6356,Z1957,Z1957⟩,⟨Z3339,Z7280,Z3339,Z3339⟩,(R Z4651 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5047 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1115,(R (R Z5757 u107 107) u117 117),Z1115,Z1115⟩,⟨(R u76 Z2287 76),Z6638,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3710,Z7585,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z361 71),(R Z5181 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 (R u27 Z1399 27) 28),Z5998,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨(R (R Z2635 u52 52) u59 59),Z6832,(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,⟨Z4052,Z7791,Z4052,Z4052⟩⟩,⟨⟨Z657,(R Z5346 u114 114),Z657,Z657⟩,⟨(R Z1760 u100 100),Z6198,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2950 121),Z7047,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4404 u93 93)⟩,⟨⟨(R Z916 u114 114),(R (R (R Z5553 u93 93) u107 107) u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6400,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3390,Z7364,Z3390,Z3390⟩,Z4904⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5080,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u7 Z1148 7),(R Z5793 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2380 126),(R Z6702 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3759,Z7615,Z3759,Z3759⟩⟩,⟨⟨Z440,Z5206,Z440,Z440⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6040,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z6879 u52 52),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨(R Z4166 u114 114),(R Z7832 u52 52),(R Z4166 u114 114),(R Z4166 u114 114)⟩⟩,⟨⟨(R u7 Z719 7),Z5379,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1817 u107 107),Z6248,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7191 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4455 u117 117)⟩,⟨⟨(R u28 Z981 28),(R Z5579 u93 93),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u104 Z2076 104),Z6446,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3470,(R Z7428 u80 80),Z3470,Z3470⟩,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4968 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R Z5623 u107 107),Z1025,Z1025⟩,⟨Z2180,Z6522,Z2180,Z2180⟩,⟨Z3546,Z7493,Z3546,Z3546⟩⟩,⟨⟨Z294,Z5122,Z294,Z294⟩,⟨(R Z1230 u87 87),(R (R Z5839 u114 114) u117 117),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6762 u52 52),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3825,(R Z7676 u52 52),Z3825,Z3825⟩⟩,⟨⟨(R u76 Z574 76),Z5274,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1623 28),(R Z6096 u52 52),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u63 Z2836 63),(R (R Z6944 u52 52) u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4260 u93 93)⟩,⟨⟨(R u1 Z814 1),(R Z5405 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,(R Z6320 u80 80),Z1919,Z1919⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z7246 u52 52),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4989,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u30 Z1081 30),Z5644,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u36 Z2244 36),Z6602,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3658,Z7548,Z3658,Z3658⟩⟩,⟨⟨(R u71 Z326 71),(R Z5160 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1339 u94 94),(R Z5970 u80 80),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 Z2516 57),Z6809,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3862,(R Z7728 u52 52),Z3862,Z3862⟩⟩,⟨⟨Z623,(R Z5332 u93 93),Z623,Z623⟩,⟨(R u65 Z1701 65),(R Z6164 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2908,Z7005,Z2908,Z2908⟩,(R Z4369 u93 93)⟩,⟨⟨Z887,(R Z5519 u93 93),Z887,Z887⟩,⟨(R u104 Z1965 104),Z6368,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3355,(R Z7292 u52 52),Z3355,Z3355⟩,Z4662⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5059 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u94 94),Z5769,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6646 u52 52),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3718,Z7598,Z3718,Z3718⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5188 u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z6006,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2649,Z6838,Z2649,Z2649⟩,⟨(R Z4067 u93 93),Z7799,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨Z696,Z5350,Z696,Z696⟩,⟨(R (R Z1764 u100 100) u114 114),Z6206,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z2954 121),(R Z7073 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4411 u93 93)⟩,⟨⟨Z940,(R (R Z5562 u93 93) u117 117),Z940,Z940⟩,⟨(R u71 Z2016 71),Z6414,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3418,Z7377,Z3418,Z3418⟩,Z4911⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5084 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1195,(R (R Z5798 u107 107) u117 117),Z1195,Z1195⟩,⟨(R u126 Z2388 126),(R Z6710 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3775,Z7620,Z3775,Z3775⟩⟩,⟨⟨(R u76 Z467 76),(R Z5227 u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u63 Z1557 63),Z6048,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6895,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z4183⟩,⟨⟨(R u7 Z725 7),(R (R Z5384 u107 107) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1833 36),Z6264,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z3105,Z7202,Z3105,Z3105⟩,Z4462⟩,⟨⟨Z997,(R Z5599 u107 107),Z997,Z997⟩,⟨(R u104 Z2080 104),Z6464,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3488,(R Z7453 u80 80),Z3488,Z3488⟩,(R Z4933 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4972 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,(R Z5628 u117 117),Z1046,Z1046⟩,⟨Z2188,Z6530,Z2188,Z2188⟩,⟨Z3574,(R Z7499 u52 52),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z302 7),Z5138,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1235,(R (R Z5853 u114 114) u117 117),Z1235,Z1235⟩,⟨(R (R Z2452 u107 107) u127 127),Z6773,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3829,Z7699,Z3829,Z3829⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z5280 u107 107),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6112 u80 80),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2848,Z6964,Z2848,Z2848⟩,Z4275⟩,⟨⟨(R u65 Z843 65),Z5410,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R Z6328 u80 80),Z1924,Z1924⟩,⟨Z3320,Z7261,Z3320,Z3320⟩,Z4623⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5023 u107 107) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,Z5650,Z1088,Z1088⟩,⟨(R u36 Z2250 36),Z6616,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3670,Z7567,Z3670,Z3670⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5166 u114 114),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u28 (R u27 Z1346 27) 28),Z5978,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6814,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3875,Z7772,Z3875,Z3875⟩⟩,⟨⟨Z647,(R (R Z5336 u93 93) u117 117),Z647,Z647⟩,⟨(R u36 Z1715 36),(R Z6176 u80 80),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u104 Z2916 104),(R Z7014 u52 52),(R u104 Z2916 104),(R u104 Z2916 104)⟩,(R Z4383 u93 93)⟩,⟨⟨Z901,(R (R Z5542 u93 93) u107 107),Z901,Z901⟩,⟨Z1975,Z6376,Z1975,Z1975⟩,⟨Z3375,Z7314,Z3375,Z3375⟩,(R Z4675 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5065,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5777 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2321 u61 61),Z6662,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3733,(R Z7603 u52 52),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z392 1),Z5198,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6018,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2662,Z6852,Z2662,Z2662⟩,⟨Z4102,(R Z7813 u52 52),Z4102,Z4102⟩⟩,⟨⟨(R Z703 u94 94),(R Z5369 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1773 36),Z6218,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z2958 121),(R Z7093 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4434 u107 107)⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z5567 u93 93),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u71 Z2022 71),Z6422,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3427,Z7392,Z3427,Z3427⟩,(R Z4915 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5106 u93 93) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1205,(R (R Z5805 u107 107) u114 114),Z1205,Z1205⟩,⟨(R u126 Z2394 126),Z6725,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3782,(R Z7628 u52 52),Z3782,Z3782⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5231 u93 93) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u93 93),Z6058,(R (R (R Z1600 u87 87) u91 91) u93 93),(R (R (R Z1600 u87 87) u91 91) u93 93)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6911,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4199 u93 93)⟩,⟨⟨(R u71 Z748 71),(R Z5388 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,Z6284,Z1871,Z1871⟩,⟨(R Z3121 u92 92),(R Z7213 u52 52),(R Z3121 u92 92),(R Z3121 u92 92)⟩,(R Z4539 u117 117)⟩,⟨⟨Z1003,Z5610,Z1003,Z1003⟩,⟨(R u57 Z2089 57),Z6472,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3498,(R Z7460 u80 80),Z3498,Z3498⟩,Z4939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4945,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1015,Z5615,Z1015,Z1015⟩,⟨(R u121 Z2126 121),Z6498,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3506,(R (R Z7477 u52 52) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z267,(R Z5112 u93 93),Z267,Z267⟩,⟨Z1222,(R Z5819 u117 117),Z1222,Z1222⟩,⟨Z2406,(R Z6749 u80 80),Z2406,Z2406⟩,⟨Z3791,Z7652,Z3791,Z3791⟩⟩,⟨⟨(R u76 Z482 76),(R Z5241 u114 114),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1606,Z6072,Z1606,Z1606⟩,⟨Z2825,Z6928,Z2825,Z2825⟩,(R Z4231 u114 114)⟩,⟨⟨(R Z779 u12 12),Z5395,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1885,(R Z6298 u80 80),Z1885,Z1885⟩,⟨(R u126 Z3204 126),Z7223,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4562⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4981,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5635,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2198,Z6578,Z2198,Z2198⟩,⟨Z3613,Z7533,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z316 7),(R Z5151 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1288,Z5866,Z1288,Z1288⟩,⟨(R u104 Z2482 104),(R (R Z6791 u52 52) u80 80),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3839,Z7706,Z3839,Z3839⟩⟩,⟨⟨Z599,(R Z5298 u114 114),Z599,Z599⟩,⟨(R u1 Z1672 1),Z6138,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6975,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4295⟩,⟨⟨(R u65 Z856 65),(R (R Z5512 u93 93) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1952 104),(R Z6348 u80 80),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z3325,Z7272,Z3325,Z3325⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5036 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1109,(R Z5741 u114 114),Z1109,Z1109⟩,⟨Z2280,Z6626,Z2280,Z2280⟩,⟨Z3677,Z7580,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z339 7),Z5173,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 (R u27 Z1395 27) 28),Z5988,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨Z2625,Z6823,Z2625,Z2625⟩,⟨Z3884,Z7779,Z3884,Z3884⟩⟩,⟨⟨Z653,(R Z5343 u107 107),Z653,Z653⟩,⟨(R u36 Z1728 36),Z6188,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u57 Z2946 57),(R Z7025 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4399 u93 93) u114 114)⟩,⟨⟨(R Z913 u114 114),(R Z5549 u93 93),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u7 Z1995 7),Z6392,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3385,(R Z7330 u52 52),Z3385,Z3385⟩,Z4699⟩⟩,⟨⟨⟨(R u36 Z157 36),Z5077,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u7 Z1143 7),(R (R Z5790 u107 107) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2346,Z6690,Z2346,Z2346⟩,⟨Z3756,Z7609,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z427 65),Z5203,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6028,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2699,Z6871,Z2699,Z2699⟩,⟨Z4150,(R Z7828 u52 52),Z4150,Z4150⟩⟩,⟨⟨(R u7 Z713 7),(R Z5376 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1814 u100 100),(R Z6236 u80 80),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2964 121),Z7122,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4450⟩,⟨⟨(R u28 Z975 28),(R (R Z5575 u93 93) u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u104 Z2070 104),Z6440,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3446,(R Z7417 u80 80),Z3446,Z3446⟩,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4949,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1021 u92 92),(R Z5620 u107 107),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6508,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3522,(R (R Z7488 u52 52) u80 80),Z3522,Z3522⟩⟩,⟨⟨Z290,Z5119,Z290,Z290⟩,⟨Z1226,(R Z5828 u117 117),Z1226,Z1226⟩,⟨(R u63 Z2415 63),Z6757,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3805,Z7661,Z3805,Z3805⟩⟩,⟨⟨Z493,Z5245,Z493,Z493⟩,⟨Z1614,Z6086,Z1614,Z1614⟩,⟨Z2829,(R Z6937 u80 80),Z2829,Z2829⟩,(R Z4240 u117 117)⟩,⟨⟨(R Z783 u12 12),Z5401,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1895,(R Z6308 u80 80),Z1895,Z1895⟩,⟨(R u63 Z3231 63),Z7232,(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R Z4591 u107 107)⟩⟩,⟨⟨⟨Z35,(R Z4985 u114 114),Z35,Z35⟩,⟨Z1077,(R Z5640 u114 114),Z1077,Z1077⟩,⟨(R Z2214 u59 59),(R Z6594 u52 52),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3647,Z7542,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z320 71),(R Z5157 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1322,Z5962,Z1322,Z1322⟩,⟨(R u57 Z2509 57),(R Z6804 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3859,Z7714,Z3859,Z3859⟩⟩,⟨⟨Z618,(R Z5329 u93 93),Z618,Z618⟩,⟨(R u65 Z1695 65),Z6154,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6986,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4303⟩,⟨⟨Z879,(R Z5516 u93 93),Z879,Z879⟩,⟨(R u104 Z1961 104),Z6358,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3351,(R Z7281 u52 52),Z3351,Z3351⟩,Z4654⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5048,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,(R Z5759 u107 107),Z1118,Z1118⟩,⟨(R (R Z2289 u100 100) u107 107),Z6640,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3712,(R Z7586 u52 52),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z363 71),(R Z5183 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 (R u27 Z1401 27) 28),Z6000,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R (R Z2637 u52 52) u59 59),Z6833,(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩,⟨Z4058,(R Z7792 u52 52),Z4058,Z4058⟩⟩,⟨⟨Z663,Z5347,Z663,Z663⟩,⟨(R (R Z1761 u100 100) u114 114),Z6200,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2951 121),Z7059,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u27 Z919 27),(R (R Z5554 u93 93) u107 107),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6404,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3412,Z7366,Z3412,Z3412⟩,Z4905⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5081,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u7 Z1149 7),(R Z5794 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2382 126),(R Z6704 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3760,(R Z7616 u52 52),Z3760,Z3760⟩⟩,⟨⟨Z459,(R Z5222 u93 93),Z459,Z459⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6042 u80 80),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z6881 u52 52),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z4170,(R Z7849 u52 52),Z4170,Z4170⟩⟩,⟨⟨(R u7 Z720 7),Z5380,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1820 36),Z6252,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u121 Z3046 121),(R Z7193 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4456 u117 117)⟩,⟨⟨Z982,(R (R Z5581 u93 93) u117 117),Z982,Z982⟩,⟨(R u104 (R Z2077 u100 100) 104),Z6448,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z3471,(R Z7437 u80 80),Z3471,Z3471⟩,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4969 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1027,Z5625,Z1027,Z1027⟩,⟨Z2183,Z6524,Z2183,Z2183⟩,⟨Z3547,Z7494,Z3547,Z3547⟩⟩,⟨⟨Z295,(R Z5123 u117 117),Z295,Z295⟩,⟨(R Z1231 u87 87),(R Z5841 u114 114),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R Z2449 u107 107),Z6763,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3826,Z7677,Z3826,Z3826⟩⟩,⟨⟨(R u76 Z576 76),Z5275,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z6100,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2837,Z6951,Z2837,Z2837⟩,Z4262⟩,⟨⟨(R u1 Z817 1),(R Z5406 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1921 u117 117),(R Z6322 u80 80),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3317,Z7257,Z3317,Z3317⟩,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5014,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,Z5645,Z1082,Z1082⟩,⟨Z2245,Z6604,Z2245,Z2245⟩,⟨Z3661,(R Z7550 u52 52),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5161 u107 107) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5972 u80 80),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u57 Z2518 57),Z6810,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3863,(R Z7730 u52 52),Z3863,Z3863⟩⟩,⟨⟨Z625,(R Z5333 u93 93),Z625,Z625⟩,⟨(R u65 Z1704 65),Z6168,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2910 104),Z7009,(R u104 Z2910 104),(R u104 Z2910 104)⟩,(R Z4370 u93 93)⟩,⟨⟨Z888,(R Z5534 u93 93),Z888,Z888⟩,⟨(R u104 Z1966 104),Z6370,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3357,(R Z7298 u80 80),Z3357,Z3357⟩,Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5060,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5770 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6648 u52 52),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3719,Z7599,Z3719,Z3719⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5194 u93 93),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u30 Z1450 30),Z6008,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2658,Z6848,Z2658,Z2658⟩,⟨Z4070,(R Z7801 u52 52),Z4070,Z4070⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5363,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1765,Z6208,Z1765,Z1765⟩,⟨(R u121 Z2955 121),(R Z7076 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4414 u93 93)⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5563 u93 93),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u71 Z2018 71),Z6416,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3422,Z7385,Z3422,Z3422⟩,(R Z4912 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5085,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1197,(R Z5799 u107 107),Z1197,Z1197⟩,⟨(R u126 Z2390 126),(R Z6712 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3776,(R Z7621 u52 52),Z3776,Z3776⟩⟩,⟨⟨(R u76 Z469 76),(R Z5228 u93 93),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u27 Z1558 27),Z6050,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2735,Z6897,Z2735,Z2735⟩,Z4191⟩,⟨⟨(R u71 Z742 71),(R Z5385 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u52 52),Z6268,(R (R (R u36 Z1839 36) u40 40) u52 52),(R (R (R u36 Z1839 36) u40 40) u52 52)⟩,⟨(R Z3118 u128 128),Z7206,(R Z3118 u128 128),(R Z3118 u128 128)⟩,Z4463⟩,⟨⟨Z999,Z5606,Z999,Z999⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6466,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z3489,(R Z7454 u80 80),Z3489,Z3489⟩,Z4934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4973 u93 93) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1047,Z5629,Z1047,Z1047⟩,⟨Z2190,Z6532,Z2190,Z2190⟩,⟨Z3575,Z7506,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z304 7),(R Z5142 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5854 u114 114),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6777 u52 52),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3830,Z7701,Z3830,Z3830⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R (R Z5281 u107 107) u117 117),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z6116,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6965,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4279 u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z5412 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6334 u80 80),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3321,Z7262,Z3321,Z3321⟩,Z4630⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5024 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,Z5712,Z1103,Z1103⟩,⟨(R u36 Z2253 36),Z6618,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3671,Z7571,Z3671,Z3671⟩⟩,⟨⟨Z334,(R Z5168 u117 117),Z334,Z334⟩,⟨(R u28 (R u27 Z1347 27) 28),Z5980,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6815,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3880,(R Z7774 u52 52),Z3880,Z3880⟩⟩,⟨⟨(R Z649 u93 93),(R Z5337 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1720,Z6178,Z1720,Z1720⟩,⟨(R u104 Z2920 104),Z7016,(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R Z4387 u93 93) u107 107)⟩,⟨⟨Z904,(R Z5544 u93 93),Z904,Z904⟩,⟨Z1977,Z6378,Z1977,Z1977⟩,⟨Z3376,Z7324,Z3376,Z3376⟩,(R Z4683 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5068,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5779 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2336,Z6664,Z2336,Z2336⟩,⟨Z3735,Z7604,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z398 1),(R Z5199 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6020,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2663,(R Z6854 u52 52),Z2663,Z2663⟩,⟨Z4103,(R Z7815 u52 52),Z4103,Z4103⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5371,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1782,Z6224,Z1782,Z1782⟩,⟨(R u121 Z2959 121),Z7100,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4435 u107 107)⟩,⟨⟨Z970,(R (R Z5568 u93 93) u117 117),Z970,Z970⟩,⟨(R u71 Z2023 71),Z6424,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3430,(R Z7405 u80 80),Z3430,Z3430⟩,(R Z4917 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5107 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1206,(R (R Z5811 u107 107) u117 117),Z1206,Z1206⟩,⟨Z2401,(R Z6729 u52 52),Z2401,Z2401⟩,⟨Z3784,(R Z7630 u52 52),Z3784,Z3784⟩⟩,⟨⟨(R u76 Z478 76),(R Z5232 u93 93),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R (R Z1601 u87 87) u91 91) u93 93) u127 127),Z6060,(R (R (R (R Z1601 u87 87) u91 91) u93 93) u127 127),(R (R (R (R Z1601 u87 87) u91 91) u93 93) u127 127)⟩,⟨(R u126 Z2812 126),(R Z6915 u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4200 u93 93)⟩,⟨⟨(R u71 Z749 71),Z5390,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1873,(R Z6288 u52 52),Z1873,Z1873⟩,⟨(R (R Z3123 u92 92) u128 128),Z7216,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,Z4548⟩,⟨⟨Z1006,(R Z5611 u114 114),Z1006,Z1006⟩,⟨(R u57 Z2095 57),Z6484,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3500,(R Z7462 u80 80),Z3500,Z3500⟩,Z4941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4946 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1017 u92 92),(R Z5617 u107 107),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u121 Z2128 121),Z6500,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3517,(R Z7478 u80 80),Z3517,Z3517⟩⟩,⟨⟨Z268,(R Z5113 u93 93),Z268,Z268⟩,⟨Z1223,Z5820,Z1223,Z1223⟩,⟨(R u63 Z2407 63),Z6751,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3792,Z7654,Z3792,Z3792⟩⟩,⟨⟨Z483,Z5242,Z483,Z483⟩,⟨(R u30 Z1608 30),Z6074,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2826,Z6929,Z2826,Z2826⟩,Z4234⟩,⟨⟨(R Z780 u12 12),Z5398,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1888,(R Z6300 u80 80),Z1888,Z1888⟩,⟨(R u126 Z3205 126),Z7224,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4570⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4982 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5636,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2207,Z6580,Z2207,Z2207⟩,⟨Z3642,Z7535,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z317 7),Z5152,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 (R u28 Z1299 28) 30),(R Z5869 u117 117),(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,⟨(R u104 Z2485 104),Z6793,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3840,Z7708,Z3840,Z3840⟩⟩,⟨⟨Z605,(R Z5301 u114 114),Z605,Z605⟩,⟨(R u65 Z1689 65),Z6142,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6976,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4298 u117 117)⟩,⟨⟨Z864,(R Z5513 u93 93),Z864,Z864⟩,⟨(R u104 Z1953 104),Z6350,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3326,Z7275,Z3326,Z3326⟩,Z4643⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5038 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1112,(R Z5754 u107 107),Z1112,Z1112⟩,⟨(R u76 Z2281 76),Z6628,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3707,Z7582,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z340 7),Z5176,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 (R u27 Z1396 27) 28),Z5994,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨Z2632,(R Z6827 u52 52),Z2632,Z2632⟩,⟨Z3885,Z7783,Z3885,Z3885⟩⟩,⟨⟨Z654,Z5344,Z654,Z654⟩,⟨Z1729,Z6190,Z1729,Z1729⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z7026,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩,(R Z4402 u93 93)⟩,⟨⟨(R Z914 u114 114),(R (R Z5551 u93 93) u107 107),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u7 Z1996 7),(R Z6394 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3386,Z7337,Z3386,Z3386⟩,Z4703⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5078,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u7 Z1145 7),(R Z5791 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2347,(R Z6694 u52 52),Z2347,Z2347⟩,⟨Z3757,(R Z7610 u52 52),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z428 65),(R Z5204 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6032,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2701,(R Z6872 u52 52),Z2701,Z2701⟩,⟨(R Z4154 u107 107),Z7829,(R Z4154 u107 107),(R Z4154 u107 107)⟩⟩,⟨⟨(R u7 Z714 7),Z5377,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6240,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7139,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4451⟩,⟨⟨Z976,(R (R Z5577 u93 93) u117 117),Z976,Z976⟩,⟨(R u104 Z2071 104),(R Z6442 u52 52),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3447,(R Z7419 u80 80),Z3447,Z3447⟩,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4950,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1022 u92 92),(R (R Z5621 u107 107) u117 117),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6512,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3524,Z7490,Z3524,Z3524⟩⟩,⟨⟨Z291,Z5120,Z291,Z291⟩,⟨Z1228,Z5829,Z1228,Z1228⟩,⟨Z2423,Z6758,Z2423,Z2423⟩,⟨Z3808,(R Z7665 u52 52),Z3808,Z3808⟩⟩,⟨⟨(R Z515 u12 12),(R Z5268 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u30 (R u28 Z1618 28) 30),Z6092,(R u30 (R u28 Z1618 28) 30),(R u30 (R u28 Z1618 28) 30)⟩,⟨(R u63 Z2830 63),(R Z6940 u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4258 u93 93)⟩,⟨⟨(R Z784 u12 12),(R Z5403 u114 114),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1897,(R Z6316 u80 80),Z1897,Z1897⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7239,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4986,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 Z1078 30),(R Z5641 u114 114),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2242,(R Z6596 u52 52),Z2242,Z2242⟩,⟨Z3653,(R Z7544 u52 52),Z3653,Z3653⟩⟩,⟨⟨(R u71 Z322 71),(R Z5158 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5964,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u57 Z2512 57),Z6806,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3860,(R Z7716 u52 52),Z3860,Z3860⟩⟩,⟨⟨Z620,(R Z5330 u93 93),Z620,Z620⟩,⟨(R u65 Z1698 65),Z6160,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),Z7001,(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩,Z4307⟩,⟨⟨Z882,(R (R Z5517 u93 93) u117 117),Z882,Z882⟩,⟨(R u104 Z1962 104),Z6360,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3352,Z7282,Z3352,Z3352⟩,Z4655⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5051 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1121,(R Z5762 u114 114),Z1121,Z1121⟩,⟨Z2295,Z6642,Z2295,Z2295⟩,⟨Z3713,Z7587,Z3713,Z3713⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5184,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u28 (R u27 Z1403 27) 28),Z6002,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨Z2645,Z6835,Z2645,Z2645⟩,⟨Z4059,Z7793,Z4059,Z4059⟩⟩,⟨⟨Z683,(R Z5348 u117 117),Z683,Z683⟩,⟨(R (R Z1762 u100 100) u114 114),Z6202,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 Z2952 121),Z7062,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u27 Z922 27),(R (R Z5556 u93 93) u107 107),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6406,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3413,Z7371,Z3413,Z3413⟩,(R Z4907 u93 93)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5082 u114 114),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1182,(R (R Z5796 u107 107) u114 114),Z1182,Z1182⟩,⟨(R u126 Z2384 126),Z6706,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3762,Z7617,Z3762,Z3762⟩⟩,⟨⟨(R Z461 u12 12),(R Z5225 u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1553,(R Z6044 u80 80),Z1553,Z1553⟩,⟨(R (R Z2716 u100 100) u114 114),(R Z6883 u52 52),(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,(R Z4174 u117 117)⟩,⟨⟨(R u7 Z722 7),(R Z5382 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1822 36),Z6260,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z3071,(R Z7196 u80 80),Z3071,Z3071⟩,Z4458⟩,⟨⟨(R u28 Z984 28),(R (R Z5582 u93 93) u117 117),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6452,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3472,(R Z7438 u80 80),Z3472,Z3472⟩,(R Z4931 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4970 u93 93) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,(R Z5626 u114 114),Z1032,Z1032⟩,⟨Z2185,(R Z6526 u52 52),Z2185,Z2185⟩,⟨Z3548,Z7495,Z3548,Z3548⟩⟩,⟨⟨Z296,Z5124,Z296,Z296⟩,⟨(R Z1232 u87 87),(R Z5843 u117 117),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6764 u80 80),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3827,Z7697,Z3827,Z3827⟩⟩,⟨⟨(R u76 Z581 76),(R Z5277 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6104,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u63 Z2839 63),Z6953,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4263⟩,⟨⟨(R u1 Z823 1),(R Z5408 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1922 u117 117),(R Z6324 u80 80),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3318,Z7258,Z3318,Z3318⟩,(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5016,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u30 Z1084 30),(R Z5647 u117 117),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u36 Z2247 36),Z6606,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3663,(R Z7555 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z329 71),(R Z5163 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 (R u27 Z1342 27) 28),Z5974,(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨(R u121 Z2547 121),Z6811,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3866,Z7769,Z3866,Z3866⟩⟩,⟨⟨Z629,(R (R Z5334 u93 93) u114 114),Z629,Z629⟩,⟨Z1706,Z6172,Z1706,Z1706⟩,⟨Z2911,Z7010,Z2911,Z2911⟩,(R Z4371 u93 93)⟩,⟨⟨Z892,(R Z5537 u93 93),Z892,Z892⟩,⟨Z1968,Z6372,Z1968,Z1968⟩,⟨Z3372,(R Z7301 u80 80),Z3372,Z3372⟩,Z4667⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5063,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u94 94),Z5771,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6650,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3721,Z7601,Z3721,Z3721⟩⟩,⟨⟨Z387,Z5195,Z387,Z387⟩,⟨(R u30 Z1455 30),Z6014,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2660,Z6849,Z2660,Z2660⟩,⟨Z4071,(R Z7806 u52 52),Z4071,Z4071⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5365,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u36 Z1768 36),Z6210,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u121 Z2956 121),(R Z7078 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4415 u93 93)⟩,⟨⟨(R Z966 u87 87),(R Z5564 u93 93),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u71 Z2019 71),Z6418,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3424,(R Z7386 u52 52),Z3424,Z3424⟩,Z4913⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5086,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1201,(R Z5800 u107 107),Z1201,Z1201⟩,⟨(R u126 Z2391 126),Z6714,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3778,Z7622,Z3778,Z3778⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5229 u93 93) u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z6052,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6902 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4192⟩,⟨⟨(R u71 Z745 71),(R (R Z5386 u107 107) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u36 Z1842 36) u52 52),Z6270,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7207,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,(R Z4531 u114 114)⟩,⟨⟨Z1000,(R Z5608 u107 107),Z1000,Z1000⟩,⟨(R u104 (R Z2082 u100 100) 104),Z6468,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨Z3491,(R Z7455 u80 80),Z3491,Z3491⟩,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4974 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1048,Z5630,Z1048,Z1048⟩,⟨Z2193,Z6570,Z2193,Z2193⟩,⟨Z3579,Z7516,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z305 7),(R Z5148 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5857 u114 114) u117 117),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2454,(R Z6780 u80 80),Z2454,Z2454⟩,⟨Z3831,(R Z7703 u52 52),Z3831,Z3831⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5283 u107 107),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1659,Z6120,Z1659,Z1659⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6967,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4286⟩,⟨⟨(R u65 Z851 65),(R Z5413 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z6340 u80 80),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z3322,(R Z7263 u52 52),Z3322,Z3322⟩,Z4631⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5026 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,Z5714,Z1105,Z1105⟩,⟨Z2254,Z6620,Z2254,Z2254⟩,⟨Z3672,Z7572,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z335 7),Z5169,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5982,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6816 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3881,Z7775,Z3881,Z3881⟩⟩,⟨⟨(R Z650 u93 93),(R Z5338 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u36 Z1723 36),Z6180,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u104 Z2923 104),Z7018,(R u104 Z2923 104),(R u104 Z2923 104)⟩,(R Z4390 u93 93)⟩,⟨⟨Z907,(R (R Z5545 u93 93) u114 114),Z907,Z907⟩,⟨(R u7 Z1990 7),Z6380,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3378,Z7325,Z3378,Z3378⟩,(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5071,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),Z5781,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2342,(R Z6666 u52 52),Z2342,Z2342⟩,⟨Z3737,Z7605,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z415 65),Z5200,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z6022 u52 52),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2664,(R Z6861 u52 52),Z2664,Z2664⟩,⟨Z4116,(R Z7817 u52 52),Z4116,Z4116⟩⟩,⟨⟨Z705,(R Z5373 u107 107),Z705,Z705⟩,⟨Z1791,(R Z6226 u52 52),Z1791,Z1791⟩,⟨(R u121 Z2960 121),Z7101,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4439⟩,⟨⟨Z971,(R Z5569 u93 93),Z971,Z971⟩,⟨(R u104 Z2058 104),Z6426,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3441,(R (R Z7409 u52 52) u80 80),Z3441,Z3441⟩,Z4919⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5108 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1207,(R (R Z5812 u107 107) u117 117),Z1207,Z1207⟩,⟨Z2402,Z6742,Z2402,Z2402⟩,⟨Z3786,Z7631,Z3786,Z3786⟩⟩,⟨⟨(R u76 Z479 76),(R Z5233 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z6066,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2813 126),Z6920,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4202⟩,⟨⟨(R u71 Z751 71),(R Z5391 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1876,Z6292,Z1876,Z1876⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7218,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4554 u107 107)⟩,⟨⟨Z1008,Z5612,Z1008,Z1008⟩,⟨(R u121 Z2115 121),(R Z6486 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3501,(R (R Z7466 u52 52) u80 80),Z3501,Z3501⟩,Z4942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4947,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1018 u92 92),(R Z5618 u107 107),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6502,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3519,(R Z7483 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z269,Z5117,Z269,Z269⟩,⟨Z1224,Z5821,Z1224,Z1224⟩,⟨(R u63 Z2409 63),Z6753,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3801,Z7656,Z3801,Z3801⟩⟩,⟨⟨Z485,(R Z5243 u117 117),Z485,Z485⟩,⟨(R u28 Z1611 28),Z6076,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u63 Z2827 63),Z6931,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4235⟩,⟨⟨(R Z781 u12 12),(R Z5399 u117 117),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1893,(R Z6304 u80 80),Z1893,Z1893⟩,⟨(R u126 Z3207 126),(R Z7225 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4571⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4983,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5638 u114 114),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R Z2210 u59 59),Z6588,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3644,Z7539,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z318 71),(R Z5153 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u30 (R u28 Z1300 28) 30),Z5954,(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,⟨(R u104 Z2491 104),Z6795,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3854,(R Z7710 u52 52),Z3854,Z3854⟩⟩,⟨⟨Z606,Z5305,Z606,Z606⟩,⟨(R u65 Z1692 65),Z6144,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2878,Z6979,Z2878,Z2878⟩,(R Z4299 u117 117)⟩,⟨⟨Z875,(R Z5514 u93 93),Z875,Z875⟩,⟨(R u104 Z1954 104),Z6352,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3335,(R Z7276 u52 52),Z3335,Z3335⟩,(R Z4650 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5042 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R (R Z5755 u107 107) u114 114),Z1114,Z1114⟩,⟨(R u76 Z2284 76),Z6632,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3708,Z7584,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z342 7),(R Z5178 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 (R u27 Z1398 27) 28),Z5996,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R (R Z2634 u52 52) u59 59),Z6831,(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,⟨Z3955,(R Z7785 u52 52),Z3955,Z3955⟩⟩,⟨⟨(R u30 Z655 30),Z5345,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6192,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2949 121),Z7031,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4403 u93 93)⟩,⟨⟨(R Z915 u114 114),(R (R Z5552 u93 93) u107 107),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u7 Z1997 7),(R Z6396 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3388,Z7347,Z3388,Z3388⟩,(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5079 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1146 7),(R (R Z5792 u107 107) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2377 126),Z6698,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3758,Z7614,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z430 65),Z5205,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6036,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2710,Z6873,Z2710,Z2710⟩,⟨Z4162,(R Z7830 u52 52),Z4162,Z4162⟩⟩,⟨⟨(R u7 Z716 7),(R Z5378 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6244,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7182,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4453 u117 117)⟩,⟨⟨(R u28 Z978 28),(R Z5578 u93 93),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u104 Z2072 104),(R Z6444 u52 52),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3469,(R (R Z7421 u52 52) u80 80),Z3469,Z3469⟩,(R Z4928 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4966 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5622 u107 107),Z1023,Z1023⟩,⟨Z2177,Z6518,Z2177,Z2177⟩,⟨Z3545,Z7492,Z3545,Z3545⟩⟩,⟨⟨Z293,(R Z5121 u114 114),Z293,Z293⟩,⟨(R Z1229 u87 87),(R Z5832 u117 117),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2431,Z6761,Z2431,Z2431⟩,⟨Z3823,(R Z7671 u52 52),Z3823,Z3823⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z5270,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u30 Z1620 30),(R Z6094 u52 52),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u63 Z2833 63),(R Z6942 u80 80),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4259 u93 93)⟩,⟨⟨Z811,(R (R Z5404 u114 114) u117 117),Z811,Z811⟩,⟨Z1902,(R Z6318 u80 80),Z1902,Z1902⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7242,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4987 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R Z5643 u117 117),Z1079,Z1079⟩,⟨Z2243,Z6600,Z2243,Z2243⟩,⟨Z3656,Z7546,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5159 u107 107) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5968,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u57 Z2515 57),Z6807,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3861,(R Z7721 u52 52),Z3861,Z3861⟩⟩,⟨⟨Z621,(R (R Z5331 u93 93) u107 107),Z621,Z621⟩,⟨(R u65 Z1700 65),(R Z6162 u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z7003,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,Z4308⟩,⟨⟨Z885,(R Z5518 u93 93),Z885,Z885⟩,⟨(R u104 Z1963 104),Z6366,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3353,(R Z7288 u52 52),Z3353,Z3353⟩,(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5057,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1123 u94 94),(R Z5768 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2310,Z6644,Z2310,Z2310⟩,⟨Z3716,Z7597,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z366 71),Z5185,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1405 28),Z6004,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2646,(R Z6837 u52 52),Z2646,Z2646⟩,⟨Z4060,(R Z7796 u52 52),Z4060,Z4060⟩⟩,⟨⟨Z687,Z5349,Z687,Z687⟩,⟨(R Z1763 u114 114),Z6204,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 Z2953 121),Z7064,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u27 Z926 27),(R Z5561 u93 93),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6408,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3415,(R Z7375 u52 52),Z3415,Z3415⟩,Z4908⟩⟩,⟨⟨⟨Z194,Z5083,Z194,Z194⟩,⟨Z1189,(R Z5797 u107 107),Z1189,Z1189⟩,⟨(R u126 Z2386 126),Z6708,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3763,Z7619,Z3763,Z3763⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z5226 u93 93) u107 107),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u27 Z1554 27),Z6046,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2717 u100 100),Z6892,(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z4178⟩,⟨⟨(R u7 Z723 7),(R Z5383 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1827 36),Z6262,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R Z7199 u80 80),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩,Z4459⟩,⟨⟨(R u28 Z987 28),Z5598,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6460,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3473,(R Z7440 u80 80),Z3473,Z3473⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4971 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,Z5627,Z1044,Z1044⟩,⟨Z2187,(R Z6528 u52 52),Z2187,Z2187⟩,⟨Z3550,Z7497,Z3550,Z3550⟩⟩,⟨⟨Z297,Z5125,Z297,Z297⟩,⟨(R Z1233 u87 87),(R Z5847 u117 117),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R Z2451 u127 127),Z6766,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3828,Z7698,Z3828,Z3828⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5279 u107 107) u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6108,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u63 Z2840 63),(R Z6957 u52 52),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4271⟩,⟨⟨(R u65 Z840 65),Z5409,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1923 u117 117),(R Z6326 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3319,Z7259,Z3319,Z3319⟩,(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5018,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 Z1087 30),(R Z5648 u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2248,Z6614,Z2248,Z2248⟩,⟨Z3666,(R Z7564 u52 52),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z331 71),Z5165,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 (R u27 Z1344 27) 28),Z5976,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨(R u121 Z2548 121),Z6812,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3868,Z7770,Z3868,Z3868⟩⟩,⟨⟨(R Z646 u93 93),(R Z5335 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1712,(R Z6174 u80 80),Z1712,Z1712⟩,⟨(R u104 Z2914 104),Z7012,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4379 u93 93)⟩,⟨⟨Z895,(R (R Z5538 u93 93) u117 117),Z895,Z895⟩,⟨Z1969,Z6374,Z1969,Z1969⟩,⟨Z3373,(R Z7303 u80 80),Z3373,Z3373⟩,(R Z4674 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5064 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u94 94),Z5772,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6652,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3722,Z7602,Z3722,Z3722⟩⟩,⟨⟨(R u1 Z389 1),Z5197,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,Z6016,Z1461,Z1461⟩,⟨Z2661,Z6850,Z2661,Z2661⟩,⟨Z4094,Z7812,Z4094,Z4094⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5367 u114 114),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u36 Z1771 36),Z6212,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u121 Z2957 121),Z7089,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4427⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z5566 u93 93) u114 114),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u71 Z2021 71),Z6420,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3425,Z7387,Z3425,Z3425⟩,Z4914⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5102 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1203,(R (R (R Z5803 u107 107) u114 114) u117 117),Z1203,Z1203⟩,⟨(R u126 Z2393 126),Z6718,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3780,Z7627,Z3780,Z3780⟩⟩,⟨⟨Z472,(R Z5230 u93 93),Z472,Z472⟩,⟨(R u63 (R u27 Z1566 27) 63),Z6056,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6905,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4198 u93 93)⟩,⟨⟨(R u71 Z746 71),(R Z5387 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u52 52),Z6272,(R (R (R u36 Z1844 36) u40 40) u52 52),(R (R (R u36 Z1844 36) u40 40) u52 52)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7209,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,Z4535⟩,⟨⟨Z1002,Z5609,Z1002,Z1002⟩,⟨(R u57 Z2086 57),Z6470,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3495,(R Z7457 u80 80),Z3495,Z3495⟩,(R Z4938 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4975 u93 93) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,(R Z5632 u114 114),Z1049,Z1049⟩,⟨Z2194,Z6572,Z2194,Z2194⟩,⟨Z3583,(R Z7520 u52 52),Z3583,Z3583⟩⟩,⟨⟨(R u7 Z309 7),Z5149,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1270 121),(R (R Z5858 u114 114) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2461,(R Z6787 u80 80),Z2461,Z2461⟩,⟨Z3833,Z7704,Z3833,Z3833⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z5288 u117 117),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u1 Z1663 1),Z6124,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z6969 u52 52),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,(R Z4291 u114 114)⟩,⟨⟨(R u65 Z853 65),Z5415,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z6342 u52 52) u80 80),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z3323,Z7264,Z3323,Z3323⟩,Z4632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5031,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1106,Z5715,Z1106,Z1106⟩,⟨(R u36 Z2256 36),(R Z6622 u52 52),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3674,(R Z7576 u52 52),Z3674,Z3674⟩⟩,⟨⟨(R u7 Z336 7),Z5170,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u27 Z1358 27),Z5984,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6817,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3882,Z7776,Z3882,Z3882⟩⟩,⟨⟨(R Z651 u93 93),Z5341,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u36 Z1724 36),Z6182,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2926 u128 128),(R Z7020 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R Z4391 u93 93)⟩,⟨⟨Z911,(R Z5546 u93 93),Z911,Z911⟩,⟨(R u7 Z1992 7),Z6386,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3382,Z7326,Z3382,Z3382⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5074 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5783 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2344,(R Z6668 u52 52),Z2344,Z2344⟩,⟨Z3738,Z7606,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z418 65),Z5201,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z6024 u52 52),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2665,(R Z6867 u52 52),Z2665,Z2665⟩,⟨Z4138,(R Z7821 u52 52),Z4138,Z4138⟩⟩,⟨⟨(R u7 Z707 7),Z5374,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1803,(R Z6228 u52 52),Z1803,Z1803⟩,⟨(R u121 Z2962 121),(R Z7105 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4440⟩,⟨⟨(R u28 Z972 28),(R Z5570 u93 93),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u104 Z2059 104),Z6428,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3443,(R Z7414 u80 80),Z3443,Z3443⟩,Z4921⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5110 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1219,(R Z5817 u114 114),Z1219,Z1219⟩,⟨Z2403,(R Z6746 u52 52),Z2403,Z2403⟩,⟨Z3787,(R Z7632 u52 52),Z3787,Z3787⟩⟩,⟨⟨(R u76 Z480 76),Z5237,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),Z6068,(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨(R u126 Z2818 126),Z6923,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4203⟩,⟨⟨(R Z754 u80 80),(R Z5393 u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1877,(R Z6294 u80 80),Z1877,Z1877⟩,⟨(R u126 Z3197 126),Z7220,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4555 u107 107)⟩,⟨⟨Z1009,(R Z5613 u117 117),Z1009,Z1009⟩,⟨(R u121 Z2117 121),(R Z6488 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3503,(R Z7468 u80 80),Z3503,Z3503⟩,(R Z4943 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28479 ok28479)
