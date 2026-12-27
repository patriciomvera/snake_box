import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s29192 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112155958018059) (lf 155653) (lf 155653)) (node (lf 100617059360931) (lf 8412580083304722071596) (lf 100617059360931) (lf 100617059360931)) (node (lf 6107586579) (lf 972868784883023880) (lf 6107586579) (lf 6107586579)) (lf 1720439936224313406)) (node (node (lf 81000833945388945089052676) (lf 125355869110316) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 1035940071326974004) (lf 16040452263) (lf 16040452263)) (node (lf 6376087639) (lf 15570403340) (lf 6376087639) (lf 6376087639)) (lf 3457325)) (node (node (lf 10537312389) (lf 85765396955164) (lf 10537312389) (lf 10537312389)) (node (lf 103366039781530) (lf 8043699256020504772672) (lf 103366039781530) (lf 103366039781530)) (node (lf 128108608643239) (lf 12349341728) (lf 128108608643239) (lf 128108608643239)) (lf 3482023)) (node (node (lf 14966841503) (lf 94563771711528) (lf 14966841503) (lf 14966841503)) (node (lf 15369543875) (lf 1117012562409111638) (lf 15369543875) (lf 15369543875)) (node (lf 958563) (lf 909828291610361904) (lf 958563) (lf 958563)) (lf 85764591550475))) (node (node (node (lf 1597575) (lf 1026940570868416602) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 9150503889449974857772) (lf 11745468587) (lf 11745468587)) (node (lf 52232775721031) (lf 999907975236206600) (lf 52232775721031) (lf 52232775721031)) (lf 3227913)) (node (node (lf 1187979) (lf 119858981978166) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 1035953265466703924) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1585320401457348640) (lf 96766955749396) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3473729)) (node (node (lf 120407060603027) (lf 85767678754844) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292335) (lf 9150566950839874437184) (lf 12819292335) (lf 12819292335)) (node (lf 136355080093924) (lf 1044928583044513828) (lf 136355080093924) (lf 136355080093924)) (lf 3219847)) (node (node (lf 123705863938193) (lf 1008906378532012072) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166964745) (lf 9150612001129799385178) (lf 48933166964745) (lf 48933166964745)) (node (lf 991349) (lf 13154844740) (lf 991349) (lf 991349)) (lf 112159246352424))) (node (node (node (lf 4630683653) (lf 136347495776267) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577771) (lf 8486529189186280128556) (lf 130304007577771) (lf 130304007577771)) (node (lf 52233044189267) (lf 6125012663782550487052) (lf 52233044189267) (lf 52233044189267)) (lf 3227925)) (node (node (lf 1140957193) (lf 15033172040) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461588500) (lf 1116992771199664182) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 7181459523) (lf 96767089967126) (lf 7181459523) (lf 7181459523)) (lf 3391835)) (node (node (lf 88521223397525) (lf 864776897476165660) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557171361) (lf 126450683002952) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315742765) (lf 8781541981979301953572) (lf 7315742765) (lf 7315742765)) (lf 9060024331)) (node (node (lf 11476967587) (lf 123151745466408) (lf 11476967587) (lf 11476967587)) (node (lf 51132458688581) (lf 666609712007053320) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577781943) (lf 108864402407486) (lf 16577781943) (lf 16577781943)) (lf 1116987274648551468))) (node (node (node (lf 1630343) (lf 12885426216) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 981890277923356724) (lf 3288719403) (lf 3288719403)) (node (lf 122060489244826) (lf 1044926382410612748) (lf 122060489244826) (lf 122060489244826)) (lf 3211553)) (node (node (lf 10134659219) (lf 16643981398) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 9150566945342316298294) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 130307766132933) (lf 93468823470106) (lf 130307766132933) (lf 130307766132933)) (lf 3539301)) (node (node (lf 2214846487) (lf 8265123215508996046876) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 8265123241897275113548) (lf 14161584323) (lf 14161584323)) (node (lf 909415) (lf 118758396592166) (lf 909415) (lf 909415)) (lf 1138760)) (node (node (lf 88255274378863047984037892) (lf 1026915279751774252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129756131000460) (lf 999881586956746760) (lf 129756131000460) (lf 129756131000460)) (node (lf 1153058410315186392) (lf 1071984267951456326) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 918834384642424843)))) (node (node (node (node (lf 286739) (lf 1008918473160097803) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 94563771940908) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728659) (lf 891809487940616200) (lf 1728659) (lf 1728659)) (lf 141303889002688)) (node (node (lf 95118293049477) (lf 589876) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477615) (lf 123151745466420) (lf 4362477615) (lf 4362477615)) (node (lf 123710025195679) (lf 6125012668180596998164) (lf 123710025195679) (lf 123710025195679)) (lf 3375413)) (node (node (lf 10256777031044682629126) (lf 1008892084880736284) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548445) (lf 918839884214009920) (lf 1548445) (lf 1548445)) (node (lf 135805324288199) (lf 108862389141536) (lf 135805324288199) (lf 135805324288199)) (lf 3424627)) (node (node (lf 53328528793629) (lf 94565113888808) (lf 53328528793629) (lf 53328528793629)) (node (lf 15369543813) (lf 1117015860944044118) (lf 15369543813) (lf 15369543813)) (node (lf 974899) (lf 7305766433879904206896) (lf 974899) (lf 974899)) (lf 85766739034123))) (node (node (node (lf 1335443) (lf 119853881704459) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 1035922479141011500) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 14898937864) (lf 52232641372183) (lf 52232641372183)) (lf 3195149)) (node (node (lf 1695889) (lf 12885491776) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 1117019159478976564) (lf 3691421747) (lf 3691421747)) (node (lf 123710025179297) (lf 1071957876316946452) (lf 123710025179297) (lf 123710025179297)) (lf 3342661)) (node (node (lf 8043492070650799079562) (lf 1035913683047710748) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356162593) (lf 9150593972437638709312) (lf 35738356162593) (lf 35738356162593)) (node (lf 16644907236) (lf 7969786163542802956324) (lf 16644907236) (lf 16644907236)) (lf 3441021)) (node (node (lf 1008894837821505680) (lf 1026926274868150312) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1663051) (lf 9150612004428334268512) (lf 1663051) (lf 1663051)) (node (lf 991351) (lf 972886383511928902) (lf 991351) (lf 991351)) (lf 123154362794024))) (node (node (node (lf 13221601413) (lf 10469572636) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 9150620983040286703660) (lf 97318390243469) (lf 97318390243469)) (node (lf 51133398212635) (lf 7969687071156861091852) (lf 51133398212635) (lf 51133398212635)) (lf 3211543)) (node (node (lf 3288473609) (lf 16643981384) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 8412634131997808754742) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15369789603) (lf 107762206408726) (lf 15369789603) (lf 15369789603)) (lf 3277149)) (node (node (lf 103914386186381) (lf 1008892084880998428) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197630113) (lf 1026940568519524424) (lf 141300197630113) (lf 141300197630113)) (node (lf 7315693645) (lf 8191327236412815376420) (lf 7315693645) (lf 7315693645)) (lf 10470121500)) (node (node (lf 12013854883) (lf 1117012562409111592) (lf 12013854883) (lf 12013854883)) (node (lf 12249124496039062568972) (lf 127552744161288) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1693419988264583256) (lf 118760409858116) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 9060286516))) (node (node (node (lf 106507) (lf 14630469672) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 1116998268757737524) (lf 4228243499) (lf 4228243499)) (node (lf 6241869901) (lf 8191120057635816423436) (lf 6241869901) (lf 6241869901)) (lf 3162407)) (node (node (lf 10403111059) (lf 14630600794) (lf 10403111059) (lf 10403111059)) (node (lf 12886417590) (lf 9150593966940080570422) (lf 12886417590) (lf 12886417590)) (node (lf 1062977070778040516) (lf 1044957169676173338) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3457383)) (node (node (lf 4228112407) (lf 9150566931048665137180) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 9150566957436944203852) (lf 15235342531) (lf 15235342531)) (node (lf 16040902862) (lf 1044957170481479718) (lf 16040902862) (lf 16040902862)) (lf 1106006)) (node (node (lf 125355869642914) (lf 7527091331768779194412) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989319) (lf 747685501624123400) (lf 6375989319) (lf 6375989319)) (node (lf 1153058409375531192) (lf 15571026008) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 918839882200645643)))) (node (node (node (node (lf 1106053) (lf 119852807929867) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 94565114118188) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564352149) (lf 108863999754248) (lf 14564352149) (lf 14564352149)) (lf 3260675)) (node (node (lf 6346382602072256233604) (lf 15033172020) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477609) (lf 1008926169741606964) (lf 4362477609) (lf 4362477609)) (node (lf 1008928926708908190) (lf 6125039689778361270292) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522869)) (node (node (lf 100065692762246) (lf 774704901304713244) (lf 100065692762246) (lf 100065692762246)) (node (lf 1564735) (lf 1026926274868330560) (lf 1564735) (lf 1564735)) (node (lf 135805189808295) (lf 122056528871456) (lf 135805189808295) (lf 135805189808295)) (lf 3375481)) (node (node (lf 10625612834976808796176) (lf 4832264232) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687899719) (lf 1117019159478976598) (lf 56630687899719) (lf 56630687899719)) (node (lf 13651122103079349665842) (lf 118759067680816) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1026906483658555403))) (node (node (node (lf 1089541) (lf 1117012563684425818) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 8412697176895033917484) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777753) (lf 127558247759880) (lf 1777753) (lf 1777753)) (lf 3211535)) (node (node (lf 1302663) (lf 123158187999296) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 864791191127326774) (lf 12282388627) (lf 12282388627)) (node (lf 123709958062240) (lf 122055723565076) (lf 123709958062240) (lf 123709958062240)) (lf 3260747)) (node (node (lf 15944730714125) (lf 8264961085922410414108) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926222913568) (lf 112155958018120) (lf 175926222913568) (lf 175926222913568)) (node (lf 13355938164705535475786) (lf 12349374500) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3359103)) (node (node (lf 1008911880453062800) (lf 7114129448) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 120410416455883) (lf 1117018059967381604) (lf 120410416455883) (lf 120410416455883)) (node (lf 974951) (lf 127556906319946) (lf 974951) (lf 974951)) (lf 94561490010123))) (node (node (node (lf 882795696851353733) (lf 123155772080156) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 130303739076749) (lf 100061329932340) (lf 130303739076749) (lf 130303739076749)) (node (lf 12765570287955625000986) (lf 6125039685380314759180) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3162395)) (node (node (lf 11879456909) (lf 125358016593996) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 1008906378532274230) (lf 105015777091735) (lf 105015777091735)) (node (lf 55531981545509) (lf 15570485270) (lf 55531981545509) (lf 55531981545509)) (lf 3440993)) (node (node (lf 103914386137229) (lf 8265060165114212745244) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602263833815416992) (lf 125351439925320) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15906676909) (lf 96768163708966) (lf 15906676909) (lf 15906676909)) (lf 11543830572)) (node (node (lf 8338730055520019054755) (lf 136347495776296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886871749) (lf 9932275720) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303956299961) (lf 111063962566726) (lf 141303956299961) (lf 141303956299961)) (lf 119855827861556))) (node (node (node (lf 1155211) (lf 868392) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 123151745351732) (lf 11879702699) (lf 11879702699)) (node (lf 6241755165) (lf 909828289194442764) (lf 6241755165) (lf 6241755165)) (lf 3457321)) (node (node (lf 14161240211) (lf 15033253984) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 918839882200711232) (lf 136352328261814) (lf 136352328261814)) (node (lf 1062977070777794724) (lf 1044925284241145888) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3457387)) (node (node (lf 10805829783) (lf 1026906484061798428) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 9150593979034708475980) (lf 1613893) (lf 1613893)) (node (lf 131407076245678) (lf 909828291207708714) (lf 131407076245678) (lf 131407076245678)) (lf 14630469643)) (node (node (lf 125355869642884) (lf 8412535047308448284716) (lf 125355869642884) (lf 125355869642884)) (node (lf 14966972619) (lf 792723697592205320) (lf 14966972619) (lf 14966972619)) (node (lf 2105533) (lf 15973810286) (lf 2105533) (lf 2105533)) (lf 105560230330379)))) (node (node (node (node (lf 1597573) (lf 136348502523990) (lf 1597573) (lf 1597573)) (node (lf 1333091880732508196) (lf 8265060173910305767468) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14497235092) (lf 130854232637448) (lf 14497235092) (lf 14497235092)) (lf 3482023)) (node (node (lf 7527046286980775231620) (lf 16643981364) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751766673) (lf 1026943867054456884) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332690051105) (lf 90169885884436) (lf 53332690051105) (lf 53332690051105)) (lf 3350935)) (node (node (lf 10404098780955983101962) (lf 8412490002516081475612) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11732417495893667069982) (lf 8265123235300205346880) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9076843046387410583718) (lf 91270471270436) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473785)) (node (node (lf 10625756967207516209168) (lf 123151745187880) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 126457663250566) (lf 1008926170412744794) (lf 126457663250566) (lf 126457663250566)) (node (lf 1859795) (lf 8781650074967428808752) (lf 1859795) (lf 1859795)) (lf 3489988615))) (node (node (node (lf 1409392645) (lf 125351439925259) (lf 1409392645) (lf 1409392645)) (node (lf 11068532857727317475340) (lf 8412724198492798189612) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526963769417) (lf 7305577262904345001996) (lf 66526963769417) (lf 66526963769417)) (lf 3326223)) (node (node (lf 1695903) (lf 136352327729216) (lf 1695903) (lf 1695903)) (node (lf 1387137825643986964) (lf 981884780365283382) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1859683) (lf 6493992586751244533782) (lf 1859683) (lf 1859683)) (lf 3490125)) (node (node (lf 51129237020685) (lf 864776896133988380) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115691323553) (lf 112157300195400) (lf 106115691323553) (lf 106115691323553)) (node (lf 1941613) (lf 1071957877390688292) (lf 1941613) (lf 1941613)) (lf 3473791)) (node (node (lf 2886000675) (lf 1035940071326973992) (lf 2886000675) (lf 2886000675)) (node (lf 981897982156300426) (lf 127555160940592) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7986798647) (lf 15973417070) (lf 7986798647) (lf 7986798647)) (lf 981879282806915083))) (node (node (node (lf 319495) (lf 136349911810076) (lf 319495) (lf 319495)) (node (lf 8707709976289488486540) (lf 100062672109620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122610245066955) (lf 1044923083875680268) (lf 122610245066955) (lf 122610245066955)) (lf 3391773)) (node (node (lf 1812111379) (lf 15033172054) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 8265123229802647207990) (lf 105015642841255) (lf 105015642841255)) (node (lf 107598678076771388835266596) (lf 87971265249306) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375461)) (node (node (lf 846763051944411276) (lf 9150503880653881835548) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033746499) (lf 1008918473160179788) (lf 5033746499) (lf 5033746499)) (node (lf 7449960551) (lf 12349390886) (lf 7449960551) (lf 7449960551)) (lf 12214919222)) (node (node (lf 55528357437477) (lf 918828887084269612) (lf 55528357437477) (lf 55528357437477)) (node (lf 129756131049668) (lf 792716001010696200) (lf 129756131049668) (lf 129756131049668)) (node (lf 141303956185305) (lf 130855172161606) (lf 141303956185305) (lf 141303956185305)) (lf 125351036878859))) (node (node (node (lf 1155085) (lf 11543314476) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 136347495497780) (lf 11745452199) (lf 11745452199)) (node (lf 6510338139) (lf 8781541968785162420236) (lf 6510338139) (lf 6510338139)) (lf 3309867)) (node (node (lf 29139004465157) (lf 15435907174) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819194011) (lf 1035933474257174592) (lf 12819194011) (lf 12819194011)) (node (lf 13208400242012121219110) (lf 7305676353091263610912) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375473)) (node (node (lf 12819095707) (lf 819749693805658152) (lf 12819095707) (lf 12819095707)) (node (lf 11953832472922519257092) (lf 1008926169741606998) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 202317522370608) (lf 8781559999676346351658) (lf 202317522370608) (lf 202317522370608)) (lf 15436144742)) (node (node (lf 30239724199971) (lf 7527136367765052981292) (lf 30239724199971) (lf 30239724199971)) (node (lf 16040845519) (lf 999889283538255880) (lf 16040845519) (lf 16040845519)) (lf 210014640652382) (lf 119852807815179))))) (node (node (node (node (node (lf 286725) (lf 981896878013235276) (lf 286725) (lf 286725)) (node (lf 127005338427555) (lf 864785693569187884) (lf 127005338427555) (lf 127005338427555)) (node (lf 12470404365078690807826) (lf 127554489204744) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 17249018081)) (node (node (lf 81000834017446539126980612) (lf 126455380754476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 112157300195380) (lf 16040583343) (lf 16040583343)) (node (lf 6376054863) (lf 8781650055176219508748) (lf 6376054863) (lf 6376054863)) (lf 3522861)) (node (node (lf 85771907383428) (lf 819740897712603164) (lf 85771907383428) (lf 85771907383428)) (node (lf 104465551409306) (lf 8265060184905422045248) (lf 104465551409306) (lf 104465551409306)) (node (lf 135805726957799) (lf 7305766425083811184672) (lf 135805726957799) (lf 135805726957799)) (lf 3539313)) (node (node (lf 8191210140627843104918) (lf 981879282806915112) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15369609413) (lf 1026943867054456918) (lf 15369609413) (lf 15369609413)) (node (lf 958547) (lf 12349472816) (lf 958547) (lf 958547)) (lf 774704900767711243))) (node (node (node (lf 1204363) (lf 1026940568519524363) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 981879282807259180) (lf 11611234467) (lf 11611234467)) (node (lf 52232775720983) (lf 127556636950536) (lf 52232775720983) (lf 52232775720983)) (lf 3260681)) (node (node (lf 1187975) (lf 125356540198966) (lf 1187975) (lf 1187975)) (node (lf 105564995960976) (lf 125351439925300) (lf 105564995960976) (lf 105564995960976)) (node (lf 1585320401457315872) (lf 855785094202769428) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3506497)) (node (node (lf 14698127515) (lf 981870486713958428) (lf 14698127515) (lf 14698127515)) (node (lf 12819292319) (lf 8412724209487914467392) (lf 12819292319) (lf 12819292319)) (node (lf 15638249700) (lf 828759099465662500) (lf 15638249700) (lf 15638249700)) (lf 3375485)) (node (node (lf 123708011454621) (lf 918839882200645672) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166948361) (lf 1035947768177016922) (lf 48933166948361) (lf 48933166948361)) (node (lf 958565) (lf 127556503666756) (lf 958565) (lf 958565)) (lf 112155286634507))) (node (node (node (lf 4630814725) (lf 10469310492) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 1026915280154820652) (lf 95119232770189) (lf 95119232770189)) (node (lf 52233044189259) (lf 6272586616372495335436) (lf 52233044189259) (lf 52233044189259)) (lf 3277077)) (node (node (lf 2214731789) (lf 15301640264) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 918834385313693750) (lf 1499191) (lf 1499191)) (node (lf 7181459491) (lf 891813891356016662) (lf 7181459491) (lf 7181459491)) (lf 3440987)) (node (node (lf 88521223397517) (lf 918820090991411228) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557105825) (lf 7114244168) (lf 106115557105825) (lf 106115557105825)) (node (lf 893029) (lf 118758262374436) (lf 893029) (lf 893029)) (lf 105562176487435)) (node (node (lf 12013838499) (lf 1008926169741606952) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 693631310173929480) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039929) (lf 118760007204926) (lf 2039929) (lf 2039929)) (lf 1116987273641295883))) (node (node (node (lf 40134925950981) (lf 589864) (lf 40134925950981) (lf 40134925950981)) (node (lf 3288719399) (lf 1008911876090232884) (lf 3288719399) (lf 3288719399)) (node (lf 122060489179290) (lf 828755799320117260) (lf 122060489179290) (lf 122060489179290)) (lf 3244321)) (node (node (lf 10403094675) (lf 123159932829786) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 8412724203990356328502) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 130307766132901) (lf 12349292570) (lf 130307766132901) (lf 130307766132901)) (lf 3359079)) (node (node (lf 6375612447) (lf 8412697168098940895260) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 8412697194487219961932) (lf 15235326147) (lf 15235326147)) (node (lf 909391) (lf 122056931524646) (lf 909391) (lf 909391)) (lf 13690830855)) (node (node (lf 125905692565667) (lf 94565113954348) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 127553415331848) (lf 1695823) (lf 1695823)) (node (lf 1153058410315186360) (lf 122059347443786) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 1008906378532012043)))) (node (node (node (node (lf 548883) (lf 1008918476045942860) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 981879282807144492) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698569923) (lf 11811553288) (lf 14698569923) (lf 14698569923)) (lf 3162371)) (node (node (lf 112710479093893) (lf 13690830900) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416605737) (lf 125351037157428) (lf 35737416605737) (lf 35737416605737)) (node (lf 123160269373646) (lf 7305604288900155785236) (lf 123160269373646) (lf 123160269373646)) (lf 3391797)) (node (node (lf 10256777044239291965446) (lf 1026906483658653724) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953559213) (lf 9150503900445091135552) (lf 12953559213) (lf 12953559213)) (node (lf 135805324288167) (lf 1044943975939096608) (lf 135805324288167) (lf 135805324288167)) (lf 3473779)) (node (node (lf 35736342732817) (lf 1116987273641295912) (lf 35736342732817) (lf 35736342732817)) (node (lf 1026932878448541828) (lf 125351439925334) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811091) (lf 107763951239216) (lf 811091) (lf 811091)) (lf 918820090991050763))) (node (node (node (lf 1597587) (lf 1117012562409111559) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 94565114232876) (lf 26941055131685) (lf 26941055131685)) (node (lf 65426780905495) (lf 1900552) (lf 65426780905495) (lf 65426780905495)) (lf 3244301)) (node (node (lf 1302667) (lf 112163071557696) (lf 1302667) (lf 1302667)) (node (lf 3557187603) (lf 136347495776308) (lf 3557187603) (lf 3557187603)) (node (lf 141302345490593) (lf 107762072190996) (lf 141302345490593) (lf 141302345490593)) (lf 3342663)) (node (node (lf 1286173) (lf 819740898920677404) (lf 1286173) (lf 1286173)) (node (lf 175926223028272) (lf 1026926275271098432) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030076801099) (lf 1044931881579446308) (lf 61030076801099) (lf 61030076801099)) (lf 3473789)) (node (node (lf 1008911880453079196) (lf 1116998268757737512) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 58829979623499) (lf 1035951066711900256) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147495) (lf 127556637884486) (lf 8121147495) (lf 8121147495)) (lf 7113867275))) (node (node (node (lf 11074183301) (lf 112160655638556) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 1116987273641803820) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232909840411) (lf 8191048000041778364428) (lf 52232909840411) (lf 52232909840411)) (lf 3227927)) (node (node (lf 3288604689) (lf 13690912844) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 918834386655871030) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504007363) (lf 108861718052886) (lf 15504007363) (lf 15504007363)) (lf 3277151)) (node (node (lf 88521223348365) (lf 85769021095964) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933595545776) (lf 1035947767908483144) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315693613) (lf 1044957170347261988) (lf 7315693613) (lf 7315693613)) (lf 1105960)) (node (node (lf 15235080355) (lf 1026943867054456872) (lf 15235080355) (lf 15235080355)) (node (lf 12249124504285601153036) (lf 693635708220506120) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 206716307144792) (lf 122058944790596) (lf 206716307144792) (lf 206716307144792)) (lf 4832264203))) (node (node (node (lf 221195) (lf 15033172008) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 112155286896692) (lf 7449468971) (lf 7449468971)) (node (lf 6241869853) (lf 1044928581433901068) (lf 6241869853) (lf 6241869853)) (lf 3260711)) (node (node (lf 12013723795) (lf 136354072559706) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 1026920777712959542) (lf 136352328261814) (lf 136352328261814)) (node (lf 1062977070778040484) (lf 6125057710773940551712) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3359083)) (node (node (lf 6375596055) (lf 8412724189696705167388) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 8412724216084984234060) (lf 14161633475) (lf 14161633475)) (node (lf 16040902830) (lf 1071984265803972646) (lf 16040902830) (lf 16040902830)) (lf 1138774)) (node (node (lf 1026915284114751620) (lf 819749695953223724) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731143) (lf 792721498568917000) (lf 7449731143) (lf 7449731143)) (node (lf 893021) (lf 130856380121176) (lf 893021) (lf 893021)) (lf 105558888153099)))) (node (node (node (node (lf 1138821) (lf 123151745466379) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 1116987273641525292) (lf 22542605918217) (lf 22542605918217)) (node (lf 14161584277) (lf 1507336) (lf 14161584277) (lf 14161584277)) (lf 3318163)) (node (node (lf 7526974222789667537028) (lf 15301640244) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362477585) (lf 1026940568519524404) (lf 4362477585) (lf 4362477585)) (node (lf 123160269275294) (lf 7305631310497920057364) (lf 123160269275294) (lf 123160269275294)) (lf 3359031)) (node (node (lf 100066162565254) (lf 7527046286976412385308) (lf 100066162565254) (lf 100066162565254)) (node (lf 4362592311) (lf 1035933474257289280) (lf 4362592311) (lf 4362592311)) (node (lf 9076870068535266394310) (lf 15570567200) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408249)) (node (node (lf 10625756950164884652048) (lf 112155286732840) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217821735768159698950) (lf 136347495776342) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023651) (lf 122057602613296) (lf 2023651) (lf 2023651)) (lf 85769020735499))) (node (node (node (lf 872488965) (lf 123154362876000) (lf 872488965) (lf 872488965)) (node (lf 11068262641749675245580) (lf 8486484153190006341676) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53332287348809) (lf 130857453862920) (lf 53332287348809) (lf 53332287348809)) (lf 3244303)) (node (node (lf 1433735) (lf 125357211287616) (lf 1433735) (lf 1433735)) (node (lf 1466531) (lf 9150449851752004452406) (lf 1466531) (lf 1466531)) (node (lf 1153045214564909216) (lf 15570468884) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3375437)) (node (node (lf 18143888187405) (lf 8412535038512355262492) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421873) (lf 981896874993221704) (lf 106115691421873) (lf 106115691421873)) (node (lf 13355938164705535475754) (lf 972878685588357156) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3383707)) (node (node (lf 1335331) (lf 981896874993221672) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 1117019159479009382) (lf 120410282221763) (lf 120410282221763)) (node (lf 974935) (lf 14497022040) (lf 974935) (lf 974935)) (lf 94567060275244))) (node (node (node (lf 1105927) (lf 125354795368476) (lf 1105927) (lf 1105927)) (node (lf 6936768500368374268044) (lf 981884780365135924) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12765570287955624935450) (lf 6272613637970259607564) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3195163)) (node (node (lf 11879587985) (lf 13691076684) (lf 11879587985) (lf 11879587985)) (node (lf 135802505339063) (lf 1026920777310191670) (lf 135802505339063) (lf 135802505339063)) (node (lf 13134604257418382426180) (lf 6051252716781923729434) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3490145)) (node (node (lf 720662262378037388) (lf 8412634117704157593628) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 126450951569480) (lf 4765294659) (lf 4765294659)) (node (lf 15906480301) (lf 7969786164642314584102) (lf 15906480301) (lf 15906480301)) (lf 11543085067)) (node (node (lf 1351717) (lf 819749693805723692) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 127553281097736) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905775456473) (lf 118760544075846) (lf 136905775456473) (lf 136905775456473)) (lf 119852807651339))) (node (node (node (lf 1269899) (lf 16643981352) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 125351037042740) (lf 11879702695) (lf 11879702695)) (node (lf 12839366271999406604316) (lf 12349177868) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3162411)) (node (node (lf 7748434236364146507923) (lf 136354475212896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 105558888218688) (lf 16644571321) (lf 16644571321)) (node (lf 1892455) (lf 6494001599448057430048) (lf 1892455) (lf 1892455)) (lf 3506539)) (node (node (lf 12819112095) (lf 1035913683316555804) (lf 12819112095) (lf 12819112095)) (node (lf 42336097181763) (lf 1026932872340865100) (lf 42336097181763) (lf 42336097181763)) (node (lf 7449976881) (lf 12349423658) (lf 7449976881) (lf 7449976881)) (lf 15033491552)) (node (node (lf 1368103) (lf 819749697295401004) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 891802890870751240) (lf 16040714443) (lf 16040714443)) (node (lf 1941693) (lf 8781650096957661364312) (lf 1941693) (lf 1941693)) (lf 1116998269764829248)))) (node (node (node (node (lf 1138823) (lf 1008926169741606919) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 8412634126500250615852) (lf 1400875) (lf 1400875)) (node (lf 118761350267028) (lf 13153894408) (lf 118761350267028) (lf 118761350267028)) (lf 3383707)) (node (node (lf 139275) (lf 105565330604086) (lf 139275) (lf 139275)) (node (lf 864788446912544912) (lf 1035951066443415604) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690018337) (lf 1044925283435839508) (lf 53332690018337) (lf 53332690018337)) (lf 3375425)) (node (node (lf 87421711769747) (lf 774704904928591900) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575607) (lf 8412697187890150195264) (lf 12953575607) (lf 12953575607)) (node (lf 9076870068535266164902) (lf 7969741127546529169444) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506553)) (node (node (lf 106113677910173) (lf 100060390408232) (lf 106113677910173) (lf 106113677910173)) (node (lf 1035941177349128326) (lf 9150593986731289870426) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859763) (lf 1071984266475061296) (lf 1859763) (lf 1859763)) (lf 3489988619))) (node (node (node (lf 2483134469) (lf 1117018059967332363) (lf 2483134469) (lf 2483134469)) (node (lf 11068532859376786243596) (lf 8486511174787770613804) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16711950553) (lf 7969660049559096819724) (lf 16711950553) (lf 16711950553)) (lf 3457297)) (node (node (lf 1695919) (lf 13690830920) (lf 1695919) (lf 1695919)) (node (lf 1387172460461703204) (lf 1008906378532159542) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6913040483) (lf 1044925283570057238) (lf 6913040483) (lf 6913040483)) (lf 3277139)) (node (node (lf 10478164982626875818004) (lf 8043645193033766928412) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 141300197744817) (lf 119852807929928) (lf 141300197744817) (lf 141300197744817)) (node (lf 893035) (lf 8191237164420267802660) (lf 893035) (lf 893035)) (lf 3506559)) (node (node (lf 3422871587) (lf 112157300195368) (lf 3422871587) (lf 3422871587)) (node (lf 981896882577490058) (lf 1507445) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7986667575) (lf 127557845844056) (lf 7986667575) (lf 7986667575)) (lf 1026915279751708683))) (node (node (node (lf 581639) (lf 11543085096) (lf 581639) (lf 581639)) (node (lf 8707709974640019669132) (lf 1116992771199516724) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610245066907) (lf 828752500785184780) (lf 122610245066907) (lf 122610245066907)) (lf 3473693)) (node (node (lf 3422724115) (lf 15301640278) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 8412697182392592056374) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13134604257418382180388) (lf 7969714100451206758426) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3391845)) (node (node (lf 846764701413179532) (lf 981870486714236956) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5570650179) (lf 1026932871938097228) (lf 5570650179) (lf 5570650179)) (node (lf 909419) (lf 127555698212902) (lf 909419) (lf 909419)) (lf 12886007872)) (node (node (lf 55528894308389) (lf 94563771777068) (lf 55528894308389) (lf 55528894308389)) (node (lf 112713499443340) (lf 101165136265224) (lf 112713499443340) (lf 112713499443340)) (node (lf 141303956185273) (lf 1044953874094030918) (lf 141303956185273) (lf 141303956185273)) (lf 7113965579))) (node (node (node (lf 42334217707533) (lf 11543429164) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819226795) (lf 981896874993221684) (lf 12819226795) (lf 12819226795)) (node (lf 6510338135) (lf 111060070252556) (lf 6510338135) (lf 6510338135)) (lf 3375405)) (node (node (lf 1243008891726479364) (lf 136354877866086) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 104466222563498) (lf 105560230395968) (lf 104466222563498) (lf 104466222563498)) (node (lf 13208400242012120989734) (lf 7305703374689027883040) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3408241)) (node (node (lf 14966579355) (lf 864785690750451752) (lf 14966579355) (lf 14966579355)) (node (lf 11953940561512599404548) (lf 1026940568519524438) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 202317522370608) (lf 122057199960106) (lf 202317522370608) (lf 202317522370608)) (lf 15435874315)) (node (node (lf 88858040197222780681601030) (lf 864785692227010604) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1071978770998051014) (lf 127554354970632) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 210014640652350) (lf 9060565064))))) (node (node (node (node (node (lf 155659) (lf 981896874993221643) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 9150449846254446313516) (lf 127005875298467) (lf 127005875298467)) (node (lf 1794259) (lf 11408850952) (lf 1794259) (lf 1794259)) (lf 17249018049)) (node (node (lf 95118293082253) (lf 11543593004) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 1117004865827602484) (lf 1450033) (lf 1450033)) (node (lf 105784551419033653416149022) (lf 82473304375316) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178801)) (node (node (lf 1237015) (lf 918820090991149084) (lf 1237015) (lf 1237015)) (node (lf 1581245) (lf 8412634137495366893632) (lf 1581245) (lf 1581245)) (node (lf 131407277777095) (lf 7305793446681575456800) (lf 131407277777095) (lf 131407277777095)) (lf 3359091)) (node (node (lf 1318945) (lf 1008900880973791272) (lf 1318945) (lf 1318945)) (node (lf 13758931077) (lf 1035951066443415638) (lf 13758931077) (lf 13758931077)) (node (lf 974947) (lf 127555698294832) (lf 974947) (lf 974947)) (lf 85765396856843))) (node (node (node (lf 1335435) (lf 1026940571136852058) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 1008900880974135340) (lf 11745452195) (lf 11745452195)) (node (lf 48934106488855) (lf 13556596744) (lf 48934106488855) (lf 48934106488855)) (lf 3293449)) (node (node (lf 1302673) (lf 12214681654) (lf 1302673) (lf 1302673)) (node (lf 105564995944592) (lf 1117018059967332404) (lf 105564995944592) (lf 105564995944592)) (node (lf 1585320401323098144) (lf 12349243412) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3522881)) (node (node (lf 14698143899) (lf 1008892084880834588) (lf 14698143899) (lf 14698143899)) (node (lf 864796144030826654) (lf 8486511185782886891584) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136355080093924) (lf 7305703376888051138596) (lf 136355080093924) (lf 136355080093924)) (lf 3391869)) (node (node (lf 123708011454609) (lf 105558888153128) (lf 123708011454609) (lf 123708011454609)) (node (lf 1477229061188665412) (lf 1117012562409242714) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 958517) (lf 1071964475802632260) (lf 958517) (lf 958517)) (lf 9060401192))) (node (node (node (lf 10000375941) (lf 94568469331996) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 9150611975841031946284) (lf 130303739125925) (lf 130303739125925)) (node (lf 52233044189211) (lf 7010456379322219577356) (lf 52233044189211) (lf 52233044189211)) (lf 3326229)) (node (node (lf 3288473613) (lf 15435874376) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 8043699250522946633782) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504023779) (lf 12349259798) (lf 15504023779) (lf 15504023779)) (lf 3473755)) (node (node (lf 103914654638235) (lf 85767678918684) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115288670369) (lf 136347495612488) (lf 106115288670369) (lf 106115288670369)) (node (lf 893005) (lf 122056797306916) (lf 893005) (lf 893005)) (lf 9060401163)) (node (node (lf 15235063971) (lf 1026940568519524392) (lf 15235063971) (lf 15235063971)) (node (lf 51132458688525) (lf 720652908340805640) (lf 51132458688525) (lf 51132458688525)) (node (lf 1693419988264583256) (lf 15570812990) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 100059182432267))) (node (node (node (lf 9740061023700435124228) (lf 13690830888) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449485359) (lf 1026926274868150324) (lf 7449485359) (lf 7449485359)) (node (lf 120410617757850) (lf 7453250294686092181516) (lf 120410617757850) (lf 120410617757850)) (lf 3277089)) (node (node (lf 12013707411) (lf 125358956118106) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 8486511180285328752694) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 128108474179749) (lf 108861986488346) (lf 128108474179749) (lf 128108474179749)) (lf 3408231)) (node (node (lf 2080595991) (lf 8486484144393913319452) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 8486484170782192386124) (lf 13624729795) (lf 13624729795)) (node (lf 909359) (lf 15570616358) (lf 909359) (lf 909359)) (lf 13691314252)) (node (node (lf 125905692565637) (lf 1116987273641361452) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 720660604922314760) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315055288) (lf 15570911306) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 100062672109579)))) (node (node (node (node (lf 548899) (lf 112157300195339) (lf 548899) (lf 548899)) (node (lf 1035927981531652230) (lf 1026915279751938092) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698569875) (lf 972874282441244680) (lf 14698569875) (lf 14698569875)) (lf 3195139)) (node (node (lf 112711552835717) (lf 704564) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288703017) (lf 7114244148) (lf 3288703017) (lf 3288703017)) (node (lf 1008928926708908190) (lf 7969687075554907602964) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424565)) (node (node (lf 819742003734659206) (lf 1035913683047612444) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559197) (lf 981890277923536960) (lf 12953559197) (lf 12953559197)) (node (lf 128108608413863) (lf 111061412429856) (lf 128108608413863) (lf 128108608413863)) (lf 3539315)) (node (node (lf 53328528777233) (lf 100059182432296) (lf 53328528777233) (lf 53328528777233)) (node (lf 47833655337027) (lf 1117018059967332438) (lf 47833655337027) (lf 47833655337027)) (node (lf 811059) (lf 108863462883376) (lf 811059) (lf 811059)) (lf 85767678558219))) (node (node (node (lf 1597603) (lf 1117012563415990362) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 1116987273641639980) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511432038939215151174) (lf 15972810760) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293453)) (node (node (lf 1433739) (lf 12885606464) (lf 1433739) (lf 1433739)) (node (lf 1499315) (lf 8043645207327418089526) (lf 1499315) (lf 1499315)) (node (lf 141302345441441) (lf 108861583835156) (lf 141302345441441) (lf 141302345441441)) (lf 3457353)) (node (node (lf 18143888236565) (lf 7527091322972686172188) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028256) (lf 1035933474525855808) (lf 175926223028256) (lf 175926223028256)) (node (lf 61030076604459) (lf 882806693040783396) (lf 61030076604459) (lf 61030076604459)) (lf 3506557)) (node (node (lf 8265006124671624773776) (lf 112155286896680) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 99739700883462732043010058) (lf 9150621011627589025888) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147479) (lf 1071965575314260038) (lf 8121147479) (lf 8121147479)) (lf 136348502523944))) (node (node (node (lf 13221666949) (lf 10469687324) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 100060390408244) (lf 130304007577741) (lf 130304007577741)) (node (lf 50033349713947) (lf 8781343810401557757964) (lf 50033349713947) (lf 50033349713947)) (lf 3277079)) (node (node (lf 10035244966473436856328) (lf 119860458373196) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 101717107957927) (lf 9150503894947532996662) (lf 101717107957927) (lf 101717107957927)) (node (lf 15504007331) (lf 118757322850326) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 103914654638229) (lf 918820091662532636) (lf 103914654638229) (lf 103914654638229)) (node (lf 9445602264933595545760) (lf 119853881704520) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315497005) (lf 1071984265669754916) (lf 7315497005) (lf 7315497005)) (lf 327691)) (node (node (lf 12013887651) (lf 123152416636968) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939107644646129676) (lf 720657306387382280) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 141303956300009) (lf 15570862148) (lf 141303956300009) (lf 141303956300009)) (lf 112159246352436))) (node (node (node (lf 352267) (lf 15301640232) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 5771952180) (lf 4228243495) (lf 4228243495)) (node (lf 6510321741) (lf 1044931879968833548) (lf 6510321741) (lf 6510321741)) (lf 3309863)) (node (node (lf 14161207443) (lf 125359358771296) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 9150611981338590085174) (lf 136352328261814) (lf 136352328261814)) (node (lf 1044961022799544484) (lf 6493992592248802672672) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3391851)) (node (node (lf 6375858207) (lf 1008892085552283676) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 8486511192379956658252) (lf 15235375299) (lf 15235375299)) (node (lf 131407076245678) (lf 7305703380186586021930) (lf 131407076245678) (lf 131407076245678)) (lf 14630469639)) (node (node (lf 125355399856260) (lf 8043600165833586163756) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449862223) (lf 10737680392) (lf 7449862223) (lf 7449862223)) (node (lf 208914994790492) (lf 15571075166) (lf 208914994790492) (lf 208914994790492)) (lf 1008911876090232843)))) (node (node (node (node (lf 1204357) (lf 125351037157387) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 918828887755554860) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564237461) (lf 118759604551688) (lf 14564237461) (lf 14564237461)) (lf 3326211)) (node (node (lf 7527046280383705464964) (lf 15435874356) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91880723694654925561987088) (lf 119853881704500) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610177917086) (lf 87970862596116) (lf 122610177917086) (lf 122610177917086)) (lf 3424567)) (node (node (lf 819742003734659206) (lf 8043555121041219354652) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592303) (lf 105560230510656) (lf 4362592303) (lf 4362592303)) (node (lf 9076870068535266394278) (lf 828753601907441700) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424633)) (node (node (lf 10625756967207516225564) (lf 5771788328) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 113263053914246) (lf 8412724223781565628506) (lf 113263053914246) (lf 113263053914246)) (node (lf 2023635) (lf 15570698288) (lf 2023635) (lf 2023635)) (lf 1116978477548142603))) (node (node (node (lf 1409359877) (lf 123152416636939) (lf 1409359877) (lf 1409359877)) (node (lf 11068532859376786292772) (lf 981879283881033772) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 66526963769431) (lf 6051198665889813790732) (lf 66526963769431) (lf 66526963769431)) (lf 3260687)) (node (node (lf 1695879) (lf 126456722931776) (lf 1695879) (lf 1695879)) (node (lf 1466515) (lf 918834384642572342) (lf 1466515) (lf 1466515)) (node (lf 140752589668512) (lf 7305631311597431685142) (lf 140752589668512) (lf 140752589668512)) (lf 3391821)) (node (node (lf 51129505521685) (lf 819740901202378780) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691389105) (lf 1008918473160097864) (lf 106115691389105) (lf 106115691389105)) (node (lf 13355938164705535279146) (lf 999900283352629284) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3408255)) (node (node (lf 2617548835) (lf 1008918473160097832) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 9933070356) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974903) (lf 14899675230) (lf 974903) (lf 974903)) (lf 918828887084204043))) (node (node (node (lf 73735) (lf 126454307012636) (lf 73735) (lf 73735)) (node (lf 8707709976289488486564) (lf 1008906378532012084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12765561280206010400794) (lf 7305631306099873546252) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3244315)) (node (node (lf 96767761850508) (lf 136353133035596) (lf 96767761850508) (lf 96767761850508)) (node (lf 101717107859607) (lf 100062672371766) (lf 101717107859607) (lf 101717107859607)) (node (lf 13134604257418382426148) (lf 6125039693076896153626) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3514795)) (node (node (lf 846764701413228692) (lf 8486421093999130017820) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5033730115) (lf 136347495776328) (lf 5033730115) (lf 5033730115)) (node (lf 130307430383788) (lf 1044931881713664038) (lf 130307430383788) (lf 130307430383788)) (lf 1105972)) (node (node (lf 55528894275619) (lf 864785690750517292) (lf 55528894275619) (lf 55528894275619)) (node (lf 130305886871693) (lf 738672804676943880) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905775456441) (lf 122059079008326) (lf 136905775456441) (lf 136905775456441)) (lf 123151745187851))) (node (node (node (lf 1400971) (lf 11543150636) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 126450682888244) (lf 12819243183) (lf 12819243183)) (node (lf 1826911) (lf 127555697999884) (lf 1826911) (lf 1826911)) (lf 3195179)) (node (node (lf 1220629) (lf 15301689444) (lf 1220629) (lf 1220629)) (node (lf 12819259563) (lf 981890277923422272) (lf 12819259563) (lf 12819259563)) (node (lf 61029808136231) (lf 7305658338692754096160) (lf 61029808136231) (lf 61029808136231)) (lf 3539307)) (node (node (lf 14966595743) (lf 1116978477548781596) (lf 14966595743) (lf 14966595743)) (node (lf 55530505150531) (lf 1035940071595622476) (lf 55530505150531) (lf 55530505150531)) (node (lf 24696963180) (lf 127555698245674) (lf 24696963180) (lf 24696963180)) (lf 15033171979)) (node (node (lf 30239724216359) (lf 9150404810258172526636) (lf 30239724216359) (lf 30239724216359)) (node (lf 14966972615) (lf 11006148616) (lf 14966972615) (lf 14966972615)) (node (lf 17181802684) (lf 1071984269159415896) (lf 17181802684) (lf 17181802684)) (lf 9060401224)))) (node (node (node (node (lf 1204359) (lf 1008926169741606923) (lf 1204359) (lf 1204359)) (node (lf 10994466657705893576714) (lf 8486421102795223040044) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14094467220) (lf 13288128520) (lf 14094467220) (lf 14094467220)) (lf 3178761)) (node (node (lf 253969) (lf 12214403126) (lf 253969) (lf 253969)) (node (lf 105564995961004) (lf 123152416636980) (lf 105564995961004) (lf 105564995961004)) (node (lf 1585320401457348696) (lf 91269397528596) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408193)) (node (node (lf 10671595675) (lf 85766739230748) (lf 10671595675) (lf 10671595675)) (node (lf 12953575599) (lf 8486484164185122619456) (lf 12953575599) (lf 12953575599)) (node (lf 9076870067985174806694) (lf 1044926384021225508) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539321)) (node (node (lf 123705863954589) (lf 918834384642424872) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166964805) (lf 8486529214475047567450) (lf 48933166964805) (lf 48933166964805)) (node (lf 1728691) (lf 12752191550) (lf 1728691) (lf 1728691)) (lf 100059182333959))) (node (node (node (lf 4630618117) (lf 136347495776263) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292645) (lf 1008900881645305900) (lf 97318390292645) (lf 97318390292645)) (node (lf 16644833497) (lf 6272568601973985820684) (lf 16644833497) (lf 16644833497)) (lf 3178773)) (node (node (lf 7600842271574581133446) (lf 704584) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387172460461703188) (lf 1026920777310076982) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 7181475939) (lf 6494001593950499291158) (lf 7181475939) (lf 7181475939)) (lf 3359063)) (node (node (lf 10478164982626875817996) (lf 8265006121918684200988) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 141300197744801) (lf 123151745466440) (lf 141300197744801) (lf 141300197744801)) (node (lf 7315742821) (lf 108862657576996) (lf 7315742821) (lf 7315742821)) (lf 3539327)) (node (node (lf 6644097059) (lf 1117004865827602472) (lf 6644097059) (lf 6644097059)) (node (lf 981897982089117834) (lf 1900661) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130791) (lf 1071978769453793374) (lf 16712130791) (lf 16712130791)) (lf 94565113888779))) (node (node (node (lf 1237127) (lf 426024) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488437388) (lf 105557948629044) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610245001371) (lf 90169349013516) (lf 122610245001371) (lf 122610245001371)) (lf 3490077)) (node (node (lf 5570207763) (lf 15435874390) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 8486484158687564480566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 128108474425541) (lf 828752501724708890) (lf 128108474425541) (lf 128108474425541)) (lf 3424613)) (node (node (lf 1302559) (lf 1008892084881113116) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 112157300277324) (lf 13356277955) (lf 13356277955)) (node (lf 7449960527) (lf 107763280150566) (lf 7449960527) (lf 7449960527)) (lf 12885426187)) (node (node (lf 55528894341157) (lf 981879282806980652) (lf 55528894341157) (lf 55528894341157)) (node (lf 129756131049612) (lf 891795194289242120) (lf 129756131049612) (lf 129756131049612)) (node (lf 141303956054201) (lf 8781623065464292442182) (lf 141303956054201) (lf 141303956054201)) (lf 136347495333899))) (node (node (node (lf 42334217805837) (lf 119858310889516) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 1008918473160097844) (lf 16040452267) (lf 16040452267)) (node (lf 6510338127) (lf 8191264172823892541452) (lf 6510338127) (lf 6510338127)) (lf 3391789)) (node (node (lf 10182836931262867980292) (lf 16643981418) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 104466222563482) (lf 1116998268757803072) (lf 104466222563482) (lf 104466222563482)) (node (lf 131407277777123) (lf 1044931881311010848) (lf 131407277777123) (lf 131407277777123)) (lf 3441009)) (node (node (lf 12819095703) (lf 94562832187432) (lf 12819095703) (lf 12819095703)) (node (lf 13758931139) (lf 1035947767908483158) (lf 13758931139) (lf 13758931139)) (node (lf 24696946736) (lf 882806693846089776) (lf 24696946736) (lf 24696946736)) (lf 16644104312)) (node (node (lf 88859811084653856798556166) (lf 8043645201829859950636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 891803990382395400) (lf 1728595) (lf 1728595)) (lf 210014640521278) (lf 7114129419))))) (node (node (node (node (node (lf 286731) (lf 981896878281670732) (lf 286731) (lf 286731)) (node (lf 819750800901554310) (lf 918828887084433452) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728707) (lf 101166881308680) (lf 1728707) (lf 1728707)) (lf 17248821441)) (node (node (lf 112710479126669) (lf 136350985551916) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416622121) (lf 119852807929908) (lf 35737416622121) (lf 35737416622121)) (node (lf 123710025195727) (lf 6051225691885624573972) (lf 123710025195727) (lf 123710025195727)) (lf 3211569)) (node (node (lf 10256632915856606773254) (lf 981870486713860124) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548461) (lf 8486421113790339317824) (lf 1548461) (lf 1548461)) (node (lf 131407277777063) (lf 107762877497376) (lf 131407277777063) (lf 131407277777063)) (lf 3391859)) (node (node (lf 35736342749213) (lf 1026915279751708712) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907840311429) (lf 123152416637014) (lf 125907840311429) (lf 125907840311429)) (node (lf 974931) (lf 1071957878195994672) (lf 974931) (lf 974931)) (lf 864776894657298443))) (node (node (node (lf 1597579) (lf 119855827992666) (lf 1597579) (lf 1597579)) (node (lf 783720904639398026) (lf 1026915279752052780) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 47834326425623) (lf 14496235528) (lf 47834326425623) (lf 47834326425623)) (lf 3178765)) (node (node (lf 1433745) (lf 136351656640566) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 126450951569460) (lf 1466419) (lf 1466419)) (node (lf 141302345490649) (lf 999900282278887444) (lf 141302345490649) (lf 141302345490649)) (lf 3547567)) (node (node (lf 14698111123) (lf 1026906483658752028) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 1008911876761583680) (lf 1581121) (lf 1581121)) (node (lf 16644907238) (lf 96768029491236) (lf 16644907238) (lf 16644907238)) (lf 3416479)) (node (node (lf 864779649745649808) (lf 981890277923356712) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1477229061188648968) (lf 1026943867457142880) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2023543) (lf 13289062470) (lf 2023543) (lf 2023543)) (lf 119852807553035))) (node (node (node (lf 11074117765) (lf 10469408796) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 1035922479409578028) (lf 130303739125901) (lf 130303739125901)) (node (lf 51133398278219) (lf 7305604284502109274124) (lf 51133398278219) (lf 51133398278219)) (lf 3162391)) (node (node (lf 2214731785) (lf 868424) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 8265060179407863906358) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15369789635) (lf 972878684648833046) (lf 15369789635) (lf 15369789635)) (lf 3490139)) (node (node (lf 86322065875085) (lf 981870486714122268) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197695665) (lf 1008926169741606984) (lf 141300197695665) (lf 141300197695665)) (node (lf 892973) (lf 15570599972) (lf 892973) (lf 892973)) (lf 10470088732)) (node (node (lf 11476983971) (lf 119853881704488) (lf 11476983971) (lf 11476983971)) (node (lf 12249124504285601153092) (lf 9395339272) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 206716307161204) (lf 108864805060676) (lf 206716307161204) (lf 206716307161204)) (lf 105557411659787))) (node (node (node (lf 1138699) (lf 704552) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 105560230330420) (lf 3154468903) (lf 3154468903)) (node (lf 6510321755) (lf 7969759128750899150860) (lf 6510321755) (lf 6510321755)) (lf 3227941)) (node (node (lf 14161191059) (lf 126458467762266) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 1008906379203444790) (lf 136902151184567) (lf 136902151184567)) (node (lf 130307497435301) (lf 15570518042) (lf 130307497435301) (lf 130307497435301)) (lf 3424615)) (node (node (lf 4228112411) (lf 981870487788011548) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 981896876067078220) (lf 14161600707) (lf 14161600707)) (node (lf 7449960551) (lf 8191327237512327004198) (lf 7449960551) (lf 7449960551)) (lf 13690830859)) (node (node (lf 94569074278532) (lf 819749695013699628) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989323) (lf 738678302235164680) (lf 6375989323) (lf 6375989323)) (node (lf 1121531562716496056) (lf 122060286967896) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 1116992771199516683)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117004865827602443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1035922479140896812) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564352197) (lf 127555160375304) (lf 14564352197) (lf 14564352197)) (lf 3227907)) (node (node (lf 112711552966797) (lf 14630469684) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477613) (lf 136347495612468) (lf 4362477613) (lf 4362477613)) (node (lf 123160269373598) (lf 6051252713483388846100) (lf 123160269373598) (lf 123160269373598)) (lf 3473717)) (node (node (lf 86871553228934) (lf 85769020833820) (lf 86871553228934) (lf 86871553228934)) (node (lf 12684992669) (lf 1008911876090413120) (lf 12684992669) (lf 12684992669)) (node (lf 127008828350631) (lf 118757993938976) (lf 127008828350631) (lf 127008828350631)) (lf 3252619)) (node (node (lf 53330676293661) (lf 105557411659816) (lf 53330676293661) (lf 53330676293661)) (node (lf 47834058006599) (lf 126450951569494) (lf 47834058006599) (lf 47834058006599)) (node (lf 679987) (lf 1044943977012838448) (lf 679987) (lf 679987)) (lf 981870486713761803))) (node (node (node (lf 7158066364012550996100) (lf 1117012562409111563) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 8265123224305089069100) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151126) (lf 999917870841004040) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162383)) (node (node (lf 1695883) (lf 119859653066816) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 8265006136212335362102) (lf 12282388643) (lf 12282388643)) (node (lf 140752589668568) (lf 118757188632596) (lf 140752589668568) (lf 140752589668568)) (lf 3490121)) (node (node (lf 18143888236557) (lf 8043600157037493141532) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187619047604256) (lf 1116998268758081600) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 58830516477995) (lf 909828290805055524) (lf 58830516477995) (lf 58830516477995)) (lf 3539325)) (node (node (lf 1008911880453079184) (lf 5771952168) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 113813212455107) (lf 1117015860944126048) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121147447) (lf 13557497930) (lf 8121147447) (lf 8121147447)) (lf 136347495235595))) (node (node (node (lf 13221798021) (lf 119857237147676) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 918834384642424884) (lf 103915460010125) (lf 103915460010125)) (node (lf 12765570287955625001034) (lf 6051252709085342334988) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3293463)) (node (node (lf 10805715085) (lf 123158993305676) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091751) (lf 981884780365398070) (lf 105015777091751) (lf 105015777091751)) (node (lf 1876069) (lf 122055857782806) (lf 1876069) (lf 1876069)) (lf 3408225)) (node (node (lf 103914654638221) (lf 8043699236229295472668) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933595480224) (lf 123152416637000) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906676941) (lf 7305703377987562766374) (lf 15906676941) (lf 15906676941)) (lf 1138728)) (node (node (lf 15235113123) (lf 1035953265466703912) (lf 15235113123) (lf 15235113123)) (node (lf 12249124504285601103884) (lf 891794094777597960) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 141303956299993) (lf 1044953873959813188) (lf 141303956299993) (lf 141303956299993)) (lf 112155286732811))) (node (node (node (lf 614411) (lf 15435874344) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 119852807815220) (lf 7449468967) (lf 7449468967)) (node (lf 6510321693) (lf 8781442889593360089100) (lf 6510321693) (lf 6510321693)) (lf 3424553)) (node (node (lf 12013756563) (lf 126458870415456) (lf 12013756563) (lf 12013756563)) (node (lf 16644513974) (lf 1116992771199942710) (lf 16644513974) (lf 16644513974)) (node (lf 1062975421309026468) (lf 7305649331493499338784) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3441003)) (node (node (lf 10805829787) (lf 9150593952646429409308) (lf 10805829787) (lf 10805829787)) (node (lf 8338874188302428700867) (lf 1008918473831350348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040706222) (lf 1044931881982099498) (lf 16040706222) (lf 16040706222)) (lf 14630838362)) (node (node (lf 1026915284114751620) (lf 8264961094718503436332) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 127554086502408) (lf 13893198023) (lf 13893198023)) (node (lf 2105581) (lf 130856782774366) (lf 2105581) (lf 2105581)) (lf 1026926274868150283)))) (node (node (node (node (lf 1335429) (lf 7114244107) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 8043699245025388494892) (lf 26940786647049) (lf 26940786647049)) (node (lf 14497235140) (lf 15570763784) (lf 14497235140) (lf 14497235140)) (lf 3449251)) (node (node (lf 7527046286980976582794) (lf 868404) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751783085) (lf 1117012562409111604) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843297) (lf 7969714097152671875092) (lf 1843297) (lf 1843297)) (lf 3309887)) (node (node (lf 1269787) (lf 8264916049926136627228) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 1116998268757917760) (lf 4362592287) (lf 4362592287)) (node (lf 8781695141208057757862) (lf 7305658340891777351716) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3449251)) (node (node (lf 10625756967207516225552) (lf 119852807651368) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 126457193447558) (lf 8486511200076538052698) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023603) (lf 8191327243009885143088) (lf 2023603) (lf 2023603)) (lf 94560953106443))) (node (node (node (lf 2483101701) (lf 1117015860944044043) (lf 2483101701) (lf 2483101701)) (node (lf 11068532859376786292748) (lf 9150566939844758159404) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 66526426882121) (lf 6124985642184786214924) (lf 66526426882121) (lf 66526426882121)) (lf 3293455)) (node (node (lf 1433759) (lf 12885770304) (lf 1433759) (lf 1433759)) (node (lf 29140480991253) (lf 100061330079798) (lf 29140480991253) (lf 29140480991253)) (node (lf 140752589619360) (lf 6125057705276382412822) (lf 140752589619360) (lf 140752589619360)) (lf 3457357)) (node (node (lf 51129505521677) (lf 864776895194464284) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691389089) (lf 1026932871938015304) (lf 106115691389089) (lf 106115691389089)) (node (lf 13355929156955920744490) (lf 127555698196516) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3441023)) (node (node (lf 2885984291) (lf 1026932871938015272) (lf 2885984291) (lf 2885984291)) (node (lf 927853687049044106) (lf 999887086058979360) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7986798679) (lf 1900728) (lf 7986798679) (lf 7986798679)) (lf 94567060389932))) (node (node (node (lf 188423) (lf 10469851164) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 1026920777309929524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12765570287405265141786) (lf 7969714092754625363980) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3375389)) (node (node (lf 1543675923) (lf 14630469718) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 1116992771199778870) (lf 135802102669479) (lf 135802102669479)) (node (lf 13134604253569890156580) (lf 7305631313796454940698) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3539297)) (node (node (lf 846764701413228684) (lf 918820093004709916) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5570601027) (lf 981896874993303628) (lf 5570601027) (lf 5570601027)) (node (lf 1957999) (lf 909828290939273254) (lf 1957999) (lf 1957999)) (lf 1138740)) (node (node (lf 29140078370853) (lf 94562832252972) (lf 29140078370853) (lf 29140078370853)) (node (lf 130305886822541) (lf 747680004065902600) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905775325369) (lf 15570878534) (lf 136905775325369) (lf 136905775325369)) (lf 123154631229492))) (node (node (node (lf 1663115) (lf 105564659515436) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 7114129460) (lf 16040468655) (lf 16040468655)) (node (lf 53332690034775) (lf 108861046964236) (lf 53332690034775) (lf 53332690034775)) (lf 3244331)) (node (node (lf 29139004465171) (lf 136354743648356) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819259547) (lf 1026926274868215872) (lf 12819259547) (lf 12819259547)) (node (lf 13208400242012121219142) (lf 1044926383752790048) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3285391)) (node (node (lf 10671579287) (lf 94561490010152) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 1117004865827848268) (lf 55530505183301) (lf 55530505183301)) (node (lf 202317522370608) (lf 108863060230186) (lf 202317522370608) (lf 202317522370608)) (lf 15301927012)) (node (node (lf 56628540153895) (lf 864785691287486508) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714439) (lf 972867685371379720) (lf 16040714439) (lf 16040714439)) (node (lf 7449862207) (lf 1071984269562069086) (lf 7449862207) (lf 7449862207)) (lf 9328836680)))) (node (node (node (node (lf 1335431) (lf 1008926172627337306) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 918828889097732140) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14497120404) (lf 972886377069330440) (lf 14497120404) (lf 14497120404)) (lf 3211529)) (node (node (lf 81605370723245044590002182) (lf 12214517814) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318457409680) (lf 1117015860944044084) (lf 97318457409680) (lf 97318457409680)) (node (lf 12986944728738600517664) (lf 1044926382947483668) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3440961)) (node (node (lf 10537361555) (lf 918820090991247388) (lf 10537361555) (lf 10537361555)) (node (lf 12953575583) (lf 981890278997311552) (lf 12953575583) (lf 12953575583)) (node (lf 136904835916005) (lf 828755800930730020) (lf 136904835916005) (lf 136904835916005)) (lf 3187075)) (node (node (lf 106113677893777) (lf 981884780365135912) (lf 106113677893777) (lf 106113677893777)) (node (lf 40136939708425) (lf 1026940568922259546) (lf 40136939708425) (lf 40136939708425)) (node (lf 135255098540210) (lf 999903583229689918) (lf 135255098540210) (lf 135255098540210)) (lf 100059182333963))) (node (node (node (lf 2483200005) (lf 136348502524010) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 9150593961442522431532) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794139) (lf 6051225687487578062860) (lf 1794139) (lf 1794139)) (lf 3195157)) (node (node (lf 1187857) (lf 14630469704) (lf 1187857) (lf 1187857)) (node (lf 11363716796102272647188) (lf 100062672257078) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 7181492323) (lf 91269531746326) (lf 7181492323) (lf 7181492323)) (lf 3359067)) (node (node (lf 10478164980977407000588) (lf 8486367050803601473564) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557171377) (lf 125351037157448) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315742797) (lf 1044943976207532068) (lf 7315742797) (lf 7315742797)) (lf 1105931)) (node (node (lf 11208532131) (lf 119852807929896) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 1071978764957499486) (lf 1679437) (lf 1679437)) (node (lf 16712130743) (lf 130857454469230) (lf 16712130743) (lf 16712130743)) (lf 94567328989228))) (node (node (node (lf 1368199) (lf 12214255656) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 105558888153140) (lf 1433647) (lf 1433647)) (node (lf 122060489244874) (lf 1044925282898968588) (lf 122060489244874) (lf 122060489244874)) (lf 3522845)) (node (node (lf 1812127763) (lf 868438) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 981884781439172662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 125909316706469) (lf 7453250302382673575962) (lf 125909316706469) (lf 125909316706469)) (lf 3457381)) (node (node (lf 2214846491) (lf 85769021210652) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 1117004865827684428) (lf 13624713411) (lf 13624713411)) (node (lf 7449960495) (lf 108862791794726) (lf 7449960495) (lf 7449960495)) (lf 1105992)) (node (node (lf 55528894275589) (lf 1008900880973856812) (lf 55528894275589) (lf 55528894275589)) (node (lf 1062962225558880396) (lf 10066509832) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136904835801273) (lf 8781650087062056714310) (lf 136904835801273) (lf 136904835801273)) (lf 100064618414134))) (node (node (node (lf 80999653353768227677749252) (lf 123156845821996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 1026932871938015284) (lf 12819226791) (lf 12819226791)) (node (lf 6510338079) (lf 118756651761676) (lf 6510338079) (lf 6510338079)) (lf 3440941)) (node (node (lf 10537312403) (lf 774704900767809564) (lf 10537312403) (lf 10537312403)) (node (lf 104466222497946) (lf 918839882871832640) (lf 104466222497946) (lf 104466222497946)) (node (lf 128108608643271) (lf 891813892027105312) (lf 128108608643271) (lf 128108608643271)) (lf 3457393)) (node (node (lf 14966579351) (lf 918828887084204072) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 119853881704534) (lf 125907840311491) (lf 125907840311491)) (node (lf 974965) (lf 891813893100847152) (lf 974965) (lf 974965)) (lf 16643981323)) (node (node (lf 88859811120685952352403462) (lf 8265006130714777223212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107619411) (lf 11140382728) (lf 6107619411) (lf 6107619411)) (lf 210014103650366) (lf 136348502523976))))))
set_option maxRecDepth 524288 in
private def p29192 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x57e0af8eba9dbb017c76e4e6380ea398a79ac04b1ca10ed603b83b4813301c404c409580e20252103c05f040d0ede03b83b6877701dc1dd420b80be082a104c05f0411083602f820c844f01d4113411580ba0452049c071012502460388090812f01c404b410f80ba043a701c0731c0504a60398128872f01841cb439980c20e6271ac3651c69083e02f820e8c7f187c390863f01f53c3e2a785f49d7f3afc0324ebb80d6036409681188d9b08e4343c68f0d031c04340467981923aea33ac0cf00e2024c04881a70cea154c18582548ceb033c0388093012206a40d38553049e123a14ac21f0cea19e439086cd0d0e18b414a807f064e3c3a799c6071e630c2c7074f2f8aa60f62796c4e507153cae0ba84a903510e6e030839a9e53177c21e4f2789523c960ba84928d2f1b3434b4f2388f6288a790c5611745194638f86509e3f035c0834f1d84b603441514f1b83b6386278cc171017918d6052844d81521252224c44d0892387204fc635013d3c5e13b82a28c871bdc3214f1588f62df2789c7031e231a9c35283309e1f04ac0d34f0d97323c2e23d8b7e9e1301d413880bc877301dc1dc4f0781a606a2756c09f1d5a04221dec07707793c1602f827301793c0e05480bb053d3c06140856e8ddb1bb43938eff8e6a17e2000c2c500013bf61fc8494810700cc0414efb81520a8a77cc6210ced3bde1f9856e9d4f09f42b746398c72027a383c055021119b605b829e8c5f18bc04f41f183e207f2312c7270e0e16420fdc04b0205002602a8213006e0192001c0c7042a098c000c05500021b3433681fb0012000c753400180aa189432780009deb08a414d4631801e027c318860c9de71b3433c411180ba04420bfc05d02fe043a778c05d01c205c408746ab8d321aaa777c1c103cd19ae04f866b02313afe75f81909d5706fc7554eed88ce0ffc23b84509dcb02dc772421d80da0872775ced1043219c438c4ed18b423b42774c28b06613b9e02a80c702c20644083864b8c96198a772c0a505453b8e06982a29dc319e4366862c9d6716a423c8e88849301c406882491d653b7e38a869e9dbb09cc1034edb8b8e3b662f687130e4e1c9276bc38309dd3b5634786718e0219c2769c05d01c20442768c5a90b8d3b3e28f85149d9b1cd4360c7270d813b2e28f84ea9d93155c28a4ec785220caa38ac7170e2918de31b809e9d8b068c1a74ec38b6611ec2fe4e9b819e3a6a398c7330e623a0a760c2830add043602e817d021919ce38f86729d7f198c310c70f0c41044e02e81129d77016410a8eba9d7b169415d8e810b8d3aee01a80648c531c843144e1d8b2217b470e87049d73186c2fe4eb78b42186c7414eb59c0a1b62751c5911d461b62759c047012118ce319809e9d63052c0d3400180ca00040834eaf9d5a027a325c70f0c953ab6325870f0c653a6e038814b1d35191e38f86469d3b019404f8e9d0c393aae13f805f059e081a334c71f0cd1194e39086529d530fc424a466b8ca618c639086308c9b193437b866a9d4f041c03286470e3e1872752c7210c7d3a8e39987048c27184c3364ea18e6a0b4639386ec821b0b440864e9f81a20a7a0f8c66d013e184c31b41e983d2005c0f84685852a027c3428e9d8e3e18ba74dc04501211bfe2bb86198c321bfa74cc47509693a5e2d485fb1c0f381c2e24e9580c20d741cb4e93803200b40f34e918bf6186e398861b0e471c8c2f64e8f90f63a3621b88789d170fd424a4e098b523822744c4391cad072e0e481cb0b3d0ae607a81d305713a1e04383e09d0b16ac2e24e838b5217f2740c7130d171c9c34546178e2a185c34f832a9cff16dc1c8842c9cfb101420c4e738bda128473987249cf716fc30282e70bc907ae02381ea9cf316d42fe4e778d361a4e39986929ceb02ec2494e738e4e1b3a346c68d065a185c34f4e718e621ccc3444e6f857a38e62f68e390d1939b62b083911bb1377621983911bb91c2638485908d7f1ccc35f4e6b834612da35ec7330d7939a617e82ff0566089a733c7170d19399604381a102ad398e13c82269cc3153c1c183d89cbf10ec30185e09cbb17e472dc5751cb31cc439986f89caf1714368c49d0e2a1c5c3684e558b6a0c4c16341c3838607041804e5385fa0c0403a81c104f6089a728c0e50205393e03b83ef06ca0ef22f4c6030bd13936081802903d9392e18383009c930c2c2fa4e47815202e40d4439580c20e52722c6f70c99390e27f85090b3d390605780b5005d38fe2a18e3d8b46136c71dc5ed0dba38e638b87289c6f070c0e2859e9c6b01841f783949c6705d42464e318b7a179a0d8c0a3016206b20d5c1b1014a06aa717c0b7035938b60698345054538ae13b8570891f181c2fa448b891e02e42454e298bda0cac39287270d39389e2a98e25861e17d2711c30d0be9388623483ab0a7e387e22785ed0d7e387639987229c3714fc1d585349c3316842e384d51c2f1c4c36dc7270db53856234854d1c2708d4708c5ed0d021c043954e0f8aa617d2706c46907561152705c46708a138262e385fb1c0f1c44702c7330e61380e07881289c03168421c85ca8b9316842d785c89bff101c204802e9bfb151c147857c841f071c13c820e9bf7119c23b83ff089d0f1e2a2846d078d2aee55d8ab708722b4255dc435086e2aea6fcc28f0a8e08d22e2c5a10b89) (ReplayFast.packedGroup 6 0x136a833c07700e6118a24fcff9093d419615e86910e3a1712831c5390be94186038807504b2094c2a89042a0bf1b7c347505d85520af282dc07100e6056282bc30d00e201cc82b4c35991e04bc61a50598b5e3b6e2d08edaa0af068c0ab5055897a1352829c3ab089d414607a8158a09f01dc0398f50a09b01c40398156a097004c01281e689fb13f42cf50498d9218642ba50478dd614ca822c259015a02841515043802600940f650419eea14ca81fc6ff0d911efe29d85470f7d40f6125829ea0631a44818503b8ab636f281cc6e70e6d40de05680a1053d40d630c86c8a06716847b550318e3a171a62bc13118ad40be13c81c7041140b61399020a057012404a41cd839a073c2cf50298be20acc813c59f039e0c02812cdfb086a11dc36086cf093d408e03682610c6d40860df8208a03f01640da860aa03b16c42fd501b81a605cc05e501987a217d280bc0d3202b05d405e501384e20a7a808c5431fb51cc63988710a01f12f470c500d89b6402e70b85c6a01312f426c50079fea02f40398300a00b0a3c71450039eda14ca800c5771fff186438c4ecd9d9a11427fec6031ff70ba42f24ee1845a01fc770821c8233059406f81189ff31b4c3854ff7808203ea7fac07504f602f27f9c27f040d3ab602b8eac9df33be410e4ff1837208727f7c04f005d3fb62658fc58b82167a08ac17701d20452757c3ef1f89042e0b08eaf02153fae2998fe986223f9e10d82fa9fcb1b1c39d86c50dd6156c2988fe38b0a17e27f0c2f7043d0a9612680d101290a7615280a705393f7e18d82ad05f53f76047815a9fb712ec26a4fd98da61cea7ebc6050be93f562ad85fa9fa70c447614fd18a861c8a7e7c59909d13f3613d83249f97121c1db4fc9880a105a7e3c43b1cf93f161b2839a9f8715442fa4fc189a63efe36a86ee9f7b3dbc7cb83c89f7716943644fb99f2e0f327dbc6c90c3215f27dac6f50d0637e27d9c2a90d220aea7d8c7131da13ebe29e8f6e9f5b120422b4f9d8a763e727d5c40508393ea62a286ba9f4f10147d2c383083914d639186e30a693e8e30384ae85930aa418982c89f431b2437585369f3f1b8c33d4f9d8ab614d27cdc1a306993e6618882fc9f2f1b8c3594f958d9e12727c9c371082d3e4609184609f1f13240174f8d88f2114a7c5c54507953e26080841c9f0f1324263802e827b11bc09e4f85880a117a7c1c1231f0310142304f7f9dbe0cb27bec1a1033a02f27bdc28f046d3de618385f49eef1a0c11c4f758dd61b227b9c3050be93dc6037806907953dbe037806d1ecd3db638a86ee9ed73b642e2413d80d601a40c7813c9ed33bb436187150b893d9e25e85369ecb1adc32d40078c66001c0fe4f63802a079a7a2c1911e8a01fa7b0c04901253d7e02581ec8c4f00e402b80c31ebe1c0432386269ebf04cc03f4f5d8aa60f7a22dc45b1c053d6e05480a70add3d3e13a829e820f05a416281069d63034c7a78eb09eb312b42fa4f5782fa043a7aac43f0919378e6f183e91ba13d4e21f84949ea310142324f4f9d363d3612683488cd70da41b3859e84d301b4134866a86930d241a185f49e971bc47a4c02902053d1e19f85f4843f0c94184821e9e33017478c4667816e069a19cc33904ea3b8a10fc2ad060107860db821f0cce07827a2c6290cc13d0e1fa83989e830d7479fc3f507293cf61c5802d03d93cee15d868b0d3a0caa722c1091c8a1842128c6c7089d093e128824f0be9192e1ae8394893700b41c541938936108c0c9864b02113ce60e181e68e5b1cb40c94f378c86184214ac01f03cd00ce064826100da08b401982949e3f38dc0f74ebf806a18fa726c6150d111cce35285ec84af05cc0d3425384ae17cc129472f8a861ad2396c7250cc51cae0be81128e5313940f447278c561c9632080fa8e4317b438fc6a506590d8e1b183610b3d1c5e14183248ccf199c33b470f88d21ad2386c70b0e131b4c24e47078d721c2a33ac0e1021d0b8e022814b0ce90b6e16d859705c507c602c81f08e0b012c726470182c23c7a37bc1610e0d000e0b08002810701a404146f18096079a032c05500c9135e2d184d689b3168c26c411980d6046210fc06d043d01fe034807e8727016c1c941ff80b207fa0fec05903f9042602b81088217015c085410780ae041a1d6c06f075902060348080857f169415f42bd8b4a0af2160c5a505810aee2d282ba8b8f16842e345cb8b42172a26dc5a309b5134e2d184d289ab168c26a46e78e2e1c2236ec7170dcd1a5638b86948cdf1c5c33746d58e2e1b7235ac7270e091a9e39386b48cfb1c9c33e46598e4e1962307c70f0c1d199e38786668c831c3c320462f8e3e18ba305c71f0c151a9635386a48d231a9c34846838d4e1a0a32fc6a70cbd1b4e36a86d28d8f1b5436346b98daa1ae2357c6d50d5d197636a865c819b1c0406646eb8e021bc2374c7010dd11ade38086b68d5b1c0435646df8e021b7a30ac7330c291b8e39986ea8d531ccc37146998d321aa2239c6f708e5100e37b84028d971bdc36546658dee1992306c7210c1917b639785ec8e171cb42f647058e4a17b2364c72b0bd91aee39485ec8b231c342c8463b8e16164230ac7050b2111ce364847288071aec20140cd8c760332007c615001d1846308800e8c1f183c007460d8c1a003a305c60b001d3aee06380551d7d)) (q (ReplayFast.packedGroup 6 0x1e843038603095642d45f68c0b04221eb406580530b523b443888e050bf217f41f583290e86042a3dbc7311da11e8605980210022007c25b801d0bea1384716838b18160f5c2a987b7180a2f1a00ec01d002205340814777842207c22bcc417080a12520ddc7770ed1065e0cb81bb1851128e05980a3053d06ee17884a7037a065c00e8011182630ac2ef87a1032e304c61585df1932065c0de8415183610440dd801d0022040c3b284a308ba051c61283c3178d128e05a8021076e1192216c123055a0bf2137c061183906ee05a80b10929065e1788197073e10ec218842c832f06f40cb84151b41065e0de82f10946325425484a7219610c400e8011087610543b481970bea0c2408141978efa16842d6873f018e018402f805d00a614e46e38cc91aba0e441c784270b8a1c6438886190376065c13782630af1432e20a8d069933153c2944c95882a372a5dac2131a611ea62c482bc8ccb1c4c345905c8c6f0b146e0461380c2017c6af42f189461dca0dec1bd03ff018465641bd99662f4425181bd073e32ac0ff8c47193107fe02f8c9d04261ea20decbd10742128c6588ca5195e177c2548c95018e2ed402f8c9d194a017464280530ed21cfc3be8391084e10ac1c785c50e2206ec0cb826f04da3a5a0cbc161013e18dc332861302c207fc16182f1064e065a0ddc1bd03761852861c5c50c2a1c4240cc4250ed1128e24b87471032128a3d0c7a10be9128e3a384a3087a309a75dc4bd0a7a13526e7c4c509d5300e8618c0297c3172c1d386af8d5e1c6a3fac5290a4e131427747d18166028c2948551053d1e86081830d05e5128e25187470879128e6e787a1003e432c1d090cf0b961c4c38d868b0da6128c24e846708de1fd40e990cd05823f243e847f5818e02cc051805f00ba33346b08d4302c200dc10981b500ca3aec30e83270cd21fd402f8d6100ba3334131800303fa0b0c5f050cfa1960e841cf8dcf0f421d1c02f801f1ac237248668d4304261eb2866c4e51ebd432e3a388191bb701846e94dcf9b9e1d1c40c80610e8e10f46ed4dcf8e8e0e7c1d090cb087a373a865c3a10f4210546f447a18f4232ca28dc68b0581145e28d85930a2d1e860308cad073e0e8465587a10e8e14a23d0c05f193a1d1c1c184e51932084c3d687a10b9611b436850ad9b4e335e1cf8da0988f1394856472782661c9a3aac75519ae04c462a4755826604b4623442d8efa1da42d685cb0e261c4434586bd0eaa0af42c7842ca19313842fa4be58b5217e25e6c2130e95042e162826d0215206621c843310312f2e2a9808f07c12f163898bc38d160aea5e0cbc3179a2f040978bca97872f0c5e2813117c92f0e099812d178542e636d906983ba152c26d47278e4e02025f1c05d17c53f7618490b89e77152c83445e38b7e0b9c2f14e4d85523cea6a7c291066132de2128cb69a2f345c10b8d4e9bd7017c5ff8d19042e3542667ce4d0575303610882131819308682f82ba97c302c4030805d199a374c16284f51b861c5c6f547f5854636423b7c31105c91d6e3b9875f08661da23a3c75b0e8e1da43b7877780c201746178be1084a30823b7c05d00c2379c6678dd5074210943fa475b816a02c424947478e8e177c05a80b1092636d23acc56f0a351d1e21880b501621dcc3bb8fdd0eb21d6c30285e30b2a165c3b4849321920c4473c873b0da61274233846f0ede3e443a350c98ee602c4051830505fa0d3408b81850352128c09186cf0ede1b04776475b8eb202d405980b10eb60c9418984931b3d3f7602f805d0b7e0ab417047798ac217e23bbc7730bae1d2c2ee84310eee43243ad82e7067e0d143ac87550b6a0aa43bc8fdd0bf11de6030805f0aae146c2b087789fbb1cd439d868b0da60af415d849d01ea075c236846f0ea21d947ee8746a1930c9c85a50c7862639e4862c32b217f1a9439e47778ee61d2c3aa90bf0eb60b9c3ac82a90b6a1ddc73c87350e6e1a2c34a82bb058e084c861c211181d1dde1548311060a0d3c0c284a30d9e1a2c15d81d703b61d443bb90c18aa23dca85fc74b00be017419382e9217e0c4415682e4a17f018402f829106561a6c70285fd0bfe16c42ab851b0ef142f6008801f0a9e154c0f750bb861e3f7285cc12302a942de34582bca16b02cc05182a2a1671de43af83910ed142c610a874aa15f131428c50ad8022007c0f641f184c607c2855c5990b3a0742854c2ad214f0c1c17e50a582ee043a851c0190042009c0168dff0835428605c80a9035d427e0e58206980b08a4116822718094276048909b861217d2770c2611dc1426619b834105f5425e1b6859ea12b039400b8102a1270e2402584eea1231b243758530a11f1bac362508d8dc61a22845c10f05c93f7e1828fdea1131c4c36d84d2a0ff152483f50878c0e3922842c5bf0a461782841c58d057d420625e84d2a0ff0ddc269507da0fa1b7c26a85850b1a171c74082bea0fb1a3c38c82bf0b12171a762c5f30bde3b1283dc1731fe941e629d847920f2162c2c386ed8dda14c283cc4790a763f9483850778df615f283ac6c90d6e0f3a839c5ef07c13f062a1855b097a3f04298507188ce11e4227470788da1c1c1e3506f8ab212fc2984259861e154c04782589b5b0c4c1964da58092026260ccda518320e7c6d6506d8daa1bf2835c5bd0bc718142f1506983b2) (ReplayFast.packedGroup 6 0x155c2fc41f9800610c4004837103f2177c3be8be1000600240fc85df0efa10c400087690856171438c86190e96177c294838309ca1d942a2857d050a08546f541f9800607e424b843d03f2125c000824387d61d1a0fcc773000610c4000806100be10ec3b490b30efa10a421585170aae06c670385f882d306d43bb4107868e0bca058cff90949028e10e8ef32045020e09980c31e89001e0b080c701ae19e410a82630c3a188432386690dee0e441c78006800702c400080a30742017c6b0800907d6379c00184b7020e020c6c8410780be42c46b0400380020e840018750818304cc0968c488163000405183a1003a03d405a80b10ed210a46f38e7d0919028e61388190001004619884a50da61a8a004cc13001203246c18009018231cc0638d010166028c1518f4d053d0026030805f002242b46ac8db70012311c69840119b6e1874323861f0002007402f805d0ada05a41788cc51ab2035c0838d9d0486004425481f91b69004600e805d198a035c7528629006a00840088267071613840d880fa84cf0efc1e883d318e602040d8c12b0362092619e8f7284870074000805d198a035c02f8d590c3e3a9430e803500a600840088daf00de0d6480f83931a6235cc272838b01f604ac12190bd07b905a600e805d0e7e1874323861f000200d402f80531a0233146ac870102c2035c084838d071e05a430641f982d610a4084416983f218ba000c0611b4e09bc00080610106017c6af90b11b19053e147833081070d1485a407f829e17d2000c26f003a01841248cff0c6e33ec00084a3049a1d6a000c06100ba32d406b805f19ea00d462a80c10002020c315807f04520a54677863f0011020e000806100ba32d406b80350e4900060308c550182017465a80d700be33d401a80b301461d541338d0302d209b416281070002193c109869719de0c64193829b045208f40418cf884cf02cc0518061066a0be467c8ef50107017c0308cf50372099c060806900a60084008821d0cee3bcc310860f0c5a00240418cef077e0dcc6858f2d1a0918de137824900c2017c8588cf48493092431b826f003a018402f805d1abe332c6c686390cf118de124826f003a018402f805d1b4e357c66580d7216a0c9c19a86371dcd18e606b8ebe849309bc00e80c70146018402f805d002204ac099812d1abe332c63b8ce502c202441148639049208fc69e8d77001206d41338ef88c7301740308ccb00be357c6c686390cf20854000861d1b8219cc17c8ff11aed18e6030826304da099c6c482f91ad915c61098d24852b004414a4243814600441218090872701b40dc860c86a703ec320865483ff165420c41978072030c393410b89d200ce2cc841c803b00cc60980331856042c79480330e8a042c0cb80610e8207fc5e78c1d18360d4c1f480b5016602c40298bd1180a2fb40b58429003a0b8c5e38e2d181618e4355839309e613d42b88c2c8c7301a413180c50c710b8e7588e9b048e0b8a5e7c033182507fe0198c1300661d14085819700c230445e78c230bbe061423a84b50bde07fc3fa4c11832e00cc1f58c0580ba2f7a5e6c5cb0fa33ffc2ba47418066017c5ff403380c2017c5e68d5f00662f343a2810b00c2369c6568dd703fe1d0200ec01d1eb11d062ef87f483ff177c00f82f30de2421c21e4033979a018400f874103fe00cc0dc81b51aee301469e47418e8a15b603090ac80672f3401980b3014601843a582150426363c81e8d3e8067042c5e6819708ea02d4030805d0042177c3e88ccb1b1a15b40b580c9042a00cc3a0852909e607c42a783e7076e378a2b6c5ef08ea12d421e4033816a02cc05880a300c20084008801f0a42153c2a883b70ada089c04a8dd11bb235dc0198c76980b091437840338a5a00ca5eec4c509d12f6e38c85ca979b0e7c3a2819700ba1da42148cc88e8b042c20a81970e8a01741f58c848f431f443add0b5068f0d1c7a3474580c232b420a810a8d5f158427b46138ac20c4c80e43a58d5e0e92211c6910581042e0cb810b0846309c30984210ed1184e030805d183e1d145ee442380c201743d086131bb6332c6c684230eb51e8602f805d0742358466687a11b211e962e38e8105791e86214875b842a1e923a1cfff1da1042e0cb806100ba042c3a18c1117b6206460a474380c201743a18da919861d1621187688e8701741d08cc707d710a43b442f180c206ee6098da7074236ca085c19702160d1c85a410b88ea06ec259810b216906f61d08de882170cd40de810b0eb6309a085c3e900be017402983a11a1e35846668dc3018e10a43a2810a837b01843ad8dd2837702c40518345095e06ba0cbc0b305e2065c0dd87430f420e840de8db31c5a12da0dec1bb0f4206f417881970e860fac00e84b68f5b417c26d43eb8e860e841cf80210022007c6f48dc91b2217d486684e11a860e2c2a983d707d631fa3d0c1bd032e06ec030801f1bae184c6ed83a31b8e43345e68d3c8e87181c3a1875100c242d46c647518c0e0e8485a8d908e87017c3a183a11ac2379c001c607016602c402e84ab1a1e333400182c3058a0c946e147438c26098c10a874301921d440b480008ea3180c3db87ac8e87018402e8cca8377065c17881bd00c230740dd8c2687d708c43a841bb982606ec02f805d003e0e745ff8bdf1856306c21290cd17ea))) (q (q (ReplayFast.packedGroup 6 0x345a80fc1d30575406e206812708c140462d28f6a87df0ab47f6436586ca0fbc1db5009978a3b427fcc0bb06491c7e38f873c99832aa46608a789fe30aa41ff8e1c9fcb0ab419182fa9f7b16cc75c4fb9897a14f47d8ce3b09a93eb61548bc49f4312f429e90909f2b0dac0788e4107793e4e21b88c29f1b10dc2e24f898b7a14727bfc18f11d93dde5cc843516fd3dd665f85c49ee3163429b4f6f80ee37fc20b841906be3d9e07f802e9eb301dc1af8415005e047c0ac4d899b122e8a7a6cba517262d546ef8bb29e8f16cc2408eb89dc33b844b84f459fb21272796c8ed1e5310e44614ef9831e215a77ac55b090206c2779c47b16f53b865958ca717153b661c28f889d8b0c2c7eb4ebf8dde1b548404eb188623e4a740c41d1cc7038c0814e2d887210dc5c347ff80021ffa612c31318491fee00087fa9c131fd4278477d8b5a1df2703cde3173d37ae3608f949bc7150c3c24ddf8ac2331a6edc0f5057937662b589a6816b0aa415f4021804202d26e8c6030be9370e29e8f669a07340c54f4dc18dc61be26d8c5b5062617ea05ac0b5077936a61b683bc8d470e4423d8dde8b071a8c2c085830a6e423c22a46a38e463e8435f86a29b3b1de46c7cc110e6d36262b08e969aef0b7c6b9c17701d204a26b6c31314b134fe5e285ca9a2f1a3482e4d05862217ea681c769152d33ee28f84c519b52f7628f8bdc99f30b4467ac6fb0ae9331e2408cc68a2f147c28b47798b621de228bc5e30a2d33be25e856a99cb40442bb821109f1145e103851699b716f42894ccd8ac22cb2663c3911bbd30662b08c189987399c1604cc18ace306265fc51b0e2532d624090c6995338143804ca7831e4092651c01903d9326605b81ae8e631cc42e24c95872213da642c55b036131fe0e084ee98ef0e5428e4c578ab63a5a62ac04f07c1199633285c898933b0c5464c479f3a156c616c6eb0e7217ea612cf7f0b91308e1c38c1f83ca13ba60acca3195217dc6534c118e2a3b42602ce6705792f8e2b0901c97c305bc05e4bcf83a60b025e3c6b51f612d4e4ba897312be11ec2b081b0903300043e447db8b523b6a3eccf9d0a763dd23eac27105451f2e7b68f9c8f2f168c3cb47c5831e04ea3d8c47b1d111e8e53b8aa71cda2a323cbc53d0f2d1e862c782bc8f2f12f47d047918a862ec23c2ced90b951df621a8f6a84d3150c29d8aa28327058c0c9416782ce09a2357c5b10d5d1dde0628ee08ee7150c83e456b8a8615aa3b4c55b20f11d9629d8fe48eb709d480d475187fe3eb23a5c4671f191d162a28f7087d7168470441c983920faa0fcc17b03f11d0613b8e2c8e7f14f4804472781d24292392c53b20dd1c061898e7888b705ec22d461f80d201b43c987830c3e1e4237bc3b9076e1014355c35f08391a8e2c5845488c7048c2314697824611842ce83008cf30fe413e80bc8ce703d420e460d8c1a0f22334c06f102e37ec414460d8a7218347b886b70b4a14e43644655850a0d3a327c1dd047118fe3de8551107118e607a82c08c6f068c25a462f837e081a306c5a50a7201bc036860d0a9e20347ba8f9c8c5b384411b460d8c1a169429c88391eea18a6037806d1f39187e7b781dd1eee1bd2306c5390c3e18342a9880d1ede12f437786d50ad61e8a30fc53900da01a40ee82390d0616942f6460d8a721ef47b784bd0dde1b542b587968ae30ab416e456b83b613521e4c56b0ae20f243e5853900de01a42a885530fb21f6c3e783771f723dba1e4c7cb0ad614e403780690c1a1f3c1e487c7051e1ec42a887d90fb60ddc7de43c98ad60a1430687cf08e21e1430f87d51d8a0c4423487d307921f743db84751f050f2630687cf08e21e1430f87d50ad60a1476283110bde17cc0d1835108d21f4c202853900de01a421d82e7082e12cc3e2837108ea0f2473c8e050d651836306856a8c43105c2ca85e48c3f14e423687cf0a9e1f643ed8f6f05a21bec30ec55b0ae918362a985718f620a343cd456d8b6617e22b5c7db0ab615ac3d8853900de01a403682370cf61b8c7ce456b8a7215443ec87db1ede0b4437d85768ad307642a58fda894709cc10643eb859a082a1c9c54309a50e3e2cd8518871b15f47ff85ca86e736c46df852d1ae90d6629d85450a862dca060c0c118ae336a18cc5c1072d0bc62b0855b16a50b162e084c50a2508f6180823d1ca506f661581bd1bad0a6e2a184db052b41b42bb426f8b3e0d8c136c4cd005d06c62d481b084cf0c94182830084c7071c73142439a2e08542b841f987e21174248410d81d20432030c569017615aa02ec5610bf61cdc34a86dd058e163427c40538092024200ec54909a5001e2d584bb2112171a001c5491c31000602e80070006000460283a11999002610a82631d39001e001801d00ba2f8c00080070012311c5ea400980ba000c00e800917c6177c3d08bd900be2f5c108874a803b000c02e800919a2177c001805d19a2002400e87a119810076001805d00be42c465f400780ba30141cf8cc88007000400181f900c20e7c12180071a0e12a41338dca800f000c004800100c20e7c0fc8dcd0bbe017c6ae801d00a6001c3d08d8a8487000c121800084cf0fac0004243848610f2030c003001201843be85df185501860fc80030862000400e80f500c2017c3b490b3085210ac20e85c50b2a1664388851d1c0a) (ReplayFast.packedGroup 6 0x17241ac83bb1dc20dac3d445c98b4a172420e841701ea10c46538467180a42d66f185471485329e51a8b9f03ba1dca2e4c3a9080e0ef40548ca70a7242d42338fd31eee1722653c3e1224a022c022841f0862329a892c5c32249460e2d28de314862e2c2a391818b5a40428b3cb1f146a2e7c56f8e4d851e36260ee8e4c875f3a1c1d78d8922cd3ace7598a109b13153c1c183051b12107420b80f5086240a48bfc383083a153c010859b09920db48a983bd01c602e48aa81289b13153c1c183050042393c03b83a907fa16542cc859d080e13bc1de8e53017602e41f981171c0631fc1f09159028e0bec6ff841f062206fc218851d0b961c4c6c486c108ce11521d7ce87075e459e1dd8ee106d60db41af9131883a105c07a8431205214e46025029a05213ba1d7c54f07060ebc1de836b06da107420b84ef01ea10c4814c1d321ad0ebe1c1854f07c20ebc054802100ee459c20e841701ea01142189131213a024407f8147205200ba8b3c3830a9e0f8405485c30b32459c2774e879d0e44f28beced11c321c4c2c68bc2a27b28f45d381dd0a8e1dcc07a917b06e244f28bdc1dd0a8e40348348589184144f620f8431170e34fc2d6858d1c313a1e51e854717321694743913d07720eec5b780bb005a0dac1af8469044e1aec7ef8e6715ce0aa42d782bd1ed603d4218841aa27b153c89e83bd005a00641b681e71dad44f62a785a9070602ec0548c7f07c23f7c57390090b32107489e804501214026154854f1dae074c8044e87947a151c5cc8e8707762dbc1b5835f08d21ea2743c3830a9e28f42a38b990b860f848bd83bd06d60db43d484ef08d6459c743896ca2f70e0c2a785c3147a151c05d80a918fe459c76b8599098a1ea45d5846b0b5644f44b65167808e4496304909ca1af32fc2e54ee188da119c5b34ca79fa6435c7e98ee10a96280c51a891b194e28aa770cfd31dc22e7a7e9c46f08ce259a2e4c5a9080e0ef405c84090b3a16542338b1f16fe17242e28adf0e22459c7028fd2a1733b0c5bf47c5a1721c4a24fc46f0b4a1c2c32e88b70f8a449423785a5031e127c23d88de879b2dbc4b683cd147945e65d88a4b17662bbc0ee854b2162417c7ed47c588de1f128bbc43508722d0a8bac9710a96246a8a6c971123645344ba513783ba44da779c4791de545ce236846716c545c60ee81db130945be23d910aa2db45b4234846716e145b65cd846d16d145ae177834ca2d32b841898b20a2cf0c2417d916584c6422a8b1c5c1099a167a5d4cba108ce2ea28b0c1dd03b6262a8afc48108f22e224b7d15f173611ac4b7515f88ce11bc4b4515d94fa11a4548515b84c60bea89fc5990b2a44fa8acc08b22af0e141f0515580ee3b64017835f07c2051c20e515386020bf413d8226a2a32a4c2338a98924b4544492846b15214546233846f124530162d08c04a29f2b8c2338adaa29b16a40ee8f74a297356410a8c12a293451c58184691631451e233846d160145160ee8982a287163c339514188ce241a49ec93b08ce24f27b8c5eb082e107421880f50b8a3dc4389513f840a14727acc3091eb23dba85bc5c5083a1c4c07a90b6a27b0c2420b841d086203d40a385c506021c4c15390b6a277045c89cc31105fd1ea62d086bb1cce105c20e843101ea1ea480843cd88e20f3289bc6bb0ce7399c36a82bf0ce6136289ac405082e39f41af9133809a0e2a602d0110d76162460251318b26169c76b85c503a632fa897c1d71395436686c873ea25b07644cc49198a7a150448c43cd8e1601f432e86b9079944ae03e83cd879a04fc339c3710ce544962189124a25341bc5d65127a24a4172612c0cb02d1172618985c9184a1c4424c8e051cf12dae5b5846d08de254a892c0f51cf9448e238890896d72dac238896aa2431704137511f831e36b288ed11d14fa11c4492511d88da11bc48f492794fe11c4493511b880a4466027804b0839445e23c86c30e6e1d2c7ccce83022e3e627d9c5a51f6544561898e28a227159c8378ea120394446240910aa21f0ab42df859e98ff31fc11346178c2e171a368c6d10b9544361568302a01714f48059080a21741bc75090faa21316ac2d68b8ea20f152c35a510583ba27ca881c1db1c9925ee0ee81db12f538ee71d908098ff132463f50f38d2243ca880c4791a8943fe36a869ea1fb150438550fb8ace16c42fc50f9854e3fa2861c2a9218543de2408b82a1eb076470c50f38b120aea878c2a705f543be05d90ed805a089a68bc18f1a2d43ae08b82fea1d307747dc50e7819e0242846d08d0575439610d8fdea1c70ab47ef831b0b7e0b9c13182dca1c311ec2fc50dd872210dc86e85c4a1bf1aa438850dd8e321ba427b50db897616ac70c4f718d160b447b882bc992b12fc2b38c949f1f13c427583871f1d436682f82c0a1af16a480850d5a18a36c2869c3111d7143460ee8fad9f5a17225e2c1dd05522f142e250cf84c615c2682cd0505f543366b68a66a1973fa42fd50bd831e224285ac5a5178d42ce0ee90b185520aea34bc3090d2d425e1b590968847077421185eca15b1b24375906ea14b0c147eb50798a7a41e2848c5410a7e27627d9cfb30bd9423e0ee80b4a1130c14156831b05f941f683e854b0a92287a83eca430a9a2dca83cc5410a7e286a81ec18f0e4140961898720a047417c15f4d178626)) (q (ReplayFast.packedGroup 6 0x2c6422ac55b1f3a20f4298821b0622162c17f811708a92e161d485a50a8225b436486eb1f061c8c35f8e0506122b945c28b8f9f3a20f410d8311171d2b962d285ed0d22182457285f50552153c355c2bd077603d41b586aa970b0ea46618b25862220f2572c5a50d921bac1d486090bea153c1dd836b06be1ea489483ef15d125b62a08f8306120ea44198b25051e2e144b6831315c925b64b6832a970b0a3c7c18e4f170a330e2df82ad078f0c241e34b8587520c44190832b1dee1a7434d8cfb05a238143928b85194f156c2d985fa98df0c2433f869f06560cc4188818505f6056c10d8079046d2c9658c9149161e153c1c1848117ba442c5924b8f85fe045c1898ad90ea22b42572cad908d22b1c2a7838317ba2b448888ae496a7153c1c18bdc92eb330c33f496d8d3a1a6c16889419c0a20f62ad85310b0a17ea197c28f061219fc34f8df90476086c03c82fb02b60c440c2832e906700841d486090bea153c8b683b9077645242d480bb01520fcc016801906d60d7c2ad828f012a0a847b7841d1ee231bc21880f5045e3dd23e2c5a50d761b247338681057e08e403c90508d4742c456f449f83ae42c2211c5af2021100635a869d06610f2e2a38a4a878f0bf417d811d023e459214dc5990b3a0dac72983bb0a9e13ba128c02f056609ba03dc07b1f06101423081170b4a0ea4128829b182223c42008371084615541e586a30e161ae41e3849f16ed1a8e383895688470dc460883d1084611bc351849fa14a127a351cc1114962ec40ee8e3c8847246c4ba897120d21b6c37d8dfd214a2502200c07b080a107407a88f1053630441288461022e1004211849f21c6221423785a50d76399c47a908f1149108e2378c110b4a292c2118bb08b933f7c18d90ce880301ec7c188568537094403d8f83080a11842d283a9053610041b8838306be0d940b383b707e61c1c5bb8b3919f62d747368b74880301ec7c1840508c2094414d81170b4a0ea420b84010796059c385865d0d721b4c2e488d3225622122e4c3cb0862127423d895e8803153c03d84051f061184128829b0802151c5258bdd142201845238eaf145615843514401880a10042a7841d01ea045c2d286bb0e161b7432e85c9027e01e41f045c98a9e10744ba8e8117ba252c849897312be12e41c886ae8803153c2f5846f12ea2f744b9895f0b6215841d7c47b1cb90a6e08b84050b4a0ea451e8baf0536153c1c18b4f1d022f7488d8bab00c23abc5c38561072235040eb89cc84a301ec7c1840504a244f41d783711822100423785a522ee1e12200c91b12e21f144a543af9822107420b83af086203d42e1914c87c707741e6c5a922f9094603d8f83080a118408b901b0b4a0ea4128829b02ce0f341b883cb0f0a1c1c21c8b38879b01ec7c1901b080a118408b825102ce0ea42d2829b0f520f2e237846d12ad0a6e0b383cc84a301dc1d98251053617ac2a385a914223a2423d8a2a853710141c184170862107407a829b075f11bc3d4429b8706153c2e18b53098a40a2128c4050706105c218841d01ea153c4198251005e01141f042518706153c264902880f70ea41d7807b05360eec016801903de30441288ee1079628d45cf8b7f03ba11ec6a243cb9822169489283ff1716329c51542518b4a09445cc429b87960f4c1c283d106e20ebc03d8c1107520a6c1f18401146a2e7c5a68b7f03ba11ec2198e3f1bda379c7e985d92135100623385a5224a1aec2c583ff0daa2e2c51581dd09b10f8e5258bb1174a07742338e3e85370d7c1de83f306e200847278077173228f45d78ba703ba38fc834846b0dc225b434883091eb23f5c01482b3164e0a3c858829b15ce15845d5913f22410f2e1d7807b11e20f2c20b88e90862304423c85a508ce1c321e5cc11075223a41fe85a508ce449203dc07b07060d7c1dd407b9c9e0ea42e48cc707720eec05d83e307e600b477085a500f62e940b38cfb1bbd01ee11385a500f6059e2a28547143d01ee3918e050d7e37ec03d8cfb171e11e43bc407b8e161ae439186bf149620f45bb847920e21d2c1e58d7b0b0e100403d807d02ce3ae2663c5c9198e153c2d28ddd174a28d45ee85471bbf2e8c39185b10ac2381478585f89bbb331c2a78e4f1bba107407a8ddf0a8e3a1a6efca4b17ba01845238a111bbe28aa743c5a50e461afc35d8e6707521e848384ddd8a9e0084727807707520ff42ca85990b3a101c27784e9077a02ec05483f318fe0f8402380911bfe427418481bf03860bec28e8117028e0c4422a841f0d8e176439d8be31765331e2a78e4f08ce3f4c5d2830921362f745d180610ac2331c5ee8ba30b3213a45bf85d91bba2d322e4c5a507522e6451e8baf0a8e1724128cb6f08d22e1c1ff870b090209422e4c54f17ba2eac5cc8e4f00c215842e44cc7882e45fc2ec84e88b932f745d58b87198e2d3a1d7c5a51d0e0ebc60885c906e23ddc2338eb30d761b542d4903320d242d621c8b509d67119c7594f77946a2e7c5a687c588721f142e545c99d0e0ebc2e44ca783ba4402608c5470a86290a2e4cca70b923042703c2650d09304620b84310b4a42d43d445c98b92329c18285a5075216747038c11222d381e7bb8e06a24b1c2c3639070994f17ac2338a35173e07745bf85ad22f917262e48371194e119c8bb9182994f28d48bd8b9e8b93) (ReplayFast.packedGroup 6 0x16f45ee85ef0bc13ce62da8e5c9e2b209c2274f0b8ab617e42ff85851d03161c18885331c16086c87545e78a3e179a413c4670b4a1c8c35f84790bda1a446a08e0b022e1c2c36983091ce612740c2843102aa105c07a859d057a0bf42c490d28f53113c03d83090b861ea429c85f50c123a044138ebd8a76059a413c53907be14ec4134e818bd63a023d4c44f18fe1ea42d485a511d2156c7598be50e6a1cdc35a871508da171475bc43516ad3ace23d88d68f5311e423385a5061217b43918eb70d221afc18884670f5235042ce8e3d1c1531fe03d8e60904f022c038854f104e31fc593900915bd3a1e2b08e5c9d030c2423c85a90b8e1c4c388868b0d8238142fe83111a82382c08b82fd0b3a166c8984d4187fa163c6a04e6d88f62c3271ec11705f9320e15485af1905113e22788e29c37165420785e09a0b28bc1478b790b66330c1888cc7a18a17ea5b6c31b055a422a593c5990992131c7b3841c889f2db41c18b27089e14ec2d283090ab634142ad838308d245b450c8b590e7a12042d991490bf2438c39a8cc70d160aa44da8ddf83ae0aea39ecb5909021cf25b6cb27089e01ec730853b0b4a0c242ad8b6d1a0b1b2439186eb1c0a1afc6828b590adb12042b64d058ab60eac70d883d0a62086c188858b05fe045c7064b6d8ab61694234916d16b212042d983ff0bf21cd439b868b0e7a45248718ac705521b9c25c84bf16da147c80f84ec8e7b2d642d985f90e7a1a9450c828f0656431c1888cc3158d31fe03890891fbe051c63f841d044a37fa572c41f083a17647e7444f8a76113c1c183090a761694572855b0b4a28645e38ed107d62df43898535062208ac345821b21e20aea592c3ab08d21f64364872304361bac7028b2505f52f3e1fe841697571bf45c7c7150b8d113e03d844f1cc216945e385a9061211a45c78ac70552171c2ad85a90e261c4429a868b1c0a086c15e85fb01ea0c4420e859d05f52e3e2d48fdf0436171c29ac55b0e261c441688e051f3a110c5f2444f8b52170c2d283090c1211542278a190ab60eac23485350e461ea410d8e050b3a3412581c48117c9113e2d28b8f22922c0c39187a907561afc1fe844f09022c3a5c7c55b051e2df68008ed0964f01ec5cc8b7d164e2eba5c2c2b50b3d2c9e51e85470b4a0c245c384810b660ffc5c28b2721c61814573845505522dbc23487231d72387470286bf062212e43bc85f908a22eac2ab81170a3e16f428a826305fd2e165c385b3090228f42a38e6116de11a43918e050e023ae40d88ae696fb28f42a385a51cc22dbc572c469178d2b7607a8bce92db15842ba4491840a0fde28c851503f30fdc1ca407b861201dc03d83f103f2124428bc0b7030239a222ac54f213506c61888cc280f701ec1d48f831c9e11540d8851705360ee41f98cfb0ed2288c519853b22dd145e0d884551f0601ec28b8a371283156c29d88338fa23b4228bc3a90ed106c622a8f831c9e0c2403d85a50752150428b81b105360ee41f98cfb075e20cc23686c90e461bac702906f15ba2df42ad85b521c120ce5ab916f16c90a6e184854f07062e142fa84e90bb2105c20f83e1028e0a6a1d7c467106506c603d84550a2e3e0c2a083090b4a0ea41d786c90bda1bac30c86911066156c3ec81b10a620eec2c6836b06be107407a82bf045615da419c7230d7e1b2437584790e9641c408b858b0b0e14dc75c821b22710ebe010846d08ce06c41dd916d158a00b400c836b06be16a41548f6f083a10c407a906483630c242ad81b10b6a2e3c1d78b8083632b84567847b086a06c228bc5411f0616941d48ae50a2e330c18883211dee20cc36487230dd62502419c4671c9e33ec2a083a922262df458e847b0ab60a3c14e8d988a2f2b941568541061216941d486090bea153c1dc83bb017600b41b5836d044e0fbc2cf82fb0b4e0c4441991131d7211e478a44559f060c2403d83a912da2b9422a89ef145e145c5128ddd87fe12043b2844e8a2f28bc2348a190a9e2e3c7eb8a3e88ab3e0c03d896d15ca150428b8454978712042fc46ab8b5e171a22ac5a50e461afc70285ed0d221b243758309075211541548bc30d5535066ed841c97870aa42a78383170a407c277445588aa2b6228bc07b0a823e0c4b68ae51c9e0c242d283a917863f5c2a783b9077602ec1f9802d0a2e331c15485b51a822de45cb8e6d168d35062348d4116d9331e56c8469158d320e0e98ebc97872f0c0eb8f8313862f0c03d8f830ab60ea42348cc707720eec8b68b5901520fcc00c836b06be16a424080951ee208bc6414d7b9c6e079a5e1cf8311c601ec7c1896d0ab62b941848077075211a45e18311198e0ee45ac80bb07fe12047348765022e115a663c07b1f0625b42ad8ae506120ea42a78cc7170a3b5c8048b8922be0ffc3b28457022e456479c4d418e4a12fc88586ef08821b9a663cae915a216a42408be50e6e1c5455d85c49787331c15485b50bf62f0c39a4cc795d22aec74b4ae59fbe2b941dc90ef07752e3e8048b858b3245fa572c3830a9e00848448fdf023e31fc05d8225077a0dac8aa496d9f060c242d283a912da28bc4ff853b170a0eec50c836b06da11a4364872315ca1bac70286bf221e2e3a5c2c53b0a9e0e0c2fa860917ba28948888a3a92db3e0c18485a5075215044b686c90e461bac70286bf170a)))) (q (q (q (ReplayFast.packedGroup 6 0x209e4138a349b7312f42994d978dde1bac73387391b720af26b3cea718ed30be14e80fd21d630bc6cb8d491ace084c4c7828f12ed468e2d28eb90b1239ba7dec4bd2385295e7de91a293c329944f08a5721d6471614790c698932a5462484670c3528a67618be3145125d60ee89750471470e2ad8532a383076c8da5027a04e454a8dfc4050367048c1848f9108ca145c0d94c118a7630428dec53d182146ee1d990088c5b0a3c31651b983b221728dbced906fa40228dad0b12367417c82a46a383ba37f437d86db0d16415435151b1855246be0ee91ad98424152789cf130af946ae1478dfd2353465c19550478d9212f482351a7973e28d426d85b98daa0cba27cc4bf0b7215640fb84f8a34b0ef41ed448d87e212328d1cb11200a289a8d0c3f3212e0ef28cfca1f21662b2a874c1231ea141f62d190e8a0f341e483e519d8d7e1b628cdc66b07354666140909e8ebf16b43af51978c321a827b4c5ad1ed14656148838ca32703b408849f7852227da8c8c28f051a269a8c2c5770df6461437c518f87e20ee28c6c28d0aed462e1b887f4a313156c5be518787520dc41ec518585a238143d4503f851e40fa8c1c6bf08a145fe1488982a2f7156c6d8516f84c6459616782faa2bb06cc2324fcd86023f3417e51558b622d028a6c28f0aed44e635486f89fd71bec37c82d11c0a17e42ff85851fd544c637d86f905a238147ce8fe9107944ae2ad85b50bf144a62da91258ab63bfe35a8efea22f0c94734509d87e20eda33bc96d1ffe3a12307d0b103ae272210ec281040d06de0db860f0cee0872848c5a908f2200a847d091211e278a845c15502b2033c04a4fc5898a3f12801c5ed0d220aec2c48f6a9e733ce429f854114313ce65b7854d147939ce80185c68d9b1b3415d4deb8a9e022c1c383e0846b0a3411a405d8b6a01726c0c55b07d535c615485af058d31c66c08c711ae200ec3bb4db98b1217ea681c28b0655191616786448a2f02ac28b47a380e201dc1ee475f897e156486e474780021d7a00dc073003641d2322c05f04c6182e80482fa8787007c0e88225017902ce059905086f701cc05580ad064a41d203dc073004a454a020c04107060c241bd83c307120e0403d848b1bba43ac3a380fd1bce103c20a905b20a2113c2eb8db486f701041bd83c3880a3e0c091846507e237aa1bdc07b00820e0c6818ddd211643ac368837b087210cc547437b94f210d4536435581fe107214dc4bf0ab214ca020c3091ce601020d9c3f10925059e2ad8f388083427414d807b1bba010407ec88908662232020c07b213a0a6c6ee90eb0916010420b8ded1bba147c2ef80611bde018455385611b71010684e829b061201ec6ee848b099e16542cc859d080e10241dd87a309d213b42f783c91ca60474087911702ce00046f28dcd19a2010420885e08083015c1aa812b20b632cc02080d701fa18f4322860b0d3206cc1bd8dff0786011c6405117952a2a3423b8dec8f47377428f8061072e1e8c6f7c55b1bde43ae23d8479150d059e8458a6b14da059c537429b853639826eeca91151229f454e915d0756377284ec07b213a3af4681911121d6445a059c0b3044d445e2d0915d0f0944464489101886a2232878c3091ee20bf4877c17302a93a7e17d834f04e23a7a681caab152e2a141d58d02a1d7422c869c5a10f094276849909d219f10f420b509d8a9e0c242cc859d1dae394c0a383e0a12710f420f508f8a9a2a0a845c46d08ce29ea83ac2fd05fe01d4804507180e601d417f48bd886a10e445e504d814202ac0d7904ca0a30c24804802f2053047c8a9501f918210dc46c501d946e3bb45164c6f851e31ba804c2b3056a00ba7e9c4c903a13f3e236849c9eef0a444394e6f8b4a39ba7b8c15502b2033c0d74f6f851e28da0b3c3ab02cd3d9e147832a9eb309c41134f158b5a16bc5684f0ba2b60b9275bc7230d7e383203dc30900f639ce202904f1f06048c23283f10a2e124a386c46d0e1937ae1c18c7f86be0eda3dfce7105791e862d4906480f7122c03d43af87560eba227c2b30992167a0e1c3ab0ed1059e23b8deb1bf501ee03d83831d7a01ec22785a502ce070c3d087bf08da2f363648ba38c3218725c2c47b164f16cc401c55b0bf11efe1c4838107062da440188071666156c5ab847b086637bc6f38061081e13142de8b8504a11e862d2847908ce0c2436487230dd6381435f8f0a838701ec1c1844f0b4a3b840e18b4d16fe1c26385847b08661c220e1c3710b4a0c2423c85ed0e461c2c34886bf0da6070c83a8e7300f206140ab815b022e03d43d0845083870e0c59c849d08662d720b3c07b0706113c0b381c30f7e11b42d287231c0a3acc572c55b17c91efe75b855b17991ea625f85671fd640720e1c4670b4a0c241d783ab0f0a10d421c8b3082cf16a42d28ee10d761c548bb85c480f7113c03d87a917460f2c0b3853b0a8e28d20b3c539061217d457281010f7e17ac23c8747164e13a427785d903ce105c15981c303820ff408b814705f611441ef83110d8e059c39d853f0a823b0c50a43cb8a760f2a5d1cf150f52113c2d28c7f1746156c7ac847b0b6617e439a87390d6a18642bd846d142e0a344d94f598b4a2e8c2ad8b57144611b436486190af60a344df4ba3974a3b84391870b16fe3814369847b0ef212745d184310a3e) (ReplayFast.packedGroup 6 0x1cda2b6c28f1892156c65a81dd185e36c42b68ad0985f12f429e87350db619f4168873f047630bc2984cb594aa32d45444c4995222b644df8d88955f2c645878a63155e2c162d983ff09022c12593cb19161e298c55785b31fe127866538b78937f0c4c56c4803890227823e2cb6106ee2d1a0e1c08b02b505ce02081c311ea01040b990e3038646fc449860518921f1423388e48f8b16943e28ef32249070e0b98b27237e200c23388e902e62c9c8df880308ce438c25e81c314462b3c0ee82a905761a3c36f856b137d070e23d85b31006119c2f590e3038627b45adc1dd12e9070e40184671ace11ec25e880308ce17ac595873703852cae15485a30dce28a61fe86729007168c87186051ee614e435d8e6710062d6c5148a2b21662b52514c5a30e461afc35a873506123bb46fd8a29022e112410d858d0d9a2212401c6051ee614e418488030b4618147b985390d76399c8718b2b144642cc5674b2b8b4618147b985390d6a1cd45954d6783b64512624c53921352d6e56f90b314692cae23d81c28dcf0aa42dd86e6964f05cc02091bf21d618147b98539164e119c54a81c30ab6396a593d0e30652168c60886b50e6a17e4588c55b112d2c161549039225525d62ad86cf8bf20ebe75a9054838744ac6cb41b19fc614ca0b9d1bf008205cc0d8917320f21b3c4ba8ef3160a0ebc2d281c315450ebe18486b5075e1cd45c587011bb23b0a582d07916b629fc2d985a51d720c441898cc3159125d65bd8ef30b662a4c2d28eb906220c4c6618ada8d9f2cac58281c31635112623387230d7e1ad439a85b31d863bb42248311022e0a9c17e41b1808205cc83c91bf0d9e06c44ba4a5788f2119c17d83010622045c75c85878b0e382a0d8c4670b460c2423c81b1100628ac2d98eb906220c4c59341b188f2119c2d18309051e200c35a87230e6a1afc38081b1112e077470a821b11be28a6776913b1d8506c65ae8acb03623b0a4bac041237e05cc367907912ea11b47708b57142e156c2d9847b051e31224bac5a312ea1a8c5118a57146925d62d186b50e6a40fc2ad8a9516fe077423d8fb31b2d1b3e83c8309228e168c5148b110b46200c58a86b50d9e12742198afa82e7010460881729007119c2d186b50e461cd435f86e308f212f42ad85ff1d0217e23dfc2910aed1cee35a857b8d3a053a0b9c803008246fc0b981171de61efc2bd873b1ace289a39dc57b08ce0104779873b17162a2c2ad85a512ea1ad466187351b311cee23385b31dda1b1c39d870b0bf216942ad8aa28af70104779830914622e7c549828f0ab625d41568feb0af51efe53285a50f7d37661888cc315d5367e1b884d89b2f365c5bf8acf0ab6330c6ccc3110bfd365e2d98ec30bf20c442ad8cc315bd30be03c837107520f6a588c61b185d200e0b98117237e200c58886a310fa21ec6b3c5b31dda1b1c39d87011d8617e4188855b164f330c4f94b118d4627ec58889fc9007168c0b98117237e200c593846711ae30b414784670b6623a42ad8c498bf21bfc39c4b278e461afc35a8735185a1c045938eed1c16161c75c85f90622156c6618ad4964f1ad439a88d7164e23a2401ca291006119c58f8c2f097a1cd436d8dd914c1200e51485a30d6a1c8c39a86bf185e2c447058b150b0e200a617cb0d164e2c7a588c5b31dda1b1c39d85f90ab622da52bc55b0b663bfa4bac5a51de61f1489291c5229d1f162d985b515a51efe7798b2b16222c6c2d9855b08ce3bfa366c1dd0f891a8e23c8f228b9f1c042e6ce7121610ca62d985b514a107ae0ee86cc82e701040b991bf0b9a0ab424582e91de636d20b9c041237a46fc2e682ad06124134159848b008225d40b9831105fe39a413880a7016e06bc0ab81eb05d2360c52b83291a0105ce4ba91bf0b9a0ab4184904d02e603d415380410b9e39bc23386a310f9173e51485cf0ab61efc2ff4c2d88f23aca2e7c5cf22cd295e514897b1a6928a623c8e6c92eb0c242e6904d055a46fc245897506220bfc734827d1bde43324bad1bf0b9a168c62482ad061241344ba8c49091602dc05c856f1bdd27862ad828f1b3125d6875848b222e25d41748d9e92eb0a0c174903a82e70c240aa81731ee1173e2338e6e82e702dc0b98e688b9b010460885cd06120bf418891bf0082173c2df89748b9f173487880f5061246fc2458041204e10442e7497593c216944728ef308ce295a2e7c2fd06220c041318e53185e3bcc8d18467163646ac51845cd808246f418482fd22a60c040e78d67221e3f340b9815700f200b481385bd01720e6c2d385a321e203d4188821b237e122c02085cf082e0f5c6f9909b0b9a06f441389751421209e2ad8c2d1b71173e18482fd22a60c040e78d67221e3f340b9815700f2409c2de90f101ea0c4410d91bf0916174c2e785f507ae365c4ba8a290e6a0b447de88269b2f01842d190eb1892156c6fb4d67808246f402091bf09160c2417e831121e210442d185950826359c6f980f50602086c6cb90850bde0f8403c897514521cd435a846710f9365e18482fd06220c0410d91bf1f9a05cc0ab80791b2d37ce03080fd04d243ac624855b1be5359e87880f506120bf418891530602073c131821b005a00a472991bf09160fdc6178d67015202e47e6810f035e0b840ab85db00f217d429c8d9792ea209c2ad8d971b71)) (q (ReplayFast.packedGroup 6 0x365a358ca23086a2f1226cc4bd0a7a1dbc2338b5909b21ac421a8ace92eb11242ce81b321d619cc8808c848edf168c89b467382e6221c0b985a308920a9c25e859d0366226429e82b50566077433986bb03ba14f4233916d106220b476c802f06fa107407a91b3057d162e582844888a310740ac83d30ded11264ba84490ede2ca425e844908a246fc0208c1112ea2c3c5b88fdf2112086c131811d16da169c2e0858b144a28bc51d84810ace27fc2fc458b808211446088b2912ea11245b88fdf04c62c3c844811d16da165410d81dd097a156c299858b0ddd2dc625e8f151e3626140ee8f15201d0eb60ee8b9b097a0aa41d68a290d9a11048954b2992ea11240b98a3f03ba46fc5cd8b8907fe2ca457485bb07592ca6224817308a246fc5cd8975147e07740208c11161e3f7c8448263023a2db48af85c1175a3f6c75a90fa875b12f42d183ac88a325d422484510edf05cc5d780412279132e2348eb688a311444ba84490a7a12f42d48f1b130a11442d4897503ba14f4807426d899609b2228c44902e646fc5cd8975147e077459485a317120ffc8af85b31c4211445b843af8a7a0eba228c55b051e30bc2fc442f87fe1c2c7a386c7062238f422841058d7a38141ff8481085e17f4082876e9a0b048c17e4c49890237625e7c371179d25d6624911112e931262248a9d12ea1124239c9df151216b42394bdb86fa10724bac44902e62a7a224c309089231242338d0512ea10d45ed8479145616a42d1854b1bb937ce6c78ae49bdf10d443d4ddd83ba3ae435d870b0622399c36382fd0576045c2c7845097b711244ba84351a0a3124233887b0a7a10c42d181dd0d76399c36a82c10e7e03d45ed4ccf87fe37724bacccf1a0a3124224804112e9378e21189f292eb119c4ba8a2b182246024bac5a30a9625d26eec5c51bb31c4c38886c11c0a3e642284d9f883205048134d9984360b446dc4d9788f232126c4c4bd0a7a43d2682c4492202312422485a3199e278c2a58cb48e6316a43984ccf9892112429e85a3196b119c3c247c58f8a1352653ca7b20fe29ba5e2c5a9178a16a46534bc5946a2f1456f4ca7897a3c6c35889829893112462485a9237e32d451a853d097a329a65acc4903ba152c1e68448994f3c6c4c14c49a37e223a610cfed22c6414226cc1dd0a96168c1d683fd03ba16bc15482bb0d1e1a4436f871d09b23ac42e24b83883a0dc452bcc210e7d1b362d181dd0d76162e36a8e6705820aec07a858d1b3e1072224cb8308ce10fc0b98ad10b460c2422486bb0e461afc23c8a5704361b3408b901d1c1607741fe858b22851b362d186b50e6a0c2417e83111e8e17f451685890d992f6e1b8841e8893119c56885a31556279454784bd21fa1b1c2248dfa9453168c39a8737145218925d3cd67152d2e0e0b991bf11d52d6e21a8f6896b316b42d78ace96570dc436a84d88dcf043c58b86e706223c2a591c04f1e3d2c162ce81b295a3152c29e8a4a955f156c89589ff9d4214ca4f0c423151525d60ee90028f8b1b7c5ed473d8a96168c35a87231f721bec37185770adb08ac6dc44859d7e36e2130c4850b95028e13080a288e714f4239856c8d9716bc86146b183ba15b2300c5a31bc515b62e284859c2e4152150c2a101a2034c0ab4329a33a1cfa0b9c32902e601042428a99237e2e548718ae3055228e45d38b830b76156c24085f90e6a1a2c6ef89ca890b05cc0208329164646fc5ca848515c60ca40b98041174e156c51c828f1706330c24085b3062243143004485865205cc0208b2314720a3c5d384838626156c86a432982e60ca4478409f813e1b2c242447383ba44b21dfc2ad22b615c21adc53d05220a5482a4329a37e12f429e85a302e615b4871832906b60efc5128ad115122d640ee85b5055211a435d8a291c390efe25e85a30b660ffc2408e2114fa286456381dd075b0aa4667435b952228bc56c81dd05520aec34786df0f8a1cfa194d1bf0ada438c25e85a302e60efc1ad83290e7a277a194c1730ada438c25e832915a22a2415481dd05761a3c36f856b13810ca60b991bf0ada438c1df853d06b616cc2408b5b02e646fc2b690e3077e0d6c896832886b712f429e85a302562a445178b7915b207742d982a90ab625d42398b2b0d621bbc39b853122560aec2418689075a0d6c30a49758b462cac35d473d944a2c144f743298a7a2a2419489748dcf16cc1ff84811d9a17f22b6d1bf02e60c242b6873d055a330c18889e10dce11a446746e78ada46fc0b9873d19860c442d1853d0dce05cc2ad8d0493c314f42d187231c0a27847a38b2516b11b9e8a486e68e7b15b40b991bf097a14f42d189ff0e7a28bc50c8a2513de11a45574b278f522e5a557c3131e8d1cf60b991bf0b4614f425e856d13fe37740ee828f0ab6312455784690e792abe29e85a31f663e841d58ac693ff4524593456d82e646fc25e856d19860c4465a89ff155e329c6c48a250b6612042fe87350db615ac4c24d8983ba14f4147855b185e17fc2fd84430b12423441e4ca793be329c14790c4961f0c24014902893ff14f44ff8b19161e298c0ee85b312eb12044ba4cb58a7a168c3738aaf1e8e289429e85a32009329e6538a88955f2a4451789e103ba0a3c2ad8c2e8dcf2c647a38b0e8adb12f42d18aaf0ada277c5178a2513de156c1ff8db10dce) (ReplayFast.packedGroup 6 0x129c7c184ad0bde0c4421d830905da2ca4169811d05f20c9438b80a7017609d413f882d107e0ee40dc815b0eef40ac20e41b98256051c0f481b88a5b29a44f2856d152d06e62968777037120fe2f78041095a129c7c182d3023a10ec17683090f822c3c03d8ad122b21fcc0ad841d06e20df41e99051107e164c1e181d30e7e1b544e88a5705522acc19789f493a329a419789e4907f0944582482d8b2a16642038ab08fe710540a3907285a70c248a98fcd02aa055c00b802d014a02e420a83bd07b20252010cb0f061201ec020843b0bea15540108ed913a20c8c190842f05a60c043e08b59083a0df480c83d72242056c030839709520fec7be47c195a220b441f87f30ada1f025acc4150282051c25a8ea907b50b4e1908311008210ec568830904360be41139027005a458c2d382d306322d6420a83d702b12d660308827176630645aa49d180820c242fa855500423b6403d831108762b443ff89d10b262bb408e8123064a029c05d827f092a2ca45ac841d06fa414425a83c3030a074c82a86e10d4a0cb445c4b59828212d2594ca4b15562bbc7268b2e95db01041848fcd0a2e067425a49d1808210ec17683090042409c2cf811d02460be447e832501760a0c6d483d58a520dca010c041061217d42aa8b0f062210ec56885950b32101c202841115da047417c8ab10042056c25a808b07aa11d424a8e8b1c820fe489f852105e60dcc5258aab172607742d989d08043010421d85950b32101c202841115da047417c8ab10642103c18884a902860f6c7278ef716522e247a680410876101420783db1c9e00841d48411061201ec5688b590d612e26294851296e30c2454e4b5986122d640e98b7100a237fa5b8d13f15392d660f48d3096530c8477b8e4f07520c44568830911fa0b3c358851d15392ac6176832501760a0c13f83bd072a14745588b058a420dca576cb0f00820c248a9830102aa0894131819d064a043c17982e095d30c248a9801721150dbe2cd859d020210541b7900895a70124815838b014e43b23bbcba707561a8e3518a208a5b347c69c852d1a5d06e66ab81b518e100f668a8d2318b6347c69681b9007a1dda567c4bd0a610eb62ce830920b60eb2566c41502960f6a558d17915552a8e4bd8a6893a317f439a86db1546292c4e88569176504165af85b302091b9e5858b2108d21b9a552cb21065e28da2dccb210b7228da551c55b20aa3ad42ff4a9da22629241d78b908cab14f462b89e106221952522ca67140643445584a3f891217d251ec4691ed51e863d08a94947734fc2c687c4944b170428a452b8a560bea4ffc55b1d2e172c18887131b320bea4f0c55b2002172a255cacd08822c2a244c0410c0e0ab42ce830902463e442328489090e12ac03b83b702ae445c00c80a7012926f65908a3715c245a472649758902471239ecb1f15be0c4c8b346a383b226f22e7c6db19e916462da83130d4511060ee85a30b6a3ecc85985cf05521a4422085908adb0a3c2ad873d0ada15da2c5c58b163d209623a84ae904315b42ba477d88d206ca3b7c309023a145a366c11723061c8a358cad106122c8451b8b81051e16cc2ad8a9703ba30bc2fd831105f6086c7da8db88d47156c1478cc68ce716cc2da8ad68adb156c7f5844322610ebe2ad85b3090217e47f58735075e15dc168856c8b7316e482a458b946a30448d381dd152914be0c284008a57086c6dc44738b6612041ff8ecd0bf10c7e8658db8863b0c2409182fd063a0c7c21744498626186c5f1442f861201ec020812322a6399400f80bd0762121c231426186ee3cea0b9c309008215546e84041808209840b988ec83671204217417384c205cc02081b3176242d42248467237e2e7a224c04104c206cc5c5804102e609840d98bb10b5a2a8c6089010836714ac2338473055a0a9c2ce844904c201040d98b7b22e64544412882116b210d476c858b201114ae020847318220ab4153859d089209840d98f290b4219cc35185a91de617141ff87130e221b0416886251c0a37ec297852b036111ce13091bf008211cc233844916f610d47798c848d47278456946739462150456d8423152511ce224826100820c248df84730a82289c51886a30b5210d46674473a37e11242d0826100821ad439a847321222dea2c5c37d216d136607a841888e716843be445180f2056a224c04104c205cc5228aa50b4a1504224859d055a2bb40d98ba1175211e4894444984c205cc0208a45154a16942a08309237e2e845d48479085e2e321d6d1b7083909860b98449054e0ab42288261153a2ebc51e8ae703ba0aec348871d0d5509862288449054e167413084310832105c07a8371075a19cc43f43ad88a22242130c473075a12f42288449055a168c2c5826113de28bc36583ff1449098629e81dd04c111ce1d6845108e50eb60b9845108922a7c2ce853d147e0ab457485b50b160eb2228c17309b211448bb88fc88a3136422482ad0d621b34228876f08ce1e8656f90d114691dbe22484d90d621b3415682a7008230442d185ed0d220aec0ee8de288a30a9c2ce830902463e4423283f108a203d43d046cd8d621364224859d02e62b44525858b174a119c36646b189b2168c0b98aab13c6152c2c58cb5152919ce0ee90230e7d1366339853d08920ab4153859d036625d426c86b11bde))) (q (q (ReplayFast.packedGroup 6 0x1c440ee86db05a238143d48447000220b2223ca0f20fe2872141c5a30612172c38987110db60b447028105061212f43d48283105a1f3483f87c885072a0483f8a7484f7010418482750aaa17d4256803d01ea00842e182ed05a604741fd85cb0e261a2c16882831822170c13d43fb9822168c2e5871305a2041460885c305da09ee2ad852b064a02ec1dc827a84eb104408080210b8609d422383fb0ff620b429084110202170c3fd882d00c203d486b81dd05e6291c2b08dbe87f712f422380210b8609d460887c503ba0fec000c0010f650fee208810107f5111e01082750912104408085cb0e22381422387fb152a2a3441684810ef22a9a223c0210b8609d4208810110320fee41680610a420bcc1eac55b1b7d0a0e15e82c10552441213ac0410912111413a848915da17bc169427b84f60a0c1ea432f80021f7c86887b285d7086c1fd41cf82461192082ca83152a1df4546402185d60ab40e78c110b460c24254803d13a20bac15684a9007a073c60880210b460c2422386a3020a107c1b8873f0dbe1b543648aa508d228841978b0a820b0c240e78c1109520bac156803d0b46111c3518b0f0042010407a81010956113408b811d021e041469990d903de06fc1b882e10b2a105a082c2ad007a2c3c184807b0b460b0486c86890d221a2c1b885ed0d3a105c2ca8407078e1b9c322831106563dbc2348104889b0ab418482fd02ae0c8c04a844d096112ae18482ad0282394c6a1403d80820c24202812322a600b401e44a985d60ab40e78c1100420c2424484a914962e945558b2f172607742d984810956132e0ee82c1057603d42c6841f16560cba255c68f0d121a047028df91fd217f2254c2eb055a12240e786b118220c2445c856d110d1226020830902463e0c17e9153060239943b78487003e3fd2223ca97164a2a12222c309033a05047e642eb8042073c1758db286f7101c1be841686df0c240918f830ede3f32194c3090b3a105c76c837d0ffe0dec80441cf8042010430181cf0b2e0ab47fd41cf8082180c01081cf063312dc02083091ba215546618321064610bc30185bf0bca0b3c18c849507f2367c3018599210a3a2c7c44319895e0102138c0410c06330c25b804106120c8430185bf0bca0b3c03d8d9f0c06166484288191efa12bc1fc83f51f11073e02086030612008457684af0246047424a80bb07f20fd419284b705f6050413182270832107c0e78e1b1f12148a0f5c8eb08d22352059c3291c1900f67c18fcb08c900860208309004209c401e85550bea129c256815b01660ab41e382fb0b2a2b4c20e40b380820c240ad80791f0610ec568827d113226f444381dd016616741538b8281670bec10d81ea807b09c4020843b007a1ffc1d6403d86120104010843b161e0bf417d811d04c6043c01e83090082008417d82fd02460bd421d80b304f90bd600b8019070a022c11382a18176469213ecaef165e0c4c59440b3808210ec184802105fa048c13e89bd05f6086c1388ad1097a02cc0ad807903d628b44fa8481155d07ae0f582a9075e2b5a059c04108760c2401082fd024609f417687c105f609c482d84a902860a8420e837d0166070429491611a6d0a8625e827d05da098c10d85a307fa16542cc840f1bfe0f6c0e083a91c9e46846e1851d0dd614843398c150c760adc69b4271808210ec568830901ea0bd415382ad11fa12f413885550bea122413e8e6f137a11a42558a2084fb29a44f28a8f14b625d454b4271808210ec17a88fd097a008456882a1008210ec3ff81010566166c2cb82a701ea0c2417f8087043601d41318227016e02ec13e8271092a0c6429482bd0a2a1a3c1cc86eb06de0fee1d4853685eb03d4010804108762b442d1830905fa048c17a882713a10bd6184804100420bf4150c12304eb04743f98b58807b0bcc16d4021808210ec18480210b3a0ab417b87ff037200f41d6877702b100f601082ad03720bdc0208309020200f42aa80950bea12b40ab41b9814e0294192403d80420acc08081ef082a03d4020843b06220ab459482ed06121ffc17b82f5054e2b44043803d037212d42f783d90752393c13a80b705423bdc18c89bd1cde221c0ee8cdd088a34d218cca6913ca2a3c4018a9684eb0bb42cd859706223f8438b827f0a3a148469b91131492077455441b985ea1dbc24a80bb1fc100f620a843b06222ca4176859b0b2e2b44095819d02962b347f083a91c9e09d4141827f0a3a00f48898cc103ba2922043c59d209e46ec23240218622010421d8ad10b460c2401085ef094e12b47c187c103720c6408b883f02b6021c4e8852d09961a8c20e837100921cfc41686df0b720fec5b884470d91132e020830902b6021c7c18319022e10ec1fe8ad10a5a1a8c1fdc5a3061216e42658a21075e2d7a043c04106420c8c184843b1f061f048ac8087200e295c416841d00c20df41e9839707f5295e8ac83210612010421d8f830f8201ec1888ad1081e37fc1ec83a91c9e3bdc89f8f4d153a1ac241fc309008210ec2538f8315a2168c07a87f3107e27465d28b930efa2dda41fc04108762b4418488278a5a1a8c413482d861201ec61046a38b461a8c0ee8a2d0efa28da413d1b305810c667c18311008210ec568830922a60c040aa802d039e086c208859f22c6169c18c8061104e3d320dcc0410042) (ReplayFast.packedGroup 6 0x407a255c1d7043112a617080ed81da167a244c2af056200ba226c2810411111e2028465028e39f2222c46d09490c6618c8f70888311d422f442f982e361410a8d5a87f70ffc2408e7e878f37fc01780ff08310ebe23a8020875b023c1ee436f911e1204446432f85222662194cc2d11c6120446c431f8d2a1cda18ec0e501ce167a18cc17502a9054e0d7815285eb17346d842ed8522431a13ec51b0df509c62a28fb68043363c5f24001800210c413d80208367156c72e4021800230440d980210b520bd4223831c80430004218802103660c6447e41b3800210c40108c1104fa06cc1768271086e21ea138ca09141612046f941b3800210c40108c1104fa0ab42d1830904e20c6451686b10366156c410431980820ab4301831885db0ab4184831f06120bb42b68a87086e29ba176c4bd05d90c7e2d4832903ba415436c8e050dc6156c18f432994be10dc52e4271865200042188c11004209f41568309051e09c42b686b084e330441568001086209c466181dd06220cac87f905486530004010855b0862304413e82ad06521ac45518b170b661204367432998220ab4000843104e2330c0ee8311235a41542c486d91c0a3f52176c1dd1c3216248d6428386223f5213ec2ad0612048c18091530506089421740218002008413e82ed063b284421b8a2a85db16a421885a3097a0bb42e3900b0e220dc420b83fd0c2a3a3415489ea84fb00040108c1104f90bd653b843715190bb64ea89d3056f0c4c6c0427d84fa237c44691b1113d09f621b88c7113a46c444440219822000421885a3004209f425e82b7140a27944fa8313055216d47ea87350d16189415e83fd09b10ade13e843106120ca4244852d137a0bb42da82b685db15b455942b783ba12f4154844114522c5c240912a850701041848517033a12c2010c0010862010430180210b2a165c20c8445096d008602084311ff90006020800103460c24303802118220a0c32a85a9088e2212141c0410612225c30381a30ca9008602083090002181c2fa8c1100421554020860703460c2413d8283055a422418d831d023a3a7c5ac815a8507010413d843b05060a9c47e91af110d0a0e020827b08760c7447e843b050610ec443843b061207741d791b515ad0a0e51b91b115c10086000802104f7010403dc6071cd50086020843b1131000600082ad00420c24608807b04f6155451f828284f7008400082ad00f6172c389868b065e0a9c6ed83ac80f730440008021061209ec2aa8a3f00f509ee15685cb0e2238143898819054e021c44b85a90b4612f4312827b056e0ffc8bd8a50856f45ec52940878b3a3b64091808685432ce42348b4c8507168c14185cb0e261c5436d868b05da1e8415086ba85070a0c15b84690b461e12176c5a3097a415483f81dd142e28544f483ff0d950ade50590d115710a0e50390d1156901ee2d185a90b8a01ec38984bd0db6329c7b58469111509d625e907e80f72a5451e8a82800300842d18c11000201ec13a82b7007a0a0c20f85cb06e21c4c36d908120d2162c3878a1e850700f407a82830ee630140ee8a1f08d228d215bc021000209d46088283091209d403d8c11089a008213ac021000201ec1b78c110b9609d438987110e3a1cf4522868b1c0a1a9426589f306260bd213ac4bd0b46172c3e2871303ba1b6c8408371082e0ff436589ed1dea27aa03dc001182200842d1807b04ea00f41418a95150611a43c242838b961c4c36d908106e20a0c20b4275891209d453389e3152a0a3c2e587190e221c7430c8e050d4a15dc2b08aa70b82299c17a8311078d09d6020848904f6172c389871d0db61a948408371082e16541e38311065a0614258810588ea1eda03dc02100f6296453389e30b5e1714147871d0d4a35b4195407b9822008418489fe80033044010800100f600f408284a9007a170c2d182ed0b961c4c34582750f421ad4150c469233d09d62e587130d161b6c38885a3097a415484083711a8216a430a82b719490416184807b007a000460880210b4609d4150810484eb0084184807b000200f4574811d07f501ee0008c110042122403d827509530a84226c5cb0e221c7470286bd0d4a113451d81dd146a28ac50882f507fe12041888e7f078e1704523444d962a280c2d6844783ba45f213ac4890002304401082750f42172c52287110e3a1c5470286a505ea31bc18989f285eb0cac741828f090228aa169c48115c909d603d84bd0042000460885a30b961f1438981dd03b61b6c8408371083a0ff4365897880f70004608802100f6172c38a82750543172c38986db21020dc420e82838b2a0f1c1888c5684f72984642848114bd01ee0108001182216a42e2871500f609d65338c6f13c501ee01080410b52171438982d10db612240008c11061201ec82a908103a60dc420e859904f617bc25683d922b20b4c1d48f95023a370c13a8fe684f716a42e287130db642041b8841d080e12241848aed023a09ec04582f505f60a84192427b95da04742cc80410b52171438986db21020dc482a81d3097a0b4440c830900f637fc13a82fb043614dc1d483db028612d423a8c8484eb06e4192827f01760f0a000cc11004203d4080841104ea00f413d828300021fec41691090b8a1c4c36d90d720ca07742c68a1f20fe2842000c283097a0c242e587c50e26)) (q (ReplayFast.packedGroup 6 0x31ae0158019020501de03b83f1202908b61168c6d18be08ac6354cb58bde17cc1a54ca78c0e0c347cd4c998b7e143e39382de88a70eac3b2845280bf017c287468784661a1c15d429b8a760a6a64bc5590ae90ae62c684b907061ecc15c841c992715442774c4987fe3122648ce39093d07c614981f0991f10f45584a59842e0e9a326c181092514462a98040875b154c1d6422f861a0d3a116c22d1ade08bc695422d846208b4690423f81a208fc809450f837e3232077c0ef01e20c0a285c50b14b10c0e28785110b3d07f68538263060500de064803682130d9c20e40ed81a63c62006c0eb01d9002e005800d021219340fe4c8d86c63fba281c30902b513f628184fc991715443fa4c89861e02140ad4c879b920e7c6134c85818e0642637c30718dd024e00b809304a50046237801098e334dc6ad8213182d31be725817905f5316e4358861031e210a533c20905c91c2e4c7897b135119762d9915487bf01dc03a807306061674232413b8a9e0f7a097c70b0cba04ea060c0c1025d202e038807314cd0f7e1c183de900f316c4058467100d316e234846d103d2a36546870098a301c403a85ef0be2096a627c5a31f4131062cb859b0a2530ee2a39004987301f41e74c3788de40f261acc35190d04c66278cd30262323a617c551210d10060c784008ce70ab43394c2d80ea01cc1568e4a950b04c462847558eaa2a121c7c597071d308603a80731841308e03a8073060e0bfa610c30505fd099e05680ab00ea01cc1678266983f0a8c1294c19815e02b42b74c158a9e3e3a602ccbf1da1300e2ad87de97cb153c2744033870600cc3d94bc78a7e11c435a4bc58a7a47025d8c609092616fc7fc4baf8bd62b4a5d6c3e107ba2eae1b883a91f8124f649e846f08d62c625d4c3070492088c3054249805e049c83a40878246021c533824905f90ec61d8848708bd2e9e2a88389183d2e4e12d80d101252e4626481e30f652e361c18bca97130aac07b82bc970711bc35a4b778a8615da5b8cf050a292d7e2d7903121612d664cc8a9903b2277a597d171225e28e2595c54320192ca62c682ba964b048c8444b178a860f3258ac1a309652c3e75184d2961714f471d4b059132077447b4aef8b820b92576c4bf0ab239ca3ffced509551aa6354868889530a143ff42e183b23aea0bec2dd05c205f4254810e85b3072c16c4ae98446392a56bcbf5074234f224dc01709350b6613f82d9040d2b4e0ed83cc95a31314567c54f070613a2566c1f31d912ace2a884ea95630e0c20b477787f21dda322c17b0c892abe5558c0317f52aae5558215042634aa555cd1d042e3552554c5f302ad007e0168025003e005c184860a954f06fc7af472d81ae05843964aa58b52402a551c04d082d2a761ff9052952b0fe476044f18a9e13c2547c0e301ce118241ec133025a31022bfc53b0afe1bac298883d0b02186a2bfc7390d9215fc2fd458788f2381435f85870bf12a3685f8dac950b2a1461c4a83950630da097cc3b191a04bc64b4a85992604bc6454a83991204bc6484a4b975615f201bc03714950afe3d682be94ef009c1c540df81be0422537c31d020529a671b8f5e94cf0c340ab4a5f887e04a252dc5c30a510b5e16682d714b314042cf4a57871600ac0814a4b842e0192524c6071ee5291603e8886947b005451e41ef809e00bc1c081ee947f01b40358c4289bf137c0f74a3d80560e2a51dc89108f62232516c603096d28ae2628eca84f3071c13c820694533dc40b8815494432f8c14890c4941f22b40c7884c93ff09dc77d8e2a93eb0d7c84e42cb87da127202bc05700b20b2a2b1c56308fa17e24f5c281041907be02781ee93cb16ac2b385f886db1664230846506da42721f1c54707c5278e2ad85cf1d7500761bb857520da00723fdc3eb16fa0c443fd49d39bfe105a1d2c3a50b89274623586b4937b16842388bc692eb3b4438c861912d91ffe25e86df0dd61ffc26a463b8ab618ec1a7828516f922f667c8530907f168c823482d8a7615144dd420b8396082a1cdc1c90736466c01682d7041513ee0fb84fa8e0f151438348278246167417e482188da1ad240cc12310070c2417e47ff8f8a074c10d82548ff70a141a544bb8976150c39a87370e721b6c36e861919c91fce2a8803309dd1f7e146854716f91f360478f5c8f9314f456747c58a7a36e231bc6070c6d1f062a98c228f6f14f484047b38a9e3b5a3a2c46d0e891c3e2a8870e8b1705842c547a18b46441a3c2c299052e02f23bec4690d751dde13b90168ee714ec2a28b768edf11e473c43df80e201dc1ef421f9d5e0f620a9c07300e20284055815280370c240398075015602b410f801a8e7f131c1c084e88e7b0c340d1815a8e2f170428c470f8992078c27546e781ce0562367c0a719311b2e017811f20e91ac669b8c75045e35d2351c991087226621e2c3c50a611a361c08407083919ce0398075060119562f8815a8b7301dc2dc464583020bf231dc31107d517f602784e88b9b00a47b145b986be00ba2c5c0d702110ed61b583b48adb0b847ab82dc8a5b1014867452ba2be2e0423d8b9a82371a3415d40f3823605540b880f2859316d4164452187660f621dbcc0b1b160e7c6c64121881a04841db8517a13a11921dbc45f08c20edc0908e4089b316541fb44cb8b8212242cf44b1917a) (ReplayFast.packedGroup 6 0x1c4c34585af079a185c82e82c91c52077c149872c80432af42a180211256293476887db07c61c6423889e7156a0c1c76b855309522afa010cabd15723e0c23a8ed700412ae62a18ab9149a3b443ed83cd07c61c6423481d313ce186455a8e4f16ee3b5e2ad8abe968f2d1c23c848116793b56187808f02ad08be30381a3045d3b362a187da9d97156c25446f78dee4272764cd7305c93b0e51e87469d7f11bc76d47c58db21b8c3e24eb9852226ba59acdff08312a3e5478164966711ac2388b32928711a44a14949929211c42378b349293252423689429c5f029c7174eb7815202e40d34eb580920a924c8cf4f069925f64be89909d6744d4874497d83ba25f2758d1351f093aa6102852907ed3a9e024838a9cef0c3c73b4ea39e3a0952514c727145134b62cc859d1a5939960bc90ee812f034404b47478e8e399233cc7470cf12f863a38be093571d1c4d543d38e8e0f4a6f1c7471bc533e63a38cf880ef1d1c03b426d8e8e09b2646c74719192ea63a38ba889971d1c26542498e8e0922043c747010d3a863a38f8683df1d1c0f749d38e8e274a305c7470c151e163a387848eef1d1c3bb46cb8e8e1b2a2dcc7470b710f1e3a383c689131d1c2444e9f8e8e402274bc74720e909463a38250982b1d1c60a426f8e8e09ba746c74720f53a2e3a38f089d0b1d1c80b475b8e8e1d6a05ec747017900be3a3802e9bff1d1c6ff4e8385a21b92740c18f1a9d14be35d8e67216241740e980f51c9e42ec142852e9cff356c0004b77850a2dda73cc5531d8939de2a9808f04b512a630c8543095215da739c4750c6d36961858350904f02646d280450839073e1848827039d39c60b28e7c9cdb149c27548c1831e2302373c28f12f90dae0a7919719a50d86111808f0dce0d841b58f5c8dcf1d1c18486cb005e0be4373440d8e8e1a5c7c8822308191f562a783e081a7034c3ea4a25840a2892735c5c51ffe365a006c00d021d302e07a87a483332ffc5fa8211181501760fb805c832b16bc525409d833202740ca4cf7873e342265ec213197907fe72f843b03fd2fbe6788bef042633da216c30908592ca62a88e248ad71b6c3458b290ad5078615481e09c9f0c3c047855304b9325e18785511ba132062de85e4980314ec64b4177842e300208ac4051c0503a6074811502ee2db2620c59b0b2e167428c91991881042e2a78383021530fe27c91390aed30d62ae8574899313240df84ea96b33efc3e44b2f965e2d62098c131186925764b0848112b92f860398be0826304c4099812d187d2a468758e4f1521189e6898c810c4e32ca22cc981086e25f21dac45907e20ed22bfc55b0afd39a618382fa98cb01b4034806f18c939966ff841c9357167c206c40d081600ba4c5c98b051e26aa72ec4b702ea12ba576c5c70e260b446c5822b0a6516ae2d58aec9ca711b48914d9f8152367a33cc0750cf1393e2408a889c9b0c1417d4e3d9d0a3db414d4e3b853a360a38fc71f17c51bde63586f69c7315143914d2d9a2a1472585cab10b321eca397cd2d06591a162d1872e8597168c585426584ca0b2c3424e2b8522440a0f0c5af0f4900ee01d81e094ef004c53b4e29865a3b7c7684e1d8a76225a70bc023020507160e281ec9c2b156c29d90489c23150c6904ddd8ac2365a478cddd11e1382e8388e6899a7151c8a642b18562334a6fdc5b321c1321629d91c2953b11a454e4b1582c23212090c029024113662cc84d88003133c0004a3f8c0e2c5226fc3f51e4d0fce0e284de804f0fcc753401b804e006a1e1c069147d0ace15983c28d970c243654df78b4a400a6e9c5ad21b931de2de8c768243005409044d988161362327c54b0c9d006e009801a9b8f11b47c544858a7a1212643c2af22c504261ae8108968f2cec23d8b46983b38d41ee4c1b8b42169454b43d384e6405a0b2c103009a3f2206fc16501bd0cee024835f07a60e2a199c333067617d21cecc1d190e0e841ce8c1a983b374c6e383a3183937be21d8603095d378e08080ff04d909fe13f820c9bbb3be445b4011831e00426edce270081376623d8a8c88830ea420284409b93082481684c909d536e62de8cfb215e373c140862e9b5b11bc35d4d9f814a124a6cccd130bbe3402546c18f1519365e2a285748b7708140e844fb8b760e4427d4d8f8a8a3c4a6c6c6db0972134a6c5d0010b8d360626287b29adf11c476d4d6d85223c4a6adc5531ef1355e2a386ba9aab147c2f142358a8e08d24f0c53b13c12ece2ad8561176535062b088f89a7f01f42388e1104750a5614682948b9f150c2ad85cf0f6d114e23484529a7b034c0d74d3988763f2269ac2911e2134ce27085229a5f11d47c045e9887617a2696ce77058d11360e5844c9a5711b41384d2183b634762d286c90bda1b7c3488d1c9a3f152c0ee86db0d16347659484d493d7141c4f54d158cd60e52333c0a70ccd33ce067809699db156c3e24ceb8096011c0ac400980aa00225f5c0e302512fa65b4854d146d135e0ed84d705812f9e5f38be917d6084c6794be9842e08445f44be799da2f9c10a8cea852b151c2b082950ad133e67c384ec99eb1b6c345908309a920fe29e883e99cb16947144cdd9ad635341098c3299a742247ef831b01d240bc1724ccf861e055226bd05f09ad330e2388fa899830c1c12a4cbfa35215da636c26315dd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c44d80219ed6231a007c00f1136227c21b889c801f003c01085af1136171c38987150d1610c474785411e9e2d7c82e81d301ea2c2c73e85a101ba10dc465877d11ad037645d877d117d003e44d800f01b90ade15b8bc708d6233215bc84f0efa212a06ec5af08620adc21b884901ba230a007c0211136003c00088a4801f16bc2e387130d161c5421885a120f2003c44988d120ba1df407a8e7d11c9003e2d785c70e2a10c42d0800f2016222c1b8877d1f92223a06ec4310a7a402c76d837108d63f2445f843711ad015e4288439109100860108f371135003e2d785c70e261a2c82e8b5f007e1c4434982a900ae0b442d0853d097a3ebc80581d501ba41643128b8917ca11ac1ab8611001e100c34c843706f13cde79b8f4f911210dc4464f378b5e171c38986db08620aa43d280f5083e0dc43db88a5070624845f28d71919610dc45d4921909a10dc42448a59f26236a15bc5af0b8e1c4c34588db0a7a402c1b8841f1f9203d482e89211e9e2a1a010c2b70041037601f85c70e260b442d084bd1f5e402c0ea862501ba0d5c79b8ff6804316bc44d85c70e3218640108b8d08c622aa010cf570041226e44d88a5113622dc43885af0b8a1c4434987130d1635c444b4f9993761df44e34d71862635c27cac54f1f1f0dfc2904ba383b642c244dcba311363e3c42f4f918aa63b2a7c7c29113c12e8e2d785c50e3214ec5d14f87887a36ca6b8c5af2162185c1088d7093f70a344fd4f7f9c9e034c73b4f7d971a01027b8c10101fe3a8274ecbcb0b720eb2746c46f21a525ee4bd870b03b227526e4c53b0c3936e61cf8c1685d7074c1b882ea908f11b482c4113a17a211a079cdff044642aa075c111022603ac079494f9d1a253a523c28f148d32664298f7f116530561b3841697cb16945e3440da0ce10322d5c53b0b5525d629d897497b72f6c60a4a25899a2892090c02b02412f6e2638be49233101c5ed40c985ce326202ac0551d3900260648008917b14ec45e42b3804a0aca30fc9190c3d308e28f8db8976309cc6e443df83022ec2124c3df049100762a4801c93c7150c4f14ba998462ea2305d0710c153dbe2db8c948f9b150c29d8aea85d739dc17587cc9edb11ac53d4d2d8b2a34b27b5c43711bd3da671a83d89ec7023402683e09e27234c238885692af3c4c4ab4f5f9da23b2c38c4f5d8826167a7abc43711592b6e233846f12c524ce499846b15b53d3e23590589e9b3c4c4b3846912ad3c4e235847116cd3bce31b81230c690c7e18f8fd49daf11b46fb49b384da36ea4a9c1111da6102420c472b82261cac0b8834c920f254c2388f12920b26cc48389049d1b119c4a8490788d2241a4d9c47108d626ca485c90b08e226da66acac908e224ca0b2c0e302c92a16429847111a12a0e7798ed6907b2a0c41e8a8519a90d562cc83551d412436486846f08e22b1a729ce53136a11bc4824e4b9c9627c429e89f29c9715042a58aea923324648ba49b980320242486c92d08da24c2256c9bb08e2243a19ec90d08e226e2042c30f023e1b2c0ac8e4b02aa0214256833d21423a327a3ca091e53075c4d74f2388e22ce278ecae508823e7278dc63509693c661778ca69e2b11c42358ac492a7258c23489529e2711ac5b14f118b5217ea785c381078d2f961bf8be4841340bc1044f09808e012c0ad4f05898a42bc1ae83f699f303fc0808cf89ddb0e04776461b88da186c6fd4ef98c0e388a77bc2ad0f513bd629d854516e90826104827304a93bb626283891a7d2d96235847116c93b8642a818f11dd3b7e1c48ea0835b02a405c81ac9db314fc1d590ac81ab42ac3a340998132035276bd0f717292d3e8bb8b4e96db098c5b64e659ace265a636c2ad063601046364b6da11204945b64e578092056a714c2ad063631b68448fdf1ae631b26ddc4050b3d35de551802e9a7f37fc265432186420c8c05e4b51855a2d42682c43710cd05ee249817b08c930962cc8de308312dde156857116a3143c0fe4aa3954610625a6c5a908ce11e472b4b3387523e1255ec2ad063635dc8444ab98a9a34fa4d8c5450ef9250e39382e48e2f081438b4937862210b2495c311043639a23c4c93708e22bc2010c02111863b4438c86190f1228441f188968edf04dc11d472d9666250c4a341f1850a292a043c28503e100860438ed10e32186438988c300420c142d085430d6a1cb42a98ecb129611bc2478b4e8e5b1e2459c84711295021e76887190c321c4c4618021060a16842a186b50e5a1e245a7876f08ce154c047808716991e262a1861c8edf2d3c2368b388e5b150c18281a30c0e18ec44b8ad313611a5e1778dba88c7156c6cb41f1862208ba010c02103e2118c2a188a91da21c7435287110d263814389868b0b5e0c4c6d887010c2641647ea8e2906560fb444b816316be41746b881350f123092231caf706260fac2ad8b5083e3230c095802108c607c457d854309533b445d1871883e33b443888e050e0236c41f683130d2616bc2a186131faa225c5af84a90592185c6b88ad303aa1fe40b581f088c7048c18485af1da21c4c16884630d2e0c440e782ff0752086c6e18afa8d2f3b443888e051faa2bea231c7111c0a1c4c168868b02460c2438084751f221a5c231859d04360ea46828fcd1b86399407a905d112d12a62a18ed10e223814189876f0d26) (ReplayFast.packedGroup 6 0xc9c12f84390b9608c438c871b133a1e7c481879d0c321b4c2a284451f9e365c2be8189031a0fb4703425f9ca626b42a2825e8463025c01d8e53105a108a0cac03b121226844da85af0b8e1c4c5f289cc812f00ec729807d0452003c19386a313321e643cd8901131a264c2e585af0e361b4c2228189031a172c38d86d30a8a0e341328e6a80fb00ec15b8365050a168403e84391292025c1388ab4812f10e44a48f4f20b101f601d8231056e0d9404b8285032a0cf44f78ac71262075c03e8c5c867b16bc2e387130d16127c79c83d2832b0a0c0ca8a54856f00ec19e8231068600ec15b4365846200ec75e837306860d941e9c3d30872252482c89e687a7245c4f78a1908e241621b2c5c3051a075c1778d228687172c389868b06860f4c1b290d287a7245c4f78a1908e2108a1b9c5a1223a0adc7db828d13ae10e44ef4365921a16bc489434383ae127c4868df6867b00ec79c85eb0a8a151c4f48a15140e16bc3d842b7a11e447486942838a8a29f212fd0d320b2268421c899a846300ec6dc8e530b8608c441e9059133508c66dc8e5321a500ee007860721820a0c21885c305de003c30384cf19e608c481b8f03095e12dc72e81a506860f4c74287771d1617d412f86f7007613842bc403b98ea34dc1b98c710d6200ec6ba42318506003c303843119e6170c1778231056e3f242708a48856f3af43c4872c846331d469b8d85182e08c410b84588507003c61782831d7a0a141c642839d7a170c177800f067a0a0c69b8dcf1b0a305c65a82170622346a141cebd0b961c4c141800f0c0e170c177868b060a29241a884e1034a0adc7d58fc901ea3cac82e8f8506ca2b0215bc5cb0e261c542d0875f21a60adc469433d8b961c6430c85c30a4e34dc6c28c17042e434c2568c0106790a0e44b8283050a2782141c5cb0e2238142d488970b860bbc0078607060a0a0c1a543d580c20f5245dc53b0a8a2ce421c8b6e8e5b1cb482c88bb086e2ad245dd05915851e263c488bb08e211a44a348bb8b422f323c4c8bb20b22afc21b8788917711c445d4789a0b22b52396c789086e1cb24a3c947086e256a4abcdc10d691d7e2d085cb0b521c6438a90330c3226c4238846312cd1d1e2e2871520661cb44b289570e8e1d7c3c449658b4211c44d88e6b12ca15644b34f4f8a8a151c7a78a069f5325248694201a05e08047514d419d92429a442c885180635043ef4885910625d44424fa7a05e4592581c33d0f5212b2580cb0116062bfa276c52709d93e862a4854b13d13e6e2a4854b12fd1e862d48ed11db61c4c4c587a10a9225fa4c5c9870a9a26da4acc9591315387e75089aa83a307442cf4c1f80ea01c405080ad183d07460e88dfe99e733cc25b4e0391d60eac46a4ceb848208ba604ce1f10e52ff61218bfd042230224acc29112b12b6e2a38ada8f8b1f1475d4a05a2a605e4701496999d6422a228c451047525661468a0486eb0dd44b4846912b10dd6238846b16d106de1ba81b69f271aac86f84f89d1b3af486940479f4e011a489ce8d206611b44894e1f90d610d44334adb851a362a23bc4771c3d1a4e56d86929b73151c2a2897e9b57151c81f47918a761e426d1cdab1b72368a7b6cf6d095d332666482fc9edb18d46e14d7d8b0a35f27b5c87d08d621124dfc9bf16313d3e21c8a189a0f454c0bc8bea99ef2fb467b8d069e6f216423788f282f302dc11381789cb339646694f1585f60c940bcc2fb02f20c02770c55b11f939867c283289b8739740d384b697272e4c12a4dc188d635fe2378b60918323044544d7d8b463ec245acee11169357e8ae846086cb0d944aa4bff97fe3582098c1311781346e68d88729abb37a46e683a3185520f6439843910d519e60e886790a3904c609882131079354e23887a09583266c56089e718062afa68dcc5710e1332639382da97bf122c1948de696cb33245b28bde9a0b238424088ea99af105c09d8dfe999734144394c818c0a3202606ce3512a92ffe5ff83a31ab92fde76e8ff3069d05de0bb8c0d17ee085469441779aa605dc68d4c0797fe0e846af4bcf9afe35f41cf8c068353029c05b81a88cd719ac7208d1496b32d6475d4b65873e332a5abcf9d1b82118a4aacda719ae304a4a6c20502f924fe6988c13042635623b5c76b086e1d8249cc38902023eaa1aac13b07060d523c4cb5708d62532023c04700651d1e5b2895481231e2404884711272325449f456788da11a4238896081232bfc5788c95160d011e09d83830a9e1a341f080470e8e2e4404880a9077a3982210c4bf0ace43ec21084f6978f10dc46d46158c2a11c47b64a17942e11c42348914942f244c2358a1697131b6c16887b7230e1f223b7c5eb1dd20a2c0eb876e9373101406ec0dd06be11924b5c46b08d22542365c90908d6270a265cfed04da132a1d6ce4f04b22f2c1d681c100ea013c1af86ca925b3c544968469125d247e2ad88bc921f24c42358ad8917f14f429f8ac8917711a44b3489b80ea01c482248519746243a425c03307062e440f28746900f18246ad47f5897213ba175c4bd20160bac75d426b88da3b6a0dbcfaf0f92370c13581b68d33413c4034693972a11ac4b546258b86149a30ac91f08d2248a308c5270e1d145e4dc83da880712f42698bcf0c290de629d86b486af153c3fa84f081bb101428b8f80801f)) (q (ReplayFast.packedGroup 6 0x3b4438982b310b6347c4c98d5312010cce56987db122211c44ec42db85660af629c8a4885672a143ed42b1939e39cc6ce42a18a963e842a48ba313b100f67cd898a8013170c00480e9007a0a842628c93183e2e9c1c084890b821314179894d1dd90a0e2628c9307022e9c1598282854300f407480091d7a0a8421885c305e6170426282ad1f8a05f43b582051dda37fc2d4841f02020af2150c2b1001200f42e085c301d20bcc26282ad02fa2d4418885cb0e3a1a9438a85a118ae3af41508ec71f310ac601e80090b8213141568dba85432c243be8b1e81233bc40bf84b2807b170c04880e9007a154400d8f79032a0e241c082098c22021201ec009012203a42d485c70e321c4437486191c0a08242d48ebd055a0c2401e8edb0b8e1c4435e8e050e32186438a8ebd0b420b6c18882fb04360a842ad8e3d0a6a0ac45a542a185420ccc6cb89b11e410cfe156894305f90b6e7ea8be307d63334523861685631c6430c85770e221af4702871305a2365c1998b010f5214d41478a32841316a416d8e8f05620bc466942018402082216dcf57086e0b6a158c2b115e62bec2108af88123024419f85a905790cfe2a2853b16ba10dc59c40dd96de2d345b34091868e00242d480e90b961c4c16887111c0a1c6430c86e901ba434c3a3833f01220d3c4f2844120dd0d3e3888e050e260b4478e8c5713c2086c188828f055a39a450e433f92da2dd206ec3470b961c4435e87190dd214ec77a8ebd0a722d7459c833f07221abc06e87f4868f172c38c86190a8a434c23886770aea156c4b940dd880a0c1c1c4838101ba2e4c17c8ba8868738b45a7433f86662ce219ec12713710cce5ba8b6707f62d72158c43705610b6e6fe887a85632c4c158896c857b35c46b78920856f14ec2a28b5c8563151457f42a584862ff45f942558b323dc420e42499fbe4224817825481d303a4218824900f612c2124c0e9096230bc12442998a764622124c0e91d1e35c42a689bd124108c620c8aa31cc503a6074823101d20924020428384ca3bb2124cc2f01d209247818637050618d41584283801203a412485c30c0e068c25b9057061a0a140908405127217d41528ea10e7a10542768fc5054e1cf407a85cb0e261a2c15e89e1112d03a6124800905061314074829919263d842a8830b04b601d42628c93174e0ada074c00901d20a0a158c66d09290a0e12480090b860a0c2a8830b053238242938f6107122acc12d859300ea0ac4750428380120a0c156830506363f7c1318cc8850716a42e287111c0a1c4c168800904920cfc1568e8d1d7a221458142559ae60b6a124c0090492131414185510616095412e8c9320c2012415bc3810567088c69f42af8c0e3c6a141c00901d20922132c2af0b7503a62e082ad06363f7c844826301d22bba124c5c304920c34132855104aa09740448075032a0e042a8830d0a4e1c3c2fa83c70c0e10f2132c2490b8600241418ebd0b42172c29387130d6a1a64132852700c20e0421e83971bea06f41784283863608ba132c4ed0b3233e420e42498012170c12485510616099412e4249801209242e18282849300242e185271d7a09247d482b7060a0ab418d90891f4e0acc76442b78b2613b421e8e9503790ace093843d1ce1092618280090b52181c03085c30a4e3af4156831b21123e9c1a78727034a0b942c984ed07020e243a3816f04920acc2438df11bda17dc6e2426584ca164c2938ab285070c1418d83bf196a164c73642659fbe088c2a882b1060a19cc18d82ad0412350470f80491c1106264108992801300240078189046315441868230831300240c4804084bf11b43ed42319c4a31440ca83810712021411182550666182a042ce9f078e00bc20a808483e32e9c785419599263dc43f9418d824626e20c4c009001e170c082c2ef012f329c18881050c6d01f644b853b061a181c0d1863a80c7181c2e1855b05de1fea01dc5450af9002601d80631576018c2188009007616842d785c70e2601f445d80970872252435a40978b5e171c389868b0b42254482e80f51cfa255a03ec5af0b8e1c4c34580630862002401d854520b2449c2b3406380fa1544007830b0b8638241c48b9304f20dc404b85cb0e321ab40318189156a065429d8aca8313018c2e587190d5a01f42a8800f0616170c7048389172609e41b8803b0012025c0c4818d032b0e9c1c68217042a34620c4c1890a762ce20c4c5cb0e261a2c85887190d5a170c2a88e0906e20e9c10b82131ab20d1c6a840638b961c4c353807d0aa2003c185809700760624486806283131514004803b031206364a484228313170c03e80090aa238242e587130a8a1c64356868b06e2025c2d790b114b2292a004c097001e01f4185803b223a00245278a55149a380421c87130d4e1544031c5c30a8a018c1c64009807644440044063850a0632004c07d0aa2003c18585c31c120e245c9827906e200ec0c485af0b8e1c6c36987190d5a447404b81950f9e29ac74483a5094a0e9c0b183e900c638741c68009042e34620cac07d007616bc88e8097001e15142e185510b8e1c4c353830b03e2063612e825500f209e41e7918b155d06262d785c70076447404b807d001e0c2c53e87130d4e15442e18283071a0a1412e825500f209e41e78aaf06e2322a04bc07d012e0654114803b001e) (ReplayFast.packedGroup 6 0x3a541ec45c59d0614ca2ddc6fb00f219f411d456d880a15b22bcc4750dd90d5e1c183568adb446c6bd45358a8e158429a45698a8e14d681a918c8a4b11ec24ec49d1fb21de2287cedf04a90bf6156850f05f90dfe1bf83870911092618d82490b822af21a5cf070695146e0ed81d913ad13b62ad87c489a339946b381d913b9132e4f18870895b076c4ec42db85b6216c0ed8874894b31ac0844015805200540158d3e81930ab418d80c921110eee84b83ba890f156c5aa44598bde17cc1a8444587523cba211c5990b3a05f2210c37b078e0e14080841e8567159c15943fb880a357a1f5c84308d621a216dc1dd23710ace16d82b31afd0f4e15684ca879f133c4bd401f8446007a1dfc2050ad90e9e0578394874b156c5c44361820a003a045c08b18a90d2660683d8838710540ad410583860e941b8803d020a0d842a985a90692393c0e98b2a8387041401e83611da21c4c36d830d101642ec0e180f501fe0e941b8837d0f6e00bc44b851b03a6088c73b43a5807a04145e58360871b0e541fa8636838704040e141058006074c58b800303a6150c2d4810486e700b4651436583d2000a01ec00f1da20d941b0830b0e323e4401e43659da21c4c34584cf112e0d941b9838d1746150c3ed846f13990e3657387cd08de1f6a1b9c361061600f42a9848e86cb24d444b8ed10e261a2c4284361899e304476887190c3218741ac8ed10e261a2c44b89f3174626221acced10e261b6c1f18897097a3aec158c5a90ab60ac211ac90f08de08d21a7c6cb08de45021a1c34308ce11ac48b4343945e11bc48a423588ce24ba0eac47b12b500f601e816d8146074c58b403d8a8600f452785af0146074c082ce19097a225a01ec5490146074c01e84710146074c2a48ed10e261b6c26d8377079a2472051c0a3001208d2051c009150a0d0c001800906b20d3c44583cd03aa3b4438987db07c61c4470287190c320b442d48f130ec637cc8c48fd519da0a4c082816d01450d3e76887190c3237245844343869e0ab42a4836108e20d0c1b28373154a3d321b9c007154a25cc76885c10e2636346dd43658a920f3423883770782134448f894a868711c42a486151da21c4c36d8365000e134c1a184b90b8236ea1b2c37712390d862a487da869f000c0074269855209a21a3c5611ba50d0e540847112510cce20c8aa314ae105a16dc567129d0b0e1c18cd684cb133413242b388ce25aa158c54115d90a862a2870c84d70fc437b42698b462c3a12fc53b0c7508fe03a8360820b14ec61a40dd951e39f206ac41d00a2035204bc28d1571018e7ac860a8007025c0318ed10e261b6c0828003061600241ac825f04d208fc0ed8ebb09b633d41b880f506863eac06e42699da21c6430c861d1da21c6c369826904d60d0c7e78b4d1e1909ae8748f8308ea27d47e784311f9109a676887130db627345d781db09b633d41b880f5083a3eac2ce8b8718922e6212fced10e22381447a8ae508ea3e0c541409780c6000c00485c3031214a41778db680c7018c04b85430fb60d3c72940978b5200245b58edb00120d62031c105000600241ac809700c508fe76887190c3218744dd40979da21c6430c8ad30fb61874256406386b23b443888e050e260b44185823f16e6018c3ed8fdf012e241a11fc30b046a0d6476887111c0a1c4c168890708e225c403190e51e3908d62d483591db50626303909b063633ac7ef410580123b4438c8619112e09a430e40db88c6225a04bc21b1e3900f66be8eda8007025c01e80030012041406d8040820b036c1b99079069d036e1f18ed10e26036c83c810512fe076c67a831b1fbe03d4117823f0e79041618683e310b60f8c76887130db62ebc0ed8cf509b603d41b883771f5610745058a090b3a312206dc3e301b625fc83c833281b70f8c2a480db137a23fa06dc54907c60cca001c097001200f4445885d10ea3b4438986db0b5207642b48261000612e42e18a750a52170414687df159a3baa04bc03d00123b44389867d012e062411a90791126036c082836481b73b44389868b0e2a00242e185a101b626dc3be8b251389036e161852901b508d62e085a920f23b6c4838fdf2112049c5b6418994363b4438c861908c6290a04bc03d0012025c0c4800920f23b44389867d058608d41b2810514fe097c54c42358b8600242928ed10e261a2c11a82b101b7068c186812b064e075c6ef82c119e2036c07a81550e4e2fec7738cba846b3b4438c86191542377453f4189801200f404b8ed10e2619f42d490791db6242c493810583ae3f7c10d8234812f3b4438c86191482377450d403d812e00242d0810504d600f47688713031226144bf884712f109ae0048097020a0acc1f1888b0b52041476887130d160a841f1826b11210ace0048097020a3b44389868b05420acc56989d88567002404b81051da21c4c34582a10b5209ac59783cd13bd04161b28ed10e261a2c08283471435041676887130d1616a4082854d04d62cbc54c90b115c5041651c846d0719025e08280090b860bbc04b82b2820b170c08283a50012170c16d81d905de296c69b43a58b860e9474782ef194e0c447398730874b3b44389868b001222041508332871b41e43ed418987c606244cc43739ca61e821b2c9cb136e11b43d0434f8fb62b4c88e434794fe127c56442b3807a))) (q (q (ReplayFast.packedGroup 6 0x36fa145c54f0b7e2f74262838706fe167c4d584c909b1065e0eb828b0bd61bec381867d0d161a9411d8ddf05823ba415581968bcf16f42f0457599ba27fc55745698ab6144a28dcc9b17a6084c64f45138a764102283c5a50e4233942f68185050a1a4485d8add1c9d108e179842289d3181c22a44db8b66156c5e141679146059c47a44ad9ac2364410a8c268503141c1409020842308440bb443588f610d224cc47b1e8a37ea221c0171e9110fe6038d60884b10fc24543fd833e02f21e7c1011bfd0c7e2d0831e875716f42f343938a8e463218fc5ed21e63b6a163c2a71cd108ae262851f0b7a0fdc31780bb05020e5467d4097812e29b210cc1d3000503a614681f70ffe127a04bc097063e0b1c020822b15e6068c30280e91682086459f85a51686438c22a8ab716621c3459d8fdd01ea1aa44d7431f81d20c7c5a04097928a03a45a085610cba086459f85a5135e0b1c5048adb03ae15a404b8b4508de11ac5988b3d16760e0c69c42c781d22d041158af3058e181418fcb4512ea2d0a163c219167e15441158e4915e508ae0748b410ac203a45a0822b062228844d7422b84560bd455b82ad168614ec0748b410cba169416387390d9217e423a831f0df60b4439283a908863e1459d431f81d230045a042c781d22d0437586190536334c10d8e69141108ae75c822b04322cfc2d28f29141215441838b4301d22d0425f865d053616ac29d86f50dd62d1482086a50e720cc42fc8dd109322cf2115c0e90cba086459f821b0456331c1888313156e0ab47348f468457086c0e98285045628242a88cc081d329b40748b3f043326bc0ed89e3168506be1568e6881d303a429d8b4281d306bc28f8b450e8603a42ab8574835f131410c8a090aa21c3c27481af0fee3bb210cc9af035e151c53685a50b8203a42ab828d03ae1f7c5a28d5515e60ab45688b31012e2514184821918763fa4709421988da397c59e41af81d2155c55b81af1412151c4d7828d14da127c37f868e835f2adc0d7851f168a1aac389868b0432074c8588a6c843306bc28f8425168906be2a88ab7098a03a455984e90e1e074c5368b5f168a16f410e8f0481d326bc0d78af3168629b410c828d14120b1c55b80e9178a2cfa074cab7063e2d145368c831b0203a218fc551098a16f467d851f0e362f7428a862f0176192a163caf30a7629b42ad82c7167e35544198b44858f076c87287c4843306bc5798b430a7629b410c855b053215dc5a286fb1aaa1b6c6778b3e84332d0c29d8a6d0432156c14c8577168a1bec2de86db19de2cfc2628ece84332adc0d78af314da07cc13c82a9168614ec2ad8299058e15dc5a283110df61bf436d868b0cde3934677849f0432166c59f8a0903a61c6a163c5b5063e0b1a0d7cb4305220a645a285bd0ab60a4453683270a7615dc37d86f90db638146778db1167e2adc67d851f055a345435e8d9a81a719b426d40b395ae350a056c0ad035610ec30184051ed902b62898393080a02b420f843b0bbe42847198955168e36d2056c0ad0b3a02cc35e829d01a61d6c73440b3881e0e4c0d780ad080e02cc6ff838b07fa06bc1d583ce87fb070412c81e8879f3dfc02043ab872616742cc85950c0606740d08def0bca389c17481e9040a19e21c9c407072a0fd46f790a0816706bc207804f070a0dc4202859d07fa0f3c187825302b2086c08b84ad07560e4c28d81db116e22bc05988aa872721a4432839310e10eae47a88d111ca0eac5ab451b83b61b2c14886cc895b222c449888f0726225a1e7c1850a3612b41e7870b0d990f3e83c83cf09b726a41468a00879f168c1e784db0daa1b9c14691911362268a373c9f90efa27f2366cbf11a4a0e8469444ada0f212b40a7832d0662353c4c08983062219b44bf84811006168c23486cc895b41e434e86db0dce168c26d84d10d6a11a439684ad12fd1cb60ee8f3b13251b9e3368d8f11a1146e83c851b141a2bdc59b8b4914e6053c23485a50e65146e2d1851b09b61b8436a86a50dce2bc44d88af48dcf353c37383308a27165472f90a1080e16742cc83f71a2a3c0428941af815a165428f8e5f035e103c0d58bdd04cf154402041af880e16542cc851f07ee10242ce85e1083e17bc02f8a2a815b02bc05680730b3a16540d78603087617942b78d2d04ce07f20d7c0ab014206ba319c1e503c600ba1f2c2e90b7e0bca02dc05b00de0f94319470b879e1c2c53281d714011c6e28f8ab287a719cc1e946c39bc6107228dc51b12f90e4e25e8e0d0d861b541c9470d88d23b62298c6071e1d111629d84450a611aa627c86a920b91abe3d98008884b36040044243851a0a4443b42118d5e090c386821117fa10945eb470d97e610945ea42438486085c10a8cb68d5f1abc2128cb9197a2f6237bca0f11b11bb6204866a8da71b4c4c0828f13491b4e14889fa8d97231c27688c28d7b02ec77d46b19a9630c41098d6882f334f405b8ee2825305e409491528d5f2ff469246ad894a0e5a278c38309e11a8e5828886884716542114699891601841788b471b7919de2d68f8c8cdb0a4414789868c77216c147886084cb088c132463784b6034c12e434b86960d320eac47903a918d6387802f03ca2f6a313c55103ca0e2470446178c4e3342308c599174e37fa305cc6b214510d621a86d0876f3da41db43d99d5e) (ReplayFast.packedGroup 6 0x21b20bdc8670542087c43988630cee1c6430c82d30c0e21c4231817b10c90b4e10f886305e6219c43986770e321ba466588711a36003c7b783110d9a21ba10fc2a105a621942a7886308760e0c5ee821f07390b4e43382a10a8a16cc301843b05a63a1c43785bd0a3e397a169c8250543219c435847b09f60b4c08385a50a4a21bc262851f159e0a82292c5b308f61492150c2a110c913ee431886b0866219a169cc0910e6041c435875b03a613ec169886489f721cc08385cb0e261a2c27d454183a603d4019800889f718e41c19092893312647e444cd8bde18dc32a421d93d60872157c471055d12ee26687168807131438d43ed8276212a070c53d08050246070809086ff16745024283985a0a0a157c54d18710a7e1668fa6844b151c7bd418983462c9418d8fdf031208bc7ac8225055e0a7a197c54f149109c628f822b1d26154439f41b1861a3f5a0bdc54f1ee505a62b0837e82c70aa46d887011f6639541f6816302d1044e14886e681b7225c2ad80db153212f4089863b14f9044e0bd8113036239e454f41b181b62a64089817b0616170c39d85531ebd036e06d853b02f606c46aa84a9153d06c6089855102f606c47628a9e83632a6c06d817b21ca16aa06dc99904e22a7c52a8f93153606c454c86ab0e22381426285af022605ec18587d70c4e1abc1978a7d1096036c2ad85fb0c660c440718e96865f09c454f8a550d561c6430c846284e306c454c81130aa23b140bd41b182f6041454f817b0c0a1a0c0bd8f31022505ee0bd8a99112e06c4341417b84e22a6c44b8a6313320a4414c8a9f0a3e16f4262855b0fae36546f88ee50d7a05ec2b7428b8eca2a720d8ca63036229544cc82910906225a0d8c8970ab614ec0898a63065e46242bb8cbf153e1bec37c831105a2381418382ad05f6086c64281b105162a42197c32f14c509c61388a9f001e09c454f8ed10e22381438982d102260c1c15688970a761ea2138ca6304e229543098a710e6e1b742b08a8909f62662138c4f314c6044c3eb84bb153229c413887390c32377453e8b8d17220e0c5448611082e0e443a1427194e216c40898307055a225c29d87a904e21bba25dc5610b62298c089854313320a4425d85770df60c1c156889705a21ea2138c6dd192a2a22089c0410226298c18287770ec62a7c3028b1113be266414688970a8215dc37d86db05c22a64787851f14fa44745de82708eef266454d8763153e044c5318b11112e277c0648a5509f21b7437e839282272c444ef836b0082044a3b1c89713be300c4cc40db8b52171c38c86190ec6036c53e47638b52171c3888e05112e2b947ca8a908e772a7c54485ad14fa225c2ad873a8d0729f42ad86828e7715143e885c68d0712f431dc01d14e10a2e3eb84bd097e2a641458a9a8a5f169429741398c76152c0ee828f0476169434182c1026604e439d46838d221a2c2f6869d026e053a31dc1dd0a96169433f86830d02399c35082c1029e04d42f6433fa2de0cfa121c2430c750afe2a181db057d1d7e65285df195d1d6e004843d16151d5e148857c8e8f1704754473386ee15240ed87ad17451cb62b08b7c8933101423283d1137105967e3843b02c911de2ad849886df1694475870d07fe11da1a4c53b11f90b4e2a28ed6820f03f444c834901fa22642d485c70e2238140d788930706153c704810706de1cb4447888d05a6225a396c40508c23eac88d8e6286df03f444c85a90b8e1c44702847515ca225a07ec88d0b660dbc449872d0e66224451d80fd11290dbe44b8543111a16cc2ad84bd036622f423a8b3306dd03f607e85258a4a17ac7434107820e21723a1c6ad0356044c68585df19fd1cce2de851f1cbe2d4c445889101fa11b44468b1109311cb6301843b0e5a22542f3c51f0bcd1cb644685b30eae1cb41bd8ab116161024202863306de21d42a38e868e5b22342d9888b0a8a209474346e78bda1a941988185145906be2e18899112e12f429e83610dce3b44389871105a238142ad81ae8dcf22642d486e710e90ede1838ef686930d2444440e78096039a1a4c3b70e3218641a443b78cee22321a4c0db1115041e2e18b8d10ea0a34444854f07060d2408383b68e1b380c47e45fd80963d2a275c5fd09d51c2e62f8c6104262f222e2c2ad1a8113de25f853f0b8a13da263c4c709dd1bfe106902f22191aa6238854d0d7518d646a8a4510b10c86190910c85b70b6c354438786f635da0a3c553070d03ae769919301d50316567838302760952061c0c3018a33f200cc54f21120c6c09380191f1e2ea200cc0190f8218d42628526808b0114071814702051b9e44b8d8910b91b362e08b76835f3c442998311043606ba365c5a5192119e62ac8291187d19be1898cc681a70a740f4867901a61b2c36683e30cde0a3c146898e8d9b19e406985430d961b340f4829d05e6348c14883cd13a91b361e689768d970b6c06941d9932a07644ed46a99102224c0eb886c81a7034c14e82f30a52361233cc29d03d22564351866f85e6348a226caaf089a19b66cd8c33042e353232ec5f30bde264422c44f59aca37c427a8dd686a72ab427c8b1e84ef216c61d886082f7029c13b8b7082bf05ec245412d81b204b41a9815e8993230442440e78206039c20b421d8992087226cc5a31fa10e1e0478bac8517147c145437f80c2)) (q (ReplayFast.packedGroup 6 0x16f472185e084ff110c1828d0706fe2a8c72841d986f639f420f83831cf207a400a82db01663cfc077c3291a89017602e8276812f09e484c405d820e076404b805d03b639f420f837101de38fa0ecc1d90c0a16f42f0851f11b5025e02e81d90c0a16f42f0851f0e0a03d408380971cf609fc5fa889f11b60aa415f83a31a8509fe0ec86050b7a1784083851f03b6236a107c10703b623420fbc4e30a4507660838e7b113e076482e868f0dd2237427c88de83b3237473d889f03ee03d40ec83971d2a428a0ecce7b031a025c13e843e823b139c0f4405d80ba181408e85e10b7a237208ec11d037b01ec0d8402180420764545402183b600820d8c6051bb5047604b805d1cf6237428f8107113e232c39988da80bb13cc04b80e900ba148a074c1bd1d2a357202ec05d0c0a1544711405d80ba39ec44f80e910f501760d886050bc2165c73d8a5103ee13cc2b0805d062239344018819041e04746b58efd147e2a446b441b1831a39ec27981b104fb083c0e4827f1c9906c673d8a5103ee13cc2918097036213845ff41bb9b960e8c614418d9902063474a81b7837600520d7c27d07250636302862082a3151c36540e1894a0e52021c3e51cbd00860eb8a26800f0084003853b0fb5001e0038043004210c42028fc915620dc400a8aa5178d010e0038431031a0eba003c04301c20ebc0038371179606bc1f18e8e800f10c41d780e1002a10dc1b0876b08420dec26785eb0b86001c46e8c250e8d038621884b1075e010c45285c302760f3c6f5838302a22ac44e981bf0c0e108c0074043808611a46b84043886212c41d7804300f6003a021c3af008612642d485c70e260b4436d85eb11d20bac1388e8e808712642d488e92016171c38986db0b4210c438880e10db63aec02182d104e2041c3b688cd05560f040db449989620ebc24c85a90b8e1c6430c876b08620f3c25f841715460e0427384e5078e3be4387849d1d1d12fe3b58431079e101c20486331d1e062424ecdfd115d1266461843716f50ebe4a083af11d211ac42b43af88620ebc7e48499093a10dc5c5895f070611c45ae449d9186252c1c18f22893310c41d78fc906e239f407a85eb0b523b4438986db09a616343d28896875f10c42ad83af01b9125e14888b2889b218c14689f6888f2abc13b4435976a304a216cbe704221bda1f5c84510ee063c43f43c581ea0fb21adc46f08690b8675d8896858f16c474385eb0939039e1c1804701ce2c2a0a8c54f0706107c1f081511e1d09c6170827680770a4401d423b8a7619e2077c8d708d6213200ac8c701de22742ad8277002a21e41c986fb0d16127c08340ef8ab609dc00a8879051a14ec1f583930df61b6c33e868b05a20b8446180ef118a147c6aa88a9053a2ee46d5810703ae377c0cb823b0b1a0f12077c01510f209dc1c987030d4a1bec168867d07d60a6c10d80c9055a22a4681831105f6041c18485a510921dbc6d54015802a03bc2a890a507d508f6138840281df041c1f58277118633bc370869101922e8c44e401584ee22a400a88c30ab60d6a00ac307002a0fac28f88c5115214ec13b82910ab215dc37d82d10e4a0ea408380ef03a61c0c3528d4f097e14cc10d85511f86374412d85db0bb21324223869881df156425f853b115209dc14885770df60b44299821b0d1632fc15d8311058d005613b88a9052214ec1f58015118a12fc2ac85770df61bf436d868b05a21b7429984f9043622742df810719de32fc461831101de074c16382ba81df154455985750b322ec4226401584ee22a40778557085a22a4077855707d615443878403098a2f7408381d307d616f43b082f5113a0ab400a8c8c81df0fac2de827705221d842ad84970a2a336c24c88c30aa21c3c2018bdd09d6074c083835d005e0bd4077889d055a42a4183823d1d56361a24cc55b06b609da24bc55b04ee1314216c8c306b70d6c0ed810687d7250446443cf961600221e6c29105310e960918498863b15242368d208127081c317809285a7013463581032266137418e418d831a3f2213bc17b10da21c425e855b04ee219400e886284ef21c413a821f02f621b413b843b05a60fac20281651f922eac23242d384ea09dc301817b1cfe21b213bc871043e05ec436886b08de210c265814705b509d613b843110e6172c38986db043e17ac083817b10da218c1e682db10e209d44328553074909de439821f0bd605ec436827710de436c00382db06e2087c7e4886907d611a45e5886484ef21cc10f85eb020e05ec436887106c20f340e982db0b52402c1b8821f0e9e3f2420b841f07d609941e741638d6a1cd434e86bb0d2a0c4c88a832d0526058a10fc17b10da087c432886306ee0b2c438421f84ee087c439817b0c0221b213bc21f1996218a10fc21f10d6180c6ad810702f621b442d82db0a96347210fc21f10c2041c0bd886d04ee210c169813910b50b4e10f849704ee316c421886102f621b42d18543186e4094188885f055a39a4438821b054312f42b4427782f621b42a1821f10c2041c0bd886d0b461aec36487231cce1a0418482770a5e141c42f8311085a42a4434811710e2156c2c3427790c2041c0bd886d0b46216c16d82771bf243e415d421f843e21cc083817b10da168c150885b0a9617b434880c92166217a150c21f1cf221ca10fc17b1d9a) (ReplayFast.packedGroup 6 0x3b540ac8221004e3d8c626823f003e0c942fb8c44803f443c8508da8800b07246ed81210256026c002806900da007c17c825918d2318c69e810d0bba314c61e819318cd007e00f811f024207241878ddb0a222f2c74e808b009a13320fbc51107b907260e4812103f601bc034848b065231f20e4c1fb02420c3c0fe815703f607240fb41fda1420ee20fdc12102460c3c0ab8f8102ea0fea090c121011e07ec40e81ff0902204a0fdc06f03f620143b4880c824307f41038089011e019c206812106da11d40b3840b221e08343f481d90fe10836037806d041a20343f085b50626311a106c74503b21acc65487e4840f07f4044808f00de01b43f68f51081a0db441a83b50ab63e7488786eb0fc61ce46d841fd824607f20ffc06b101220d4229881c83fb023c03581fd101220d440e855b08d211cc40941fd811e07260e481fb80de01a46e381d90d661afc33441f780de01b43f688351f3a1bac39c917b0fc6048c2df82ad07750726037880d0ed2048c402419d80d601bc03681c9061e37440fd8247033a337c21d81f6833b0c3c6e882470c06389c0ce918f03fa050c0ff419d861e3744123819d08ba07fe035806d19c106761878dd103fa06741718fc683fb180c25a41fb8c06389c0fe83c3024607ec63241fd80d201bc63d830f03fa055c0d0822100ee37ba0fec6031c4e048c0fdd18f1bdd07260dd81c883ef050c51641c983920f241848dd0839310ec1848dd10c1a3744301806900da07240fb8f0f0bce0e943bd81fb0fd220341128f9f053507ee03684690ff2204441483910b6e156427b41f783ee1fbc40a806b00de01a40368225074a19ec41186bf0ea107de301806b00de01a403684cf0c9e39fc33d8eb30d7e07dc4008751100907de034806d0c9e19fc36a84690ff209843d341c983ee1eec73f87b51d6607220fbcf0f0f6a0e940e4c4690f7106ee0dd81c903db10ec02541c98376292442081c90f2a06ec30385f30fba1834238880f1c1e3c3c3e181ed1075072642081c9062201bc036831b0fce16d462341ed80d201b47d78f9f0c9d07263ee81bb00da072461787af1076076c2768840839306ec11782850346181c035806f00d201b43e187af03ae08cc343867b0b1e0a9c35f8819105e3a6422b41bb83761dd40e4882f00d601bc3a58479108201bc3b241c98ee2119c30690a4837707243ba83050c0a17d430683c908de11b43b38e790a2206ea0e7c46f08da1e2a0e4c84103921e54186883700822c943f385b5024601ac037806900da156c0ec8c47101e0c4404781cf05fe009c62641d980de01a40368dc71f2e3e720e4c7dd106e11bc2d2806f00da1f6442041bb8a9e187a0d9c0131c2d06c61ae9132831b06cc2ad8585117905de1608e1c82cf00bc74f8ae882971e1422c40cb818e032c60740efa23207b206ec955002902ce017904d0205024e00f804080bb1e443b98b8d0795012e0258fc90126122c00a8bdf065206ea025c0dd0c0a06c402584e11c45012e73d805d0c0a012c0bb827901de03741868a7709362fdc711855504a602240a58b3480bb063407780dd1cf6017418680eb009609dc30281d90bce02cc1a282111c460d7479f85391d6207240b38d44816703740ec804b0c0a179c53b8c25147a06340d885d501de0c340fb859d154609441ae80b31cf6017402581d90c0a03742f38eb3213609dc29c8167841a059a0fbcf5d06c63a9c0ad41d9836203743028d331c4506c673d827701de18142f085bd00c203a417881d881df0374186860501de06c420b84e70be906c607780dd0c0a16542f084e31c4503be06e860503d203bc20f8aa71c46092c7e480930392122c0d841c981260ca20d8c277034b30a46b182151b2503be1b9804b009e0e2a06ec0dd009603bc02781a509ca3cf20d2c0dd01de181470d841908861c1437884e71d8903be30580dd0c0a00540778705083d03be2f381f681bb069406e8093009609dc02e860501de0ca420f8c6b039206c42f3801503ef0e5c1ce41b1820e076c19481b107fe23920e4cd491a762fe40dec3a3002906c608385a5041e076c4728e2111e903be73d8605009603bc0bb81a501ba024c13b83291a8a30a41098d6282ef128c76e85e7093503be0c6804b0c0a39ec077827902ee06c42f3849b040e029c7b08253037906c673d827d031905de0d885bd0a1a1782077c1a501ba024c077827702ee024c02e86051cf6072406d81db12a6084474a85e711d907262198014834b024c0d28405091506960b2804b082e26e4049848a82cb116c118409380f6024c0b28fa304fe116c5f5841881273e8c03d818d00ba39ec4a982770c0a0aac19b834506823f5c04985e71f863d0c0d282110b9a07ec0fb81fe834b07240fe40939cf6012c0c682ab06823f5c13f807b0c0a0ccc2ca8599080e10142f08f3f0aaa06941a285231dfa125428e80bb04f2024a155c605096d09fe3028e5c841b041c0ed848111c9076666e84a30cd9059e08381db02cd06c610680bb0735012e73c81d90362012c0dec2db016702cc00a404b837a012c3028e351f4612dc1fa8f3f034a192c28b41d9961606c60f4854f2149012e0d881d9088609fc161804b161509fe0d881d90e0a181413f8f3105b509fe00a8443055639e413f42aba09e101415542bf9c6a0f6a155c605082e0e1c07280b31d2a)))) (q (q (q (ReplayFast.packedGroup 6 0x2354236853f020e0dbc4704045804e23f40838ee1008a23dc0348f3720fa0b2c627806b110d01a602288f7004e23f40a38040808b009c7be88fd0a76009c47981070b4a216479b8047170617b407a86fb0d220b0460081d31b0223ea013c06d004e01b446a806f10b211c408388fd0a7e011445c86070b4a1aec36a808b06163f0c03488f6811723f42ad806d11aa01bc42c8471020e14fc2d2808b022e23842d98d2f1dfd022e037806d0c6a221c46a885908e2041c2d288fd0a7e17b432f8fbb0d6e04fc07a8405083a0dc4157406f91fa01b446a853f00de1014091846508c20ea423a818c80df009c036c06f008a22e4274806c80df011445c806d00de000447b406f8c0e389a036c0451172181c6ad88fd008a22e4182853111ee01b408388870d460b0434786df04e101b647e80f5008e23dc25e853d11c2011445c86071ab61a8c26a86d91c0a3b842d984db16b217e422088ea80d70ea41b88f2e808b041c03688f700de0114443813900022162022c06d11ee23f402288eb00d611ac0a3885880d701b403588f680db0114475810700da01bc5c6885908d623f429d83c51cde1624153858d0b4a1b2437586b50e6a32144958fd480df23f429d8045020e16940f586b50df61d5c13a406d910e23f402288eb11c23b8472c84da80d7041c7088872808b3b8447e804511ee23842d9806b0dde1cdc3e484410bf101ae47b81070daa01a66778872808b3ddc02288e10b6623f47708483114e24dc6634045864e01a4035880700d201ac2a883070bea10141c18ab1008e41cc25380451f0101ae034830710b20d2408383270b4a2354046847111fa381437185ed22f61a9445382ad0f5223ec2e0821f05e63b1c18882fc80d301ac3728887051e01a41958313114e0ab42028fc511c2005447d8f6f11f901ae443828f020e21641a4806906560c4c45382ad0622053c2d2867d0d6a11c409b840511aa08947e288e10706086c47d8bb300c21ab400a8fab221a0e440228c7880d31a8430c8ee119a5019e5c1857a804f238447e88d511d61c34682828a803f032c0618c58803317cc1eb81c2800b022c3898121000a0064193800f00ce026c41c8ed10e2619f434582ad003e009c3de88971722205c3088fc505721ff41a3877a803f007c3bd80050136203400c85a90ac215146c582910f55007e002809b107200244068019064e003c7688713055a19f438a85a100ce170426280270a8a1ef40f281e313561df44144019800a00642e385a90009006600f80190e2604d40028105107201b438981350e2601a4617806e80d3196403580690bd6151409e8793027e03d41f6880c80df1c4c3538715000a16840378069106a371c09e8dad0f2504f65c6880c826b0b44314406d8e260b44037806d1f3a001408287130d1619f4034806d0fca20e43de8547112e41742a082388033007c38980190243150c1688faf000a225c56987aa8033026c3898121060a04d431f87bd0032123c41a40198d821a9c00285c300ce01ac03780691b8e1d2c4068019105104d6389867d00d201b42a38237051a1eaa090c83901370014037806d0f963b4200fc06f00da026c38982d1003d04363088fc4813700142e385ad0fd5022e7688005800a048200fcf9d0fe10016002801f0ea50016002874d0136022c083409b83ae041a045c5a5051e01a403682250d021a84198867f1cce0b0409a808a800b00140dd8787003e1e0c037806900da089433d86e302b1007e08687750efe180c09e801f00d601bc036819d0de61b1c0e48193039e11ac04d41cf803e01bc03688230f2e11c46ad8804833b007c037806d033a3e740e4c06b00de20a43a88816833b01bc03686bf03263e7400f8829107211ac26c41938efe180c0b3c5511ef104f6002806f00da04f436286eb02b33e743c9413d803e00143c7806b00de1d443c6410d800a04f43c98005003e04343c7413d88de007c035806f024204f432b865f0d7e1d2c3e985a50bda14ec414412183761d72086c06f0ed102362388e38803f1dfc0028307011a043400f81210f26203441a84710c1a3742090c00500de01b429d8f9d0ab61bcc16886b90df61d9c09087bf0f010486037806908e23e2a00fc1cf024214ec0ec801f0f1504863c9880d027a3d943a2401f80de01b409e865b0cbe1bac00f410d811a0c1c0dd87f10fd206ec29f877f00de156c0ec87ed0c063f0c3f5843b0fde16cc25784bd0af10236183877f000a06ec037806d0aa6374404687ed0f0e1fc4237853b1f3a1bac7dd87c6811b1014086808d0efe0c1c2a98dd1056a049c3228d5e811b04343bf8d5b060e154c6e881bb00ce01bc0368121011a059c5d4845d05f22a541ef8d7902b215843bd412186fa1482086c77f000a0c1c2a98dd108be04840c9810d0f2620d40c7846f027a197c36b84a08327406c22f83b300ce064a090d01b08be0ecc03381210327169c2d8877b02b3023474f89b28243117c3bf83070aa63744086883508f6205a086c3b300de01b4623831117520236046855322ad026e29d8582800b00143bf408b80d201b4045400583760674002408b8a8e18b2002c0050081009e034806d044a1fc200fc5370b0217b2002c1fb024207240fb801f091a001200fc1f701720ef41af8bca800b04840fd81c9061e07dc288806b00d201b40028c431896) (ReplayFast.packedGroup 6 0x1a8434d85390a8611f423f8059036a074c34a8e05059236c409e85650ae605f400580bf0426033403c80fd060e096c12e8221054503f65188a2b146503c601e8a61132e2a44176409f909e023401e8a53155a08d456c899f0b4a3a0434e837915bd026e01e8c1b109e02340078ba515c22c845cd896f0a76063c812408d909e00f408580fd029e16940468b21127a27f404d8311163e169401e853b0ab63a442d98b0c81370ab401e8e6901e22c7c10d82a11635023608580fd055a00f40468a2f025e2e5404f8e691732086c67686f5013634d44e1409f811a04bc5ca814f06222e642a1881b0b4a156c0b681d50e4215fc6728e910e6a062c0c382890b6617fc1f3809e82db156c5bc85b3198e0a441a7412f821603f40468a2f103e2e6c0a785a5055a03c41888b990a76156c0978b97026f05a4086412f8b6228841a78e90811b053c2d2810b01fa00f4156846f031e05b40cb81ad06220c5c18a90a71cd2045c10d80f110562e9429d855b06f24104097808d0e6a161426084c301f203dc1498563026d03c61568e690446429c6b98551185a0c1c2df85c505be0a7c5158fc517ba03c464641ad831e0cb461b869b0a76381485c4197831e11bc0cb83310d3a0de451a4197807a01b20b6c46f02da28c4708898282db063c23785a5055a05b42a184d90e421b8c1888e69043633b4474416d88de16945cf83790d3a3a044e2414f807a298406d818f124a225c29d855b029e1ad434e8d4f132d053e06d803d091643ac5db8bbf1c5e06b42b740fd829e03f454b414f8a8e00f42d2816d029e24f42b382b308de04e45ca854f07062f745cb81c3032e0d3a0b6cb2100ce2e6a0a7c5470b4a1ad434e803d0136053c457410b9da21c54389803d0b861684304810b02da07840f581fb127a0d0c09c869283f71a146ab8a3083c300f42e18ed10e26182408585a103c207de3428379173d07866ad82b282db248c4b183e302da356c48a410b807a170c3048167021507561bc8b988217042c517891506b6288a085ced10e32186401e810b1bfa24ea085c10b1da21c4c2d085471705042e2678ed10e32186458c8547038607da01ec03d03aa042c76887130e220b4470281e103f607f45178547055a0c146368b27173107f60fe82070c0e07ec01e81d502163b443888e050e260b4415683051fbe38a45248f0f043614e467687a9173907f60fe81fb007a07540858ed10e261a2c05181d305760a9c1828fdf025307042e68128840f081c0fd81d502163b4438a8c1b146a259c3548b66840f0cbc0fe81fb03aa042c0ffca3507c62e7a0fec89703aa042c0fd89dd1806265a0fdc1fb0c0e356c01e81fb1fbe075408580a3048a421a0fdc1e112c2075460d803d02163b4438a8cc316c2154c18587191fbe2e6410d85ab1d9607de5cb80cb172907ce0ed856a83d727741ac8a9283c307540858ed10e26306c0f08b8306b614ec5bf41e183aa042c76887111c0a256c5c2896683b3384447241d5819200f2085c10b03b200f418d8ba50a760ab4734821b1836156c289883f0b0a2e8461781d483b30dd4799896e821728dc54b81d906ea27240eb81e111f6149c14a8561174206bc07a810a83c338a401e41d9939228dc60d803d0a6a38a447d41d592de14ac77f403d83aa01140f581d9007a16a40fb813b07da0e0c6178b910c2203d420b8431206614ec0f981e115bd07de05181d31db6151453d8b5f158907ae0ec803d03d61854019892c83d70fb461780f5124a078411a41d9807a07640f5803303e7248c06d835b150d07ae2d4892f15b227b42a38ebe83b300f40ea8c1b03b227b41978547125a1ad437d861d15bd076601e81d5183600cc19786151c2a225a01ec03d11c90756025843b11ae041c471847b109e2284237827703aa239c0a88e1110fa08f447241d5809610c416341cf8a860a442b5907683930e0411541c38ac24532002c5a508920012062c5270189020e13b914b1b0500e601c8161010506ee2e180cb0a4d06762a2831e8327170c34b418d83aa25720bec16b0269058e7028b848087010c2f44085883a1a340424033855216bc5af81d30012302c01941318702131a060c1310eaa2f0406083a110c5032e26285c1055a167c0658c2d02d21842065c5c102c6170c17980cb1b6d048602082b28197170c065812082c7058c2e4416983c609920b1c2ad06360c1419f41598a8e074c18f8189027f24146018f4c800b00140b1413d800a391202ac00500a9027e002809e826f00143184135800a3ab2090c5c1098a0ab40be40cb8b821724156850d0a520a740658135026e048209ac529026a140435741378b8217241214121a096048209ac5c10b920a744ac8d828243173402f8bce8197048453c8a130a8e17042e48863053a11340eb8d230196147c57e8487197e361c18882810ae104862e085c9024217042e48863089a17042e48ed105321c6438e86710d4a04d41888ec715f504d62e0857103e612ac508412194ba275c1478299112d032e14e844d1b09030e1c28dfe813722bc0c788e2811b2e6c2008b2081172b4c4e3406da32245fc4fe406b801237ac1aa86ae80cf151c0c7806680d341ac0b4906b07aa23e2022c02700d2101402283a91f0a119421e90e902c9011601388f3008a235408385a500d21c1c1b8852c80d323f401388f3008a)) (q (ReplayFast.packedGroup 6 0x1a32005c0270006170c177800b1b6e003c2718a488017011c01f85c305de00ec0058f86808f170c177800f0076009c00180150c4e078c6178db709ca149c4aa804700ae167421e841a80af14243768e42808f078c0d98f350c22390a01fc03b004e000c2e1800f008e039c22186f1185e10f201ec43d03e2433a01dc0030b86003c01d8c2f000e0bbc7c3403b820e00ec013800f03a6170c60280f504f610f418681a31e121cf44b48ef3012900ee001854f001e3be47be4027800600246c0862509e1002e2d080150872015c43f88cf0b522e3c3544005a2323c7a001c00f020a00545e38005057a009c08285cb0e2600042d089d110a6041c0018027000a04142e587130e2a00f433280f5000216843be88d11232274400a830d01d60e3433280f5061a068c0aa811700020c9c03d803b16ca002c67b403d8c0e04142d08e4b0d6a24cc18681a304be2baa013c105020e009c796803d0cca228a01ec40501ea10642e18027087900ee77c81a30031009e0828015178e000c0838365080a0ec418286070b52170c01380f508323eac80c8f8508ea3c9c398831122d5009e08286650f4a3dd44f88aeb0b1a0ac2005cfad0cca00fc06b80fb1d4a1924330858b16b60272001c003000b04142e18f2d0a5210f40c94003800a3ccc0d186070616041c76887130d16000c12f80f5020a002c57540039e66068c303830b02b6093c001400b843202d2002c607020e356c08280a303a62d7c5758cd5117e0c7a000c001115e002c02580050076238c2368431004d00ee0f6800a800b002c025843b001618140028ddb119900ce1cb8e951829009e47188d708ee23a2000c001020d00760ed81ce800300740058005004e133c0008172804f23a400e887d004e1644450401d91d20014114801d119a2e340a388e4803b21f400288e911ae14fc2d2800b0ab6186c471801d192e239200ec8e90ab612f400e8014804f009c43e800b11ca00cc64b80048067009c019887d000a2e3401d8b610a8a207c00585bf13860a442be87030d4a3b1c18882ad2152024c08f86110a1e167a01dc005171a0054466854508da169438488d680672e54019803b0a762e7a01dc5a50e4638145cf8b8516f500ce5ca85eb16f62e7c2ad8e5b1709009e01382290079009e00588e5004e147c2a3828f000a05ec47381d70ac2070c1b581af0df6061407a867d06121142013c00b064e010a005c0270016001476887190c3200cc0368b8d00ba2c7c5b3803b138d017629d805c80db002c76887190c32372444b800b1da21c4c2d081f7001617ac036808b173d01b62f5805d8952002a019c02701a600cc005806d00ba0a62036c00b004e003c768871d0d4a1c4c33e8005163e28d47b38df906120ab47f4405d804e01b2019c00b00660012013c00b004e017403e898307c6265a03ec00b004e001403e89c680bb002c01385a9000a005402e807d112e076c595837106ee2f2c5b3407d9da21c4c36d8ebb028e086202eced10e261b6c26784d11d7607fc170403383a601aa013c0270066001402e8041001601f4002405d804e002c76887130d1600cc002830d007a181c0d18ef904be153c4e38a350012127c0ac8ade807b010400240338aa2001477c800b1da21c6430c8005171a00cc6e48b668067002c76887190c3200cc2318b988067002c76887190c3211b42318f0d000e1b42013c00b000a0c3401386070346097c5cf4027800a010400585a90b8e1c6438886191c0a002c2d48005173e118c14c8fd516c60a1418883ac8017009c5b4800b174200541bb85cf1749002e0198005174a15440058ef91736017430e86f91c0a2e145c0400b96422e942ad803d15c216d4005866e807b00f401980050aa220c47bc8627050606540988208807b00cc0028ba50ab62c8402e8a97061e20c40e981e305ea27245708291055a461408688fa806728dc0028ba50ab600f4019807916420a3c66385b3170100ce01e8ba515c216d47ea87350d1600cc51b403d800a0104188803d1e3201e60c48040807b0c448b4800506120ab417d8263146e2c841478ba50ab6009c5f4803d230a23ea01ec5c105e60b72013c02717420e0c0028027174220c412a80271742153c27781d3174a156c0028b8d146e151c0208ef916421f5414785bb19a500ce3078a96804f0014013808f0001009e01385ef175a2e92013c0051cfe11545d04005800a14ec4744005807a041c45780050066009c03c85a504ee10ec089407980f223940028033004e213c238843b01ce233203cc03d115e00cc0028027099e180c427810704ee076409c8f6b08e2356c46640338066019e76887130b86041c0f982748067041c42785a911ca00cc033813b07060fb45c8861101ea2ac421885cb0e261e9416888e90b1a156c22240678146074c4668471033900ce01e88af10fa151c14780331142032c39688e680b305fc257400b85222722002c08d0136027c00289c301b600f458c800b172a26fc715400b807a2c6406d800b2162127c0e98a2f08062e6411d8b96801700f458c868b0d3a26fc7634005909e11bc04f809b011a00f407885a5000a269c7088151163627f40058b1d06a62c7c1bc86e4801700f420181d3161a42c458f81630d11001615485a50b6a11bc01e818f0626345c0338dd9223e0014546871f0e5e046c07c80f70d3e) (ReplayFast.packedGroup 6 0x41621280d181aa37b2044c003009628f4207810b0bae003c08981050bc6155404480bb213e111a044c0030096103c08585d7001e043408981050bc60c3420a905b0c96310413780890a06094c11080d0821b000c025810b0bae103c08285e30416044c086811b09ce045a08dc003021a012c08585d7081e04142f1820b0226003c08bcaab04ed044e001810b009610541868345003104360828c2a821736dc082c003004e34ca00cc15b00323ad2081c68d09c20e5c06e40fd860e0c241f540d589020352077c1410355035623c88d881a7000c025829d04ee000c02581ab0859028e6ea8de700da30a2045c0030bc216f401d40859c6a01e203bc0090282067c045806700a201da041c4251b69014605b8e74804f147c02585df03da181402880a301ba143404280dd1c6a03241868e23011a416c0138083049a090412580d4811b10440a0809f0119032672380e08147012c28f85df014639e401340a38096147c0f685df081e126c0778c13177634c413b8107042e076c1078d2b11d90146025851f0bbe0144185802680a3012c028840f0192177c30285bd069a0d447eb80fd0cba092c6ac843504ed0146064804b0bbe181406e8e3502060c2c707834d00a210440518e43020a31ac17b8f3f01a5041618582f702ad014602586050bbe0324081830b00a2028c0ad40518c0a012c2ef85bd0192037428684ff02060c2c6d2841d01c23f5c051859d015e092c120805103a1040e32e8f7281a7027c06940c98a3e012c2ef86050142029c05280a90192105406e8e3501c20c3471180d10296028c1ed85548193012c30281ed0bbe032418280a9014a029c050834b01a20d32064c0a90096177c0f685bd1b3e032406e8e351a2a0e541b3808d05ee027a064c605060a012c2ef80c90e5607b42de8d9f017e02a4218840f0c9603f46ac8da70ebe36d466283e902d610a406b8277026a07d444f40fd85b2142a079c307005d017e0368d08805f0df41c28e790aa616f42fa889b0bb6176402f841901e600bc0728e43036d03ce01481cd1c6e09bc73b909480bf154c2fa85d90bb639e444d83850b7a167420480c300be03cc2a9889b018603f405d864b036d03f60e084090b3a16f41df8f1480bf226c02f81c704063a8a07cc48111b9034e06980668003011400040f782de297a078cce71bda112c6f240e980da304a071cd111a1a112c66c40db86fa122413740d3a13a0002068c19b07f903361238aa881970c2418082ff03023f8204fc09f1b5d03160718a5e816b15844b940a386a217d4068824d0cb9027e6da844b19c502762de90af19f61314620821d0bde386c2cf409b85b6326408390d911e1021e0048418808707b4021407b82ea3d5203cc009011900561cf801480db0e8400a406b87220052000c4610001019e232800080bb049400040458246000201ec16900f5001e26285c1000d00ee0748014804f07a416d8d30801f38dc077400b9f060002001c003008900262028000800f0ab42cf400380ce002c0658067001201ac003830d0016000c2e18fdf211219cc02081c1023e1844287803c8013002c00380670b8600247ef9089024e028c827911b03823bbc017855101390026000800b000e000c03385c3001e11ac7ef83050ce6009c1118611191e0022013c00b000e019c1568fdf060a422418d824922de35cc172859302521aba007ced10e223814001818d1b3a2b944b94009855a3b443888e050e32186438982d118920adc46e83b71bba2d72003c5c30006019c30481670012001c75e400980061f6c003803b0241001e007809f00cd000e2d48003000e01740138ebd00123b6a013c067004e027c007405d8006019c0518067004e003c0dd911b04ee001c01381e7037e0a742b683e5085d009e01385eb1da21c6430c8277016a019c0018007004e017448d8471065e287a02ec067000e25d444180cb0015009e15e87da801304fc50b400780ce1544843806704ee000c062800903a6003c6168ed10e261a2c2d4805d112e0b0407a80071db63d347d5833d004d001e2a288d28007019c13b809b00f2154418780031136000c007806d00ba001c043405d9da21c6430c83cd12ea118c02e8b06810f003c76887190c3246545848ddd00ba2cb2036c00903ca078c0e98ed10e261a2c036817680f3026c75e8ed10e22381438c86190b5209dc0668079079a0a647ea8463010e27e203ccebd1da21c6430c82770eae280c03c800a819b3b4438c8619016b0a342be409b8136019a01dc067080a02d47d2800b019a00ec2fe80a2819b0e0c2e1852d018b002c617809e816b019c2e180b5018a002c61780cb05e6149c6db40c580ce002405a8551209e170c00580cb0a4e1cfc319833d0a5902d60338009223609dc2e1800b0ada3bbc0f385c11fbe06fc293829d05e610ba033c067128223d2051c5c306ae028a04fc54f0b860e0c00a80cb07b2149c1798da2813b149c39f409b801600ee2e1803a80db03d403640959f560002049c6c30b3d023e8218c1e811b117c000408b9f020002042c01509be2552037c04f1e79000e6178189000607b4037407d80523b0a03dc551060e0ab40f182231fa63f7c100406d8c221544042909a80bb30b4156813680af0e7400a404786c644ca01fc5510a3e100c5ee870f1dda072201dc0cb0189009e0f286330206))) (q (q (ReplayFast.packedGroup 6 0x2d4209803709ba032a00ac00d006a00541cb836906ce032c01b4015801a016c00a84151b99008601c80350116008413b408b801a027c019808b01c2015c08b8523009a34cc26e80bd029a29ba010c09f001a023c08e80b501f602440708037025e104c7a0812b055a142c1728047067208440018020825f015c20b83f50b3a3452095c4e514d104a601980568247153c29140fd801a02c40278c2b1bd201b40de8dd71b9a3d04068806081e700346a3805b1a85008609180211a4d009e01380fc8137009c04d400381e6000a01fc03f0005010e0218002824f009c45a4125804e095a091c0270da5048601386ce8167009c059411d8bce000a08dc027092d046601383ea815b000c01380ac822f009c1f24115804e1af2089c0271dc9044601386f6821b009c6e1410b804e23c2084c0271931040e611800281f737bc00140f9804e199a077c0271e2d03b60138c5a81d3397c00140e1945a000a00dc0270035037e01381b881bb009c85040d9804e0c6206bc02721e10336013904c8197443c00140c998ee000a063cf89000502fe5ee8002817b374400140bba10a000a05ac5e1000502c62ed8002813f180c001409d8baa000a04ac5d10005023e2de80028113009c0d34085804e06aa041c0271155020601388b080ff147c0014065804e0a7202dc5df0005013e2ee8002806f009c1744035800632cc3af8035195a01b45e84035806a3a540018027196600d45e8800d0bb6177c2868c9d010e192c7a086bd196212bc6508215090211e44e04035800632cc3af8cab037a2f42017c027115900662f983e08023009c077400d801a36cc0088c13003200346d981bd1d2a368200cc003001a36cc2de8e310756179413b80850be2304c0de806d1b42369c1ae850d1ab210d4027802f071500460748da6801f0f5c03f400d8006022421d80830006009c007809d1b4e10ec0448ca5086236dc2ec85d3182600d400890a103561b3c095803700d623bc00c8ce301b203ec31e86430ca2188c00681191989003601381ab02a61b3c850800c806f009c0d5815302561b3c8508ca5006a236400c8ce301b203ec31e86430c8e188c06f8cc5001b05c40768a29001a360c18783f3006e34c200cc12b030a2eec393814317c205146628c73017e17d406b853901f602c4320846d0c560202008c003004e003c04e8da708763404008812b0dee01ac45a401180063404044800f013a369c21d80110032333c0424019800610ec007809d1b4e340400880891826023c0638ca5006a36dc2ec8727029233142fa810301ae058400c833b01f6360c6d786410c86016c331862303220a1c032408f9a02329463981330a06004601386f700d62152007cdb70006009c04a840f0b7a10ec0448431020e147c13b8085001e304c0478d31086a085c0ed8d591b0622cc4768ee502f21af41398011017a32244294095800610ec0448083812a035404140899b6e000c13b80890ba6104404e851f0a1a29a449f409d800638d421d8f431cc236d2044c41501b9021601382431c7501de01680699d3e088c734406398fe01e2030cf410109012e01382e907ca110c20a838305a63bb401d40398876000a005c02700120114005806700a2032c1f88f25019900ae0138eb702ea3d4a013c0030096009c173806100c608f4015830b0c0a383c51e81110bae103c0078ec50bbe08a420a832700d2427c03b8447049a00e203bc0030096009c2ef80610bae01dc0f68e4701921d6201cc27717de1c2c28d803919a101a6001804b004e0b9c0308063047a00ac18585d7081e003c2ef807703da0a5c0d48089088d018e00180610056012c01385df0bae0b9c0f68277081e018c71a864b1e8201e405780bb01aa038484f86b080c7000c04e809e80c3000c031830b009600ac01385df0bae0b9c20786051c1e082c7e1806f088e000c025802705ce018c18586050bbe00ac7078fc30bae01bc030840f04163b1420a8077068a093468982770a361c2c66e81330ab602d2031c003009600ac01390a5023a0c142ef85d7081e03e419a806907020e24227806281f3000c0158027214a0474173827d0006009c02585df088d03ae0e6822681c3173471b81ee813f07a4034c2db1a8d009e001802b00d2009c69990a480d301a4001402b800603ac04a80e1004e012c2ef807703da109406e8e3507320e5c05c802b14be027a075c00300960384013807718d60e5c2ef80dc81c301dc0468e3501c20fd403c80b901d603c4062841c81d7000c0f680770172002408a842501e238d406a810a811b373400acdd7002a30aa03bc00300ee012c186808d0bc603ac09581ed064e36646688c2b162a1984329811919ce025e08280448113000c30281cb17ed01de001810d011a178c19b8c210096175c04480f900ee310404985990a3209e47264077800603e40f68077084a023471a80f10006012c08685d7011a178c0448141083a04242cc859d012e0fda07cc00303da01dc212808d01f238d41cb8109028203c207cc0f900ef000c04481ed00ee025207cc003021a02342f1808903da109408580f904fa018427a410d800601a4046c00300960c3430285df004e022406e83991e860e5c084808d06a23c0c5948522811b037471a808c821730a46e580151ba90226001830d1fae000c0f68267000607b43028ddb0111) (ReplayFast.packedGroup 6 0x139c08140138026002c00480070041004e0078019001a002c04780b5086203a400085550bea344c0848107004e00460ee80f2801f0004184801102aa03fc0074011823e003e00782ad0041003e00c800b001a023c05a830901d2033400080090126105472b826e8017002c00680428017002c00681048017003c03c8eaf001600040068d130222049c0358dd6801f002c000800d001e0fd41fc8d130222049c03585611bc1003e23a8009001e004403383a9001600040068d13004e049c08585472215003e007801180ba124a007c0190016002403380510c9a09ac6ad8e0a8017006484d800b00810006004800f00260c24008803901ba0e6400b8415002a000402280d8802b004401c80dd001a01ec068401180120042009c0090026004620b80110831004e01c808480130024006859501d20412006c02900320084009801d00360054006800f002e00ac59a83890175003600e80170042007400d80230076029433a8029002a004c156802d082601341b183c70019008e014801d003602a40528019010e12dc7a98022803b00841568029005a00cc2868e431a2a003c00e800907ea0454048401b8032006c84d8025005e03fc080801700260084156802d082613841378123008d00be1848019213600841568029005a107c0ad836309c20f5c75340258032006c84d8029001e0094699841e804b00a4015401b80420ab4016801b088600940078125011203e40b88a66804b006c07a8013004200a4012801700be0dc4209804b020e03b408480cb0972135a006c02d0052006420b82d31ab600a45518021082e032c26e81c5003202ec00680d2804b00a400c810c803700a4043801b02ca00bc011c0d50145006e010801b064602dc156802d0046003c0b886ff05c9008e014841f00420ab400d8323214e1ca400980b90642404c20c8409010e0064011803d00b200a402f806d01d9008e0108323005200640c1810d0849006e01480870032022425b80d5084a028a009c021055a00b40148073004a01d4009802300e202840558c2d003644340f3866b0366022401b80c10e9100ee01480a50152022c7a98009082e004400e402f8052106420480870032059407b84b28057003c0198011002d007600c8039096d00660108003003a17bc3d1801906f600bc20f84190186166401d802f00561242001c0f5000500760278277020e027c00e8081063a020a00ec04f04ee0074083404f80b600bc2f780190e7e013c0fc803b0976015c60c8eec80b7027c083827711a223b408d85a51a55013e01785ef00321cfc01d8a25058a02fc1d38eec801b0b5c006404b8096003201ec2d5001900de167800c805f02c4006402d813a0032015c095001900a602d800c8033013c006401180220e0c00c814d001e00ec00680b121910066006800f007602741694011801e148c01d400f801a023c008805b00fe003c00c8a7700de00a416980470362378c01b82cd018e1d040174029801a004403f800f0032126c53b805b083200a459a4019801a004402d841700ae101c00680110162016c79f8395095e0372007c00d002202c402d8021005a003c74d80190056050407f8101007a0afc02b403d801a02c42fa805b06f6023c1e88413190e019c06d8e41016602ac7a980fa8057003400880b1003217d402d808f010a03ec015812f02ca00241e8806680330034008805b016200b4007802100fe3a6c0f480650be6006460e841305ae00be0368276805b003400880b11ab50046008804300820212008c00d0086021418780dd0242023c01b80cd005a0044854856f059e378c28a402d801a010c0428037055a025c06b400f883e10641c280ad001e439a014c0490159008601b800c802f003402b805b0119005600b8025004200a4016806900c60054070807680430084291802e805300bc010852301be00f400b802500523a8403180a9002a029406580091ea601dc045c09f095d01de02080e70131018e010802f004a005c2918065007a037c03b402f807600860108205002e00b40128489014a00a4017810f15dd00be0108205005a02a40128029002e09b406480a91d810086054802d072a00dc0db4015805a02a41ca8015004200ea00ac0570152029404584e5161600bc07d81a1002900be02b818501523c940518063090211e401782b71ada2702045c5230043015c06780a9014e00a40128017011e09b40108c87213e15bc0634021882602b200acf530886021a001c035001a045c01080fd002a00dc04580b5017a01342098c87000613f407285b901360fe40af406d895a0a9403681988137003401a808b022e008407e80b5000600dc00a80bd082613f40268c8701ca16e403c82d71eb603bc0484003801a00d400a8037022e008407e808b016a02f420982d7190e013408e80c506f6026c00180c701e2021204dc4ff0c9602bc69f40038116003401a8117002a00dc01080fd023a02f4062837b0826321c0268371016a017c06380f10006026a078c0ff1bc602cc2f987a2818b011c0d8859b059a031a05ec00d022e02d402b850d0a0a105c696812f022a0024048c27701aa0692045c00d006e00d408b801500b61054208808d055a38d47f68d150b3e3cfc05780b900f2378c06280f0802b00540948035001a045c01080fd002a02d4045852280bf2fb402f8d0e8117)) (q (ReplayFast.packedGroup 3 0x5c05280b7001e00240298005023203ac11640038012000c003841d0016023c0068ad10032356c591800f016a10c407480011a26042408380110231001e001800b011e0024006841d000e192c1ae80af00263c141c48e9f0605004e006800b011e0024001841d000e003c1ae80611e8238d40748001147a0e2c52f803101c600d409680d519d1001e0048003083a003c005800700e2209c024803f060e01f41e98020800f0024001841d06e2003c00c800d0016023c0748001000e08a41838fc320c628f40878d13020e0444084810b1bae334430b84bd0856109c1344007802600160048003083a002c0478005000e) (q (ReplayFast.packedGroup 2 0xc0ae80a5001e0064006800b011e03a400080171a260dc40838005060e383c7e18f610212042c00f80110436001c24281db03be30ac2af855d00a90046006800b0032000c00b80a5001e00141838e0f1ec202dc6378fe504a618bc1c74007801a00647bc82451a8d001600680010016023c07480031a26) (ReplayFast.packedGroup 0 0x1800b017200041ca800907de0082000c0030226)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29192 : (runProg 6 (evenMask 217) (s29192,get4 s29192 0) p29192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h52 h56 h63 h64 h68 h76 h84 h90 h93 h100 h104 h106 h107 h110 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29192 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4519 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z954,Z5241,Z954,Z954⟩,⟨(R u57 Z2102 57),(R Z6814 u68 68),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z269,(R (R Z4778 u12 12) u76 76),Z269,Z269⟩,⟨(R u71 Z1174 71),(R Z5368 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u63 Z2413 63),(R (R (R Z7029 u40 40) u52 52) u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3531⟩,⟨⟨(R u106 Z484 106),(R (R Z4905 u84 84) u90 90),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5600,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2643,(R (R (R Z7448 u28 28) u40 40) u104 104),Z2643,Z2643⟩,Z3830⟩,⟨⟨(R u71 Z751 71),(R (R Z5064 u84 84) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 Z1746 106),(R Z5794 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 Z2935 57),(R Z7691 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4626,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1051 93),Z5266,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2194,(R Z6866 u68 68),Z2194,Z2194⟩,Z3353⟩,⟨⟨(R u71 Z318 71),(R (R Z4805 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1232 u120 120),(R Z5403 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2478 u40 40) u64 64),(R (R Z7123 u40 40) u104 104),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3617⟩,⟨⟨Z632,(R (R Z4943 u90 90) u107 107),Z632,Z632⟩,⟨(R u93 Z1590 93),Z5630,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7510 u52 52),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3868⟩,⟨⟨Z799,(R Z5095 u84 84),Z799,Z799⟩,⟨Z1827,Z5826,Z1827,Z1827⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4715 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1106,Z5298,Z1106,Z1106⟩,⟨Z2296,Z6919,Z2296,Z2296⟩,Z3415⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5452 u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2524 57),(R (R Z7243 u40 40) u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3735⟩,⟨⟨Z679,(R Z4987 u117 117),Z679,Z679⟩,⟨Z1644,(R (R Z5675 u100 100) u107 107),Z1644,Z1644⟩,⟨(R u62 Z2781 62),Z7551,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R Z5158 u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1929,(R Z6713 u68 68),Z1929,Z1929⟩,⟨(R u121 Z3059 121),(R (R Z7777 u40 40) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4246⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5344 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6969 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3470⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,Z5486,Z1391,Z1391⟩,⟨Z2598,(R (R Z7338 u40 40) u104 104),Z2598,Z2598⟩,Z3783⟩,⟨⟨(R u7 Z710 7),Z5029,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z5725,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z7623 u40 40) u104 104),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R (R (R Z4004 u12 12) u76 76) u100 100)⟩,⟨⟨Z887,(R Z5202 u90 90),Z887,Z887⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6761 u68 68),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R Z3118 u122 122),(R Z7832 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩,Z4327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4527,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R (R Z5249 u100 100) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6832 u68 68),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z290,(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),Z290,Z290⟩,⟨(R u56 Z1191 56),(R (R Z5383 u90 90) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2431,Z7055,Z2431,Z2431⟩,Z3563⟩,⟨⟨(R Z515 u12 12),(R Z4914 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5604 u117 117),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2647,(R (R Z7469 u40 40) u104 104),Z2647,Z2647⟩,Z3837⟩,⟨⟨Z762,(R (R Z5069 u84 84) u117 117),Z762,Z762⟩,⟨(R u106 Z1758 106),(R Z5800 u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u57 Z2941 57),Z7698,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4075 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4635 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R Z5280 u107 107),Z1076,Z1076⟩,⟨Z2207,(R (R (R Z6875 u40 40) u68 68) u104 104),Z2207,Z2207⟩,Z3373⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),(R Z5410 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2487,(R Z7136 u28 28),Z2487,Z2487⟩,Z3641⟩,⟨⟨Z647,(R Z4947 u90 90),Z647,Z647⟩,⟨Z1614,Z5636,Z1614,Z1614⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7518,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3876⟩,⟨⟨(R Z806 u76 76),(R Z5121 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1871,Z5841,Z1871,Z1871⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7750 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,Z5305,Z1114,Z1114⟩,⟨Z2304,Z6928,Z2304,Z2304⟩,Z3424⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),Z5458,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2542 121),(R (R Z7267 u40 40) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3746⟩,⟨⟨Z686,(R Z4995 u100 100),Z686,Z686⟩,⟨Z1652,(R Z5681 u100 100),Z1652,Z1652⟩,⟨(R u62 Z2789 62),Z7561,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5170 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1947 u40 40),(R (R Z6729 u52 52) u68 68),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7808 u40 40) u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5350 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2356 62),Z6979,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3498⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5492,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2607 u122 122),(R Z7395 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3789⟩,⟨⟨(R u7 Z722 7),Z5034,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),Z5730,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7630 u52 52),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R (R Z4014 u12 12) u76 76) u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5211,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z6780 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3123 u122 122),(R (R (R Z7844 u40 40) u52 52) u104 104),(R Z3123 u122 122),(R Z3123 u122 122)⟩,Z4427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4591 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,(R (R Z5254 u100 100) u117 117),Z971,Z971⟩,⟨(R u106 Z2166 106),(R (R Z6841 u28 28) u68 68),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3323⟩,⟨⟨Z294,(R (R (R Z4792 u12 12) u76 76) u90 90),Z294,Z294⟩,⟨(R u56 Z1200 56),(R Z5390 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2451 u127 127),Z7069,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3570⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4921 u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1553,(R Z5619 u107 107),Z1553,Z1553⟩,⟨Z2659,(R (R Z7480 u40 40) u104 104),Z2659,Z2659⟩,Z3858⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5076 u84 84) u90 90) u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1773,(R Z5809 u107 107),Z1773,Z1773⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7723 u40 40) u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4099⟩⟩,⟨⟨⟨Z35,Z4644,Z35,Z35⟩,⟨Z1088,Z5286,Z1088,Z1088⟩,⟨Z2242,(R (R Z6881 u52 52) u68 68),Z2242,Z2242⟩,Z3384⟩,⟨⟨(R u71 Z327 71),(R (R Z4831 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R Z5439 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z7164 u40 40) u104 104),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3666⟩,⟨⟨Z657,Z4959,Z657,Z657⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5654 u100 100) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2740 u61 61),(R (R (R Z7526 u28 28) u40 40) u104 104),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3880⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5134 u84 84) u100 100) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1899,(R Z5858 u117 117),Z1899,Z1899⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7757 u28 28) u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4744 u12 12) u76 76),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1121,(R (R Z5318 u90 90) u107 107),Z1121,Z1121⟩,⟨(R Z2318 u61 61),Z6933,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3441⟩,⟨⟨(R u71 Z363 71),(R (R Z4853 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,(R Z5474 u107 107),Z1373,Z1373⟩,⟨Z2570,(R (R (R Z7285 u40 40) u52 52) u104 104),Z2570,Z2570⟩,Z3760⟩,⟨⟨Z695,Z5005,Z695,Z695⟩,⟨Z1658,(R (R Z5694 u100 100) u117 117),Z1658,Z1658⟩,⟨(R u126 Z2816 126),(R (R Z7583 u40 40) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨Z859,(R (R Z5188 u84 84) u117 117),Z859,Z859⟩,⟨Z1956,(R (R (R Z6743 u40 40) u68 68) u104 104),Z1956,Z1956⟩,⟨Z3104,(R (R Z7818 u40 40) u104 104),Z3104,Z3104⟩,(R Z4282 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5356 u90 90) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 Z2368 62),(R Z6995 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3512⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5587 u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2612 u122 122),(R Z7409 u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3806⟩,⟨⟨(R u71 Z736 71),(R Z5043 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,Z5736,Z1712,Z1712⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7646 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5216,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R Z6795 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3203 126),(R (R (R Z7848 u40 40) u52 52) u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4614 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5261,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z6847 u28 28) u68 68),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3335⟩,⟨⟨Z298,(R (R (R Z4797 u12 12) u76 76) u90 90),Z298,Z298⟩,⟨Z1222,(R Z5397 u90 90),Z1222,Z1222⟩,⟨Z2458,(R (R Z7090 u40 40) u104 104),Z2458,Z2458⟩,Z3613⟩,⟨⟨(R Z620 u29 29),Z4931,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1574 u29 29),Z5625,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2663,(R (R Z7496 u40 40) u104 104),Z2663,Z2663⟩,Z3862⟩,⟨⟨(R Z784 u12 12),(R (R Z5081 u84 84) u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5819 u117 117),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z2961 121),Z7731,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4125 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4679 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1101 u30 30),Z5292,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2259,Z6894,Z2259,Z2259⟩,Z3390⟩,⟨⟨(R u71 Z331 71),(R (R Z4836 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5446 u100 100),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2507,Z7204,Z2507,Z2507⟩,Z3677⟩,⟨⟨Z670,(R Z4982 u107 107),Z670,Z670⟩,⟨Z1640,(R (R Z5659 u100 100) u117 117),Z1640,Z1640⟩,⟨Z2772,(R Z7530 u28 28),Z2772,Z2772⟩,Z3884⟩,⟨⟨(R u1 Z823 1),(R Z5143 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u117 117),(R Z6525 u52 52),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3033 57),(R (R (R Z7762 u28 28) u40 40) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4223⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4749 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1126,(R (R Z5323 u90 90) u117 117),Z1126,Z1126⟩,⟨Z2332,(R Z6944 u52 52),Z2332,Z2332⟩,Z3452⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,Z5481,Z1378,Z1378⟩,⟨Z2585,(R (R Z7302 u40 40) u104 104),Z2585,Z2585⟩,Z3775⟩,⟨⟨(R Z703 u110 110),Z5010,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1672 1),(R Z5718 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2826 56),(R (R (R Z7592 u28 28) u40 40) u104 104),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨Z877,(R Z5197 u90 90),Z877,Z877⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6753 u68 68),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3114,(R (R Z7826 u40 40) u104 104),Z3114,Z3114⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4772 u12 12) u76 76) u100 100),Z247,Z247⟩,⟨(R u71 Z1167 71),(R (R Z5361 u90 90) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u63 Z2404 63),Z7021,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3524⟩,⟨⟨Z457,(R (R (R Z4894 u12 12) u76 76) u117 117),Z457,Z457⟩,⟨(R u93 Z1487 93),(R Z5593 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2635 u52 52),Z7427,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3826⟩,⟨⟨(R u71 Z745 71),(R Z5058 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1734 u42 42),(R Z5789 u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u56 (R (R Z2901 u40 40) u52 52) 56),Z7677,(R u56 (R (R Z2901 u40 40) u52 52) 56),(R u56 (R (R Z2901 u40 40) u52 52) 56)⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨Z928,Z5236,Z928,Z928⟩,⟨(R u71 Z2023 71),(R Z6803 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4483 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4522,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z956,(R Z5243 u117 117),Z956,Z956⟩,⟨(R Z2105 u42 42),(R (R Z6816 u52 52) u68 68),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u126 Z3302 126)⟩,⟨⟨Z270,(R (R Z4779 u12 12) u76 76),Z270,Z270⟩,⟨(R u71 Z1175 71),(R (R Z5369 u90 90) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u63 Z2418 63),Z7035,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3534⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4906 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5601,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2644,Z7454,Z2644,Z2644⟩,Z3832⟩,⟨⟨Z754,(R Z5065 u84 84),Z754,Z754⟩,⟨(R u106 Z1755 106),(R Z5796 u107 107),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u57 Z2936 57),(R (R (R Z7692 u28 28) u40 40) u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4627,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1054 93),(R Z5277 u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2196,(R (R Z6867 u52 52) u68 68),Z2196,Z2196⟩,Z3355⟩,⟨⟨(R u71 Z319 71),(R (R Z4807 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5404 u90 90) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z7128 u28 28),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3618⟩,⟨⟨(R u93 Z635 93),(R Z4944 u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1591 93),Z5632,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7512 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3873⟩,⟨⟨Z800,(R Z5116 u84 84),Z800,Z800⟩,⟨Z1833,(R Z5828 u117 117),Z1833,Z1833⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7746 u28 28) u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R Z5299 u117 117),Z1108,Z1108⟩,⟨Z2297,Z6920,Z2297,Z2297⟩,Z3417⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,(R Z5455 u107 107),Z1341,Z1341⟩,⟨(R u57 Z2525 57),(R Z7250 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3737⟩,⟨⟨Z680,(R Z4991 u100 100),Z680,Z680⟩,⟨Z1646,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1646,Z1646⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z7557 u40 40) u104 104),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3923⟩,⟨⟨(R u65 Z845 65),(R Z5165 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,(R Z6715 u68 68),Z1931,Z1931⟩,⟨Z3071,(R (R Z7787 u40 40) u104 104),Z3071,Z3071⟩,Z4247⟩⟩,⟨⟨⟨Z157,(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),Z157,Z157⟩,⟨(R u7 Z1135 7),(R Z5345 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6972 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3471⟩,⟨⟨(R u65 Z418 65),(R (R Z4876 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,Z5488,Z1392,Z1392⟩,⟨Z2599,(R (R (R Z7357 u28 28) u40 40) u104 104),Z2599,Z2599⟩,Z3784⟩,⟨⟨(R u7 Z714 7),Z5030,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),Z5726,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z7624 u40 40) u104 104),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,(R (R Z4005 u12 12) u76 76)⟩,⟨⟨Z897,(R (R Z5204 u90 90) u117 117),Z897,Z897⟩,⟨Z1977,(R (R Z6762 u52 52) u68 68),Z1977,Z1977⟩,⟨(R Z3119 u122 122),(R (R Z7834 u40 40) u104 104),(R Z3119 u122 122),(R Z3119 u122 122)⟩,Z4343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4528,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R Z5250 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2126 121),(R (R (R Z6834 u40 40) u68 68) u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3317⟩,⟨⟨Z291,(R (R (R Z4788 u12 12) u76 76) u90 90),Z291,Z291⟩,⟨Z1193,(R (R Z5384 u90 90) u107 107),Z1193,Z1193⟩,⟨(R (R Z2448 u107 107) u127 127),Z7061,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3564⟩,⟨⟨(R Z518 u12 12),(R Z4915 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 Z1541 126),Z5606,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2648,(R Z7472 u52 52),Z2648,Z2648⟩,Z3839⟩,⟨⟨Z772,(R Z5071 u84 84),Z772,Z772⟩,⟨(R Z1761 u100 100),(R (R Z5803 u107 107) u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2945 57),(R (R Z7707 u40 40) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4079⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R (R Z5281 u107 107) u117 117),Z1077,Z1077⟩,⟨Z2209,(R (R (R (R Z6876 u40 40) u52 52) u68 68) u104 104),Z2209,Z2209⟩,Z3375⟩,⟨⟨(R u71 Z324 71),(R (R Z4827 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1245 57),(R (R Z5413 u90 90) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2490,(R (R Z7147 u40 40) u104 104),Z2490,Z2490⟩,Z3651⟩,⟨⟨Z652,(R Z4954 u100 100),Z652,Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5639 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2731,(R Z7520 u52 52),Z2731,Z2731⟩,Z3877⟩,⟨⟨(R Z807 u76 76),(R Z5125 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1879,(R Z5843 u117 117),Z1879,Z1879⟩,⟨(R u57 Z3020 57),(R (R Z7752 u28 28) u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4175 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4740 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1115,(R Z5308 u117 117),Z1115,Z1115⟩,⟨Z2310,Z6929,Z2310,Z2310⟩,Z3425⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),(R Z5460 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2547 121),(R (R Z7273 u40 40) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3754⟩,⟨⟨Z689,(R (R Z4998 u100 100) u117 117),Z689,Z689⟩,⟨Z1654,(R Z5682 u100 100),Z1654,Z1654⟩,⟨(R u62 Z2790 62),(R Z7564 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5172 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1948 u40 40),(R Z6732 u68 68),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7809 u40 40) u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R (R Z4267 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5352 u90 90) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2358 62),(R Z6980 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3503⟩,⟨⟨(R u65 Z427 65),(R (R Z4881 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5495 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2608 u122 122),Z7398,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3801⟩,⟨⟨(R u7 Z723 7),Z5036,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z5732,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7632 u52 52),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R (R Z4016 u12 12) u76 76) u107 107)⟩,⟨⟨(R Z913 u84 84),(R Z5213 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1996 7),(R Z6782 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3191 62),(R (R Z7845 u40 40) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4595 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,(R Z5256 u100 100),Z973,Z973⟩,⟨(R u106 Z2171 106),(R (R (R (R Z6843 u28 28) u40 40) u68 68) u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3326⟩,⟨⟨Z295,(R (R (R Z4793 u12 12) u76 76) u90 90),Z295,Z295⟩,⟨(R u56 Z1202 56),(R Z5391 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7075,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3572⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4926,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u63 Z1560 63),(R Z5620 u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2660,(R (R (R Z7481 u40 40) u52 52) u104 104),Z2660,Z2660⟩,Z3859⟩,⟨⟨(R Z780 u12 12),(R (R Z5077 u84 84) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1791,(R (R Z5812 u107 107) u117 117),Z1791,Z1791⟩,⟨(R u121 Z2955 121),(R (R Z7724 u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4658 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1097 u30 30),Z5287,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2247,(R (R Z6883 u52 52) u68 68),Z2247,Z2247⟩,Z3385⟩,⟨⟨(R u71 Z328 71),(R (R Z4832 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5441,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2503 u110 110),(R (R (R Z7165 u40 40) u52 52) u104 104),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3671⟩,⟨⟨Z663,Z4960,Z663,Z663⟩,⟨Z1634,(R Z5655 u100 100),Z1634,Z1634⟩,⟨(R Z2741 u61 61),(R Z7527 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3881⟩,⟨⟨Z811,(R Z5140 u84 84),Z811,Z811⟩,⟨Z1902,(R Z5864 u117 117),Z1902,Z1902⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R (R Z7759 u28 28) u40 40) u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z4745 u12 12) u76 76),Z88,Z88⟩,⟨Z1123,(R Z5319 u90 90),Z1123,Z1123⟩,⟨(R Z2319 u61 61),Z6934,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3443⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1374,(R Z5475 u107 107),Z1374,Z1374⟩,⟨(R Z2581 u52 52),Z7293,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3762⟩,⟨⟨(R Z700 u110 110),Z5006,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1663 1),(R (R Z5698 u100 100) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2818 126),Z7584,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z3983 u12 12) u76 76)⟩,⟨⟨Z864,(R Z5193 u90 90),Z864,Z864⟩,⟨Z1957,(R (R Z6746 u52 52) u68 68),Z1957,Z1957⟩,⟨Z3105,(R (R Z7823 u40 40) u104 104),Z3105,Z3105⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5357 u90 90) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2370 u42 42),(R (R (R Z6996 u28 28) u40 40) u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3517⟩,⟨⟨Z436,(R (R Z4887 u12 12) u76 76),Z436,Z436⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5589 u100 100) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2613,Z7412,Z2613,Z2613⟩,Z3808⟩,⟨⟨(R u71 Z739 71),(R Z5047 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1713,(R Z5739 u117 117),Z1713,Z1713⟩,⟨(R u56 Z2882 56),(R (R (R Z7647 u28 28) u40 40) u104 104),(R u56 Z2882 56),(R u56 Z2882 56)⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨Z917,(R Z5218 u117 117),Z917,Z917⟩,⟨(R u71 Z2019 71),(R Z6799 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3208 126),Z7850,(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4621,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,Z5262,Z1023,Z1023⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R (R Z6858 u40 40) u68 68) u104 104),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3341⟩,⟨⟨(R u7 Z302 7),(R (R Z4800 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1229 u84 84),(R Z5398 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2461,(R Z7093 u52 52),Z2461,Z2461⟩,Z3614⟩,⟨⟨Z626,(R Z4933 u117 117),Z626,Z626⟩,⟨(R u93 Z1580 93),Z5626,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2664,Z7497,Z2664,Z2664⟩,Z3863⟩,⟨⟨Z787,(R (R Z5090 u84 84) u100 100),Z787,Z787⟩,⟨(R Z1817 u107 107),Z5821,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2962 121),(R Z7732 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4687,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1102 u30 30),Z5293,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u106 Z2280 106),Z6897,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3395⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5447 u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2509 57),(R Z7213 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3703⟩,⟨⟨(R Z675 u30 30),Z4983,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1641,(R (R Z5672 u100 100) u107 107),Z1641,Z1641⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7543,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3885⟩,⟨⟨(R u1 Z825 1),(R (R Z5144 u84 84) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1922 u117 117),(R (R (R Z6549 u28 28) u40 40) u104 104),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3034 57),(R (R Z7764 u28 28) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1127,(R Z5325 u90 90),Z1127,Z1127⟩,⟨Z2334,(R Z6949 u28 28),Z2334,Z2334⟩,Z3455⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1388,Z5482,Z1388,Z1388⟩,⟨(R Z2586 u52 52),Z7303,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3776⟩,⟨⟨(R Z704 u110 110),(R Z5021 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u1 Z1677 1),(R Z5719 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z7595 u28 28) u52 52),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨Z879,(R (R Z5199 u90 90) u107 107),Z879,Z879⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z6754 u28 28) u68 68),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3115,(R Z7828 u52 52),Z3115,Z3115⟩,(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨⟨Z263,(R (R (R Z4775 u12 12) u76 76) u107 107),Z263,Z263⟩,⟨(R u71 Z1169 71),(R Z5365 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u63 Z2407 63),(R (R Z7022 u40 40) u104 104),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3527⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4896 u12 12) u76 76),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5594 u100 100) u117 117),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2638 u52 52),Z7437,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3827⟩,⟨⟨(R u71 Z746 71),(R Z5060 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1737 u42 42),(R Z5790 u107 107),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R Z7679 u40 40) u104 104),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨Z938,(R Z5238 u107 107),Z938,Z938⟩,⟨(R Z2024 u104 104),(R (R Z6804 u52 52) u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4498 u100 100) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4523,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,Z5245,Z958,Z958⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R (R Z6824 u40 40) u68 68) u104 104),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u126 Z3303 126)⟩,⟨⟨Z287,(R (R (R Z4780 u12 12) u76 76) u117 117),Z287,Z287⟩,⟨Z1182,(R Z5371 u90 90),Z1182,Z1182⟩,⟨Z2423,(R (R Z7048 u40 40) u104 104),Z2423,Z2423⟩,Z3545⟩,⟨⟨Z493,(R Z4910 u84 84),Z493,Z493⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5602,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2645,Z7461,Z2645,Z2645⟩,Z3833⟩,⟨⟨Z758,(R Z5066 u84 84),Z758,Z758⟩,⟨(R u106 Z1756 106),(R Z5797 u107 107),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u57 Z2939 57),(R (R Z7695 u28 28) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4628,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1060 93),(R Z5278 u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2198,(R (R (R Z6869 u40 40) u68 68) u104 104),Z2198,Z2198⟩,Z3357⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5406 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2480 u40 40) u64 64),(R (R (R Z7132 u28 28) u40 40) u104 104),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3619⟩,⟨⟨(R u93 Z641 93),(R Z4945 u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1604 u127 127),Z5633,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7515,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3874⟩,⟨⟨Z804,(R (R Z5118 u84 84) u107 107),Z804,Z804⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5833 u117 117),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7747 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4734 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1109,Z5301,Z1109,Z1109⟩,⟨Z2299,Z6923,Z2299,Z2299⟩,Z3420⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,Z5456,Z1358,Z1358⟩,⟨(R u121 Z2535 121),(R (R (R Z7252 u28 28) u40 40) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3738⟩,⟨⟨Z681,(R (R Z4993 u100 100) u107 107),Z681,Z681⟩,⟨Z1649,(R (R Z5678 u100 100) u107 107),Z1649,Z1649⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z7558 u40 40) u104 104),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u65 Z847 65),(R Z5166 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1933,(R Z6716 u68 68),Z1933,Z1933⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R (R Z7789 u40 40) u52 52) u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1139 7),(R Z5346 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6976,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3472⟩,⟨⟨(R u65 Z421 65),(R (R Z4877 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,Z5489,Z1393,Z1393⟩,⟨Z2602,(R (R Z7378 u40 40) u104 104),Z2602,Z2602⟩,Z3786⟩,⟨⟨(R u7 Z716 7),Z5031,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z5727,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R (R Z7625 u40 40) u52 52) u104 104),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨Z909,(R Z5206 u90 90),Z909,Z909⟩,⟨(R u7 Z1990 7),(R Z6764 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3120 u122 122),(R (R (R Z7835 u40 40) u52 52) u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4355 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4539 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R Z5252 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2128 121),(R Z6835 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3319⟩,⟨⟨Z292,(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),Z292,Z292⟩,⟨(R u56 Z1195 56),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2449 u107 107),Z7064,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3566⟩,⟨⟨(R Z540 u76 76),(R Z4916 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1542 126),(R Z5617 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2649,(R (R Z7474 u40 40) u104 104),Z2649,Z2649⟩,Z3841⟩,⟨⟨Z773,(R (R Z5073 u84 84) u90 90),Z773,Z773⟩,⟨Z1767,(R Z5805 u107 107),Z1767,Z1767⟩,⟨(R u57 Z2946 57),(R (R Z7713 u40 40) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,(R Z5283 u107 107),Z1079,Z1079⟩,⟨Z2210,(R (R (R Z6877 u40 40) u68 68) u104 104),Z2210,Z2210⟩,Z3378⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5435,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2499,(R (R Z7153 u40 40) u104 104),Z2499,Z2499⟩,Z3656⟩,⟨⟨Z653,Z4955,Z653,Z653⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5643 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2735,(R Z7523 u28 28),Z2735,Z2735⟩,Z3878⟩,⟨⟨Z808,(R (R Z5127 u84 84) u100 100),Z808,Z808⟩,⟨Z1893,Z5845,Z1893,Z1893⟩,⟨(R u57 Z3021 57),(R Z7753 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1118,(R (R Z5315 u90 90) u100 100),Z1118,Z1118⟩,⟨Z2313,Z6931,Z2313,Z2313⟩,Z3427⟩,⟨⟨(R Z360 u40 40),(R (R Z4851 u12 12) u76 76),(R Z360 u40 40),(R Z360 u40 40)⟩,⟨Z1369,Z5462,Z1369,Z1369⟩,⟨(R u121 Z2548 121),(R (R Z7283 u40 40) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩,⟨⟨Z690,(R Z5003 u107 107),Z690,Z690⟩,⟨Z1655,(R (R Z5683 u100 100) u117 117),Z1655,Z1655⟩,⟨(R u62 Z2792 62),(R Z7566 u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨(R u65 Z854 65),(R (R Z5174 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1949,(R Z6733 u68 68),Z1949,Z1949⟩,⟨Z3102,(R (R (R Z7810 u40 40) u52 52) u104 104),Z3102,Z3102⟩,(R Z4270 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2362 62),(R Z6990 u52 52),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3505⟩,⟨⟨(R u65 Z428 65),(R (R Z4883 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5497,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2610 u122 122),Z7400,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3803⟩,⟨⟨(R u7 Z725 7),(R Z5038 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),Z5733,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7636,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R (R Z4017 u12 12) u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5214,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R (R (R Z6788 u40 40) u68 68) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R (R Z7846 u40 40) u52 52) u104 104),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4599 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z976,(R Z5259 u107 107),Z976,Z976⟩,⟨(R u106 Z2177 106),(R (R Z6844 u28 28) u68 68),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3327⟩,⟨⟨Z296,(R (R (R Z4794 u12 12) u76 76) u90 90),Z296,Z296⟩,⟨Z1203,(R (R Z5393 u90 90) u117 117),Z1203,Z1203⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z7077 u40 40) u104 104),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3575⟩,⟨⟨(R Z545 u107 107),Z4929,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u63 Z1562 63),(R (R Z5621 u107 107) u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2661,(R Z7491 u28 28),Z2661,Z2661⟩,Z3860⟩,⟨⟨(R Z781 u12 12),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5817,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2956 121),(R (R (R Z7725 u40 40) u52 52) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4115⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4659 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1098 u30 30),(R Z5288 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2248,Z6887,Z2248,Z2248⟩,Z3386⟩,⟨⟨(R u71 Z329 71),(R (R Z4833 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5443 u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2504 u104 104) u110 110),Z7195,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3672⟩,⟨⟨Z665,(R Z4962 u117 117),Z665,Z665⟩,⟨Z1637,(R Z5656 u100 100),Z1637,Z1637⟩,⟨(R Z2743 u61 61),(R Z7528 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3882⟩,⟨⟨(R u1 Z814 1),(R Z5141 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,(R (R Z6149 u40 40) u104 104),Z1919,Z1919⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R (R Z7760 u28 28) u40 40) u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4211⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4746 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1124,(R Z5320 u90 90),Z1124,Z1124⟩,⟨(R Z2320 u61 61),Z6939,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3445⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z4857 u12 12) u76 76),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1375,(R (R Z5477 u107 107) u117 117),Z1375,Z1375⟩,⟨(R Z2582 u52 52),Z7294,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3763⟩,⟨⟨(R Z701 u110 110),Z5007,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1666 1),(R (R Z5703 u100 100) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7586 u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R (R Z3986 u12 12) u76 76) u90 90)⟩,⟨⟨Z873,(R Z5195 u90 90),Z873,Z873⟩,⟨Z1960,(R Z6750 u68 68),Z1960,Z1960⟩,⟨Z3106,(R (R Z7824 u40 40) u104 104),Z3106,Z3106⟩,(R Z4287 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5358 u90 90) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2401,(R (R Z6999 u28 28) u52 52),Z2401,Z2401⟩,Z3519⟩,⟨⟨Z440,(R (R (R Z4890 u12 12) u76 76) u117 117),Z440,Z440⟩,⟨(R u93 Z1484 93),(R Z5590 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2632,Z7416,Z2632,Z2632⟩,Z3809⟩,⟨⟨(R u71 Z740 71),(R Z5052 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1718,(R Z5743 u117 117),Z1718,Z1718⟩,⟨(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R (R Z7650 u28 28) u52 52),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64)⟩,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨Z922,Z5220,Z922,Z922⟩,⟨(R u71 Z2021 71),(R (R (R Z6801 u40 40) u68 68) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7851 u52 52),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,(R (R Z4478 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4623,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1044 u29 29),Z5263,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R Z6864 u40 40) u68 68) u104 104),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3351⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5399 u90 90) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z7102 u40 40) u104 104),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3615⟩,⟨⟨(R u93 Z628 93),(R (R Z4940 u90 90) u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1581 93),Z5627,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2665,(R Z7499 u52 52),Z2665,Z2665⟩,Z3864⟩,⟨⟨Z788,(R Z5091 u84 84),Z788,Z788⟩,⟨Z1820,Z5823,Z1820,Z1820⟩,⟨(R u121 Z2963 121),(R (R (R Z7736 u28 28) u40 40) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4129 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4713 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1103,(R Z5294 u117 117),Z1103,Z1103⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6905,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3412⟩,⟨⟨(R u71 Z333 71),(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5448 u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2512 57),Z7216,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3716⟩,⟨⟨(R Z676 u30 30),Z4984,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1642,(R (R Z5673 u100 100) u107 107),Z1642,Z1642⟩,⟨(R u62 Z2777 62),(R (R Z7547 u40 40) u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3886⟩,⟨⟨(R u1 Z827 1),(R Z5146 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1923 u117 117),(R (R (R Z6681 u40 40) u52 52) u104 104),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z3046 121),(R Z7767 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1128,(R (R Z5340 u90 90) u100 100),Z1128,Z1128⟩,⟨Z2336,(R (R Z6954 u40 40) u104 104),Z2336,Z2336⟩,Z3456⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1389,Z5483,Z1389,Z1389⟩,⟨Z2589,(R Z7310 u28 28),Z2589,Z2589⟩,Z3778⟩,⟨⟨Z705,(R Z5022 u107 107),Z705,Z705⟩,⟨(R u65 Z1689 65),(R (R Z5721 u107 107) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2828 56),(R (R Z7607 u40 40) u104 104),(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨Z882,(R Z5200 u90 90),Z882,Z882⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6757 u68 68),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3116,Z7829,Z3116,Z3116⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨Z267,(R (R Z4776 u12 12) u76 76),Z267,Z267⟩,⟨(R u71 Z1171 71),(R Z5366 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u63 Z2409 63),Z7024,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3528⟩,⟨⟨(R Z465 u42 42),(R (R (R Z4899 u12 12) u76 76) u117 117),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5596 u100 100),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2640,(R Z7442 u52 52),Z2640,Z2640⟩,Z3828⟩,⟨⟨(R u71 Z748 71),(R (R Z5061 u84 84) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 Z1743 106),(R Z5791 u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R Z7689 u28 28),(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64)⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨Z940,Z5239,Z940,Z940⟩,⟨Z2083,(R Z6811 u68 68),Z2083,Z2083⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4499 u100 100) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4524,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z964 u84 84),(R Z5247 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6829 u28 28) u68 68),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u126 Z3306 126)⟩,⟨⟨Z288,(R (R Z4782 u12 12) u76 76),Z288,Z288⟩,⟨Z1187,(R (R Z5382 u90 90) u107 107),Z1187,Z1187⟩,⟨Z2429,Z7054,Z2429,Z2429⟩,Z3546⟩,⟨⟨(R Z514 u12 12),(R Z4913 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5603,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2646,(R (R Z7463 u40 40) u104 104),Z2646,Z2646⟩,Z3835⟩,⟨⟨Z761,(R Z5067 u84 84),Z761,Z761⟩,⟨Z1757,(R (R Z5798 u107 107) u117 117),Z1757,Z1757⟩,⟨(R u57 Z2940 57),(R Z7696 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4634 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1072 u117 117),(R Z5279 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2204,(R (R (R Z6874 u40 40) u68 68) u104 104),Z2204,Z2204⟩,Z3372⟩,⟨⟨(R u71 Z321 71),(R (R Z4811 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R (R Z5408 u90 90) u117 117),Z1235,Z1235⟩,⟨Z2486,(R Z7134 u28 28),Z2486,Z2486⟩,Z3620⟩,⟨⟨(R u93 Z644 93),(R Z4946 u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1606,(R Z5634 u117 117),Z1606,Z1606⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z7517 u40 40) u104 104),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3875⟩,⟨⟨(R Z805 u76 76),(R Z5119 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5839 u117 117),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z3018,(R (R (R Z7749 u28 28) u40 40) u104 104),Z3018,Z3018⟩,(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,(R Z5303 u117 117),Z1112,Z1112⟩,⟨Z2300,Z6925,Z2300,Z2300⟩,Z3422⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),Z5457,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2541 121),(R Z7253 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3739⟩,⟨⟨Z683,(R Z4994 u100 100),Z683,Z683⟩,⟨Z1650,(R Z5680 u100 100),Z1650,Z1650⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R (R Z7559 u40 40) u52 52) u104 104),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R Z5168 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1945 u40 40),(R (R (R Z6726 u40 40) u68 68) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7798 u40 40) u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨Z194,(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),Z194,Z194⟩,⟨(R u7 Z1141 7),(R (R Z5348 u90 90) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2351 62),Z6978,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3491⟩,⟨⟨(R u65 Z422 65),(R (R Z4878 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1427,(R Z5490 u117 117),Z1427,Z1427⟩,⟨Z2605,(R (R (R Z7390 u40 40) u52 52) u104 104),Z2605,Z2605⟩,Z3787⟩,⟨⟨(R u7 Z719 7),(R Z5032 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R Z5728 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2836 63),Z7627,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4007 u12 12) u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5210 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z6779 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3121 u122 122),(R (R Z7843 u40 40) u104 104),(R Z3121 u122 122),(R Z3121 u122 122)⟩,Z4363⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4547,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R Z5253 u100 100),Z969,Z969⟩,⟨(R u106 Z2164 106),(R (R Z6837 u52 52) u68 68),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3321⟩,⟨⟨Z293,(R (R (R Z4791 u12 12) u76 76) u90 90),Z293,Z293⟩,⟨(R u56 Z1197 56),(R (R Z5388 u90 90) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7068,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3568⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4917 u84 84) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1546 126),(R Z5618 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2655,(R (R Z7479 u40 40) u104 104),Z2655,Z2655⟩,Z3854⟩,⟨⟨Z774,(R (R Z5075 u84 84) u90 90),Z774,Z774⟩,⟨Z1770,(R (R Z5807 u107 107) u117 117),Z1770,Z1770⟩,⟨(R u57 Z2947 57),(R Z7716 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4091⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4643,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,Z5285,Z1082,Z1082⟩,⟨Z2212,(R Z6878 u68 68),Z2212,Z2212⟩,Z3382⟩,⟨⟨(R u71 Z326 71),(R (R Z4830 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),Z5436,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R Z7163 u40 40) u104 104),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3658⟩,⟨⟨Z654,Z4958,Z654,Z654⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5648 u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2738,(R Z7525 u28 28),Z2738,Z2738⟩,Z3879⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5129 u84 84) u100 100) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1898,(R Z5848 u117 117),Z1898,Z1898⟩,⟨(R u57 Z3022 57),(R (R (R Z7754 u28 28) u40 40) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4743 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,(R Z5316 u90 90),Z1119,Z1119⟩,⟨(R Z2316 u61 61),Z6932,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3428⟩,⟨⟨(R u71 Z362 71),(R (R Z4852 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1372,(R Z5473 u107 107),Z1372,Z1372⟩,⟨Z2560,(R (R Z7284 u40 40) u104 104),Z2560,Z2560⟩,Z3759⟩,⟨⟨Z692,Z5004,Z692,Z692⟩,⟨Z1656,(R (R Z5689 u100 100) u117 117),Z1656,Z1656⟩,⟨(R u126 Z2815 126),Z7581,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5178 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1950 u40 40),(R Z6741 u68 68),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3103,(R Z7813 u52 52),Z3103,Z3103⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5355 u90 90) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2364 62),Z6991,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3510⟩,⟨⟨(R u65 Z430 65),(R (R Z4884 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5504 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2611 u122 122),Z7404,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3805⟩,⟨⟨(R u71 Z733 71),Z5040,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1706,(R Z5734 u117 117),Z1706,Z1706⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7641 u52 52),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R Z4018 u12 12) u76 76)⟩,⟨⟨(R Z915 u90 90),Z5215,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2016 71),(R (R Z6791 u52 52) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3201 126),(R (R Z7847 u40 40) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4607 u107 107) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,Z5260,Z982,Z982⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R Z6846 u28 28) u52 52) u68 68),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3333⟩,⟨⟨Z297,(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),Z297,Z297⟩,⟨Z1210,(R Z5395 u90 90),Z1210,Z1210⟩,⟨Z2454,Z7078,Z2454,Z2454⟩,Z3611⟩,⟨⟨Z599,Z4930,Z599,Z599⟩,⟨(R u63 Z1563 63),(R Z5623 u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2662,Z7494,Z2662,Z2662⟩,Z3861⟩,⟨⟨(R Z783 u12 12),(R (R Z5080 u84 84) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5818,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2957 121),Z7727,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4667,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1100 u30 30),Z5290,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2250,Z6888,Z2250,Z2250⟩,Z3388⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1296,(R (R Z5445 u100 100) u107 107),Z1296,Z1296⟩,⟨(R (R Z2506 u104 104) u110 110),Z7202,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3675⟩,⟨⟨Z667,(R Z4979 u100 100),Z667,Z667⟩,⟨Z1638,(R Z5657 u100 100),Z1638,Z1638⟩,⟨(R Z2744 u61 61),(R (R Z7529 u28 28) u52 52),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3883⟩,⟨⟨(R u1 Z817 1),(R Z5142 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u117 117),Z6337,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3032 57),(R (R (R (R Z7761 u28 28) u40 40) u52 52) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1125,(R Z5321 u90 90),Z1125,Z1125⟩,⟨(R Z2321 u61 61),Z6942,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3451⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,(R Z5479 u107 107),Z1376,Z1376⟩,⟨(R Z2584 u52 52),Z7300,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3764⟩,⟨⟨(R Z702 u110 110),(R Z5008 u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u1 Z1668 1),(R Z5717 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2825,(R Z7591 u28 28),Z2825,Z2825⟩,(R (R (R Z3988 u12 12) u76 76) u90 90)⟩,⟨⟨Z875,(R (R Z5196 u90 90) u100 100),Z875,Z875⟩,⟨Z1969,(R Z6751 u68 68),Z1969,Z1969⟩,⟨Z3107,(R (R (R Z7825 u40 40) u52 52) u104 104),Z3107,Z3107⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4771 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2402,(R (R Z7017 u40 40) u104 104),Z2402,Z2402⟩,Z3521⟩,⟨⟨Z446,(R (R Z4892 u12 12) u76 76),Z446,Z446⟩,⟨(R u93 Z1485 93),(R Z5592 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2634 u52 52),(R Z7421 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3823⟩,⟨⟨(R u71 Z742 71),(R (R Z5057 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,(R Z5748 u117 117),Z1724,Z1724⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R Z7668 u40 40) u104 104),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨Z926,(R Z5235 u100 100),Z926,Z926⟩,⟨(R u71 Z2022 71),(R Z6802 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z3231 63),(R Z7852 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R (R Z4480 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4624,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,(R Z5264 u117 117),Z1046,Z1046⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6865 u68 68),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3352⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5401 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2477 u64 64),(R Z7105 u52 52),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3616⟩,⟨⟨(R u93 Z631 93),(R Z4941 u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1582 93),(R Z5628 u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2694,(R Z7502 u28 28),Z2694,Z2694⟩,Z3866⟩,⟨⟨Z798,(R Z5094 u84 84),Z798,Z798⟩,⟨Z1822,(R Z5824 u117 117),Z1822,Z1822⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7738 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4714 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,Z5296,Z1105,Z1105⟩,⟨Z2295,Z6918,Z2295,Z2295⟩,Z3413⟩,⟨⟨Z334,(R (R (R Z4841 u12 12) u76 76) u100 100),Z334,Z334⟩,⟨(R Z1312 u28 28),(R (R Z5450 u100 100) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2518 57),(R (R Z7222 u40 40) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3733⟩,⟨⟨(R Z677 u30 30),Z4986,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1643,(R (R Z5674 u100 100) u107 107),Z1643,Z1643⟩,⟨(R u62 Z2780 62),(R Z7550 u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R Z5157 u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z6705,Z1924,Z1924⟩,⟨(R u121 Z3048 121),(R (R Z7768 u28 28) u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R (R Z5343 u90 90) u107 107),Z1129,Z1129⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6957 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3458⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,(R Z5484 u117 117),Z1390,Z1390⟩,⟨Z2596,Z7337,Z2596,Z2596⟩,Z3780⟩,⟨⟨(R u7 Z707 7),(R (R Z5025 u107 107) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R Z5723 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2829 56),(R (R Z7613 u40 40) u104 104),(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R (R (R Z4002 u12 12) u76 76) u100 100)⟩,⟨⟨Z884,(R Z5201 u90 90),Z884,Z884⟩,⟨(R Z1975 u110 110),(R (R (R Z6759 u40 40) u68 68) u104 104),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3117,Z7831,Z3117,Z3117⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨Z268,(R (R Z4777 u12 12) u76 76),Z268,Z268⟩,⟨(R u71 Z1172 71),(R Z5367 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u63 Z2411 63),(R (R Z7027 u40 40) u104 104),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3530⟩,⟨⟨(R u106 Z473 106),(R Z4904 u84 84),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5599 u107 107),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2642,(R Z7446 u28 28),Z2642,Z2642⟩,Z3829⟩,⟨⟨(R u71 Z749 71),(R Z5062 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R (R Z5792 u107 107) u117 117),Z1744,Z1744⟩,⟨(R u57 Z2933 57),(R Z7690 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4043 u12 12) u76 76)⟩,⟨⟨Z943,Z5240,Z943,Z943⟩,⟨(R u57 Z2095 57),(R (R (R Z6813 u40 40) u68 68) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4506 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29192 ok29192)
