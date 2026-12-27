import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s35735 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 4832264203) (lf 127557308825638) (lf 155653)) (node (lf 2617548809) (lf 8486511174787770613804) (lf 2617548809) (lf 2617548809)) (node (lf 1062963875027697804) (lf 9150621013826612281444) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986798679) (lf 972881979022753800) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000833945388945089052676) (lf 1116998270033264704) (lf 936857586895470654) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 1117019159478976564) (lf 12819226795) (lf 12819226795)) (node (lf 16711950553) (lf 1130496975025029142) (lf 16711950553) (lf 16711950553)) (node (lf 3211535) (lf 7305676342096147333132) (lf 3211535) (lf 3211535))) (node (node (lf 10537312389) (lf 864776894657495068) (lf 10537312389) (lf 10537312389)) (node (lf 1414164371814629418) (lf 981896874993221690) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504023779) (lf 1130525564072607792) (lf 15504023779) (lf 15504023779)) (node (lf 3473729) (lf 1044953870738587668) (lf 3473729) (lf 3473729))) (node (node (lf 12819095707) (lf 9150620974244193681436) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 125351037157448) (lf 125907840311491) (lf 125907840311491)) (node (lf 893035) (lf 114359141564424) (lf 893035) (lf 893035)) (node (lf 3408249) (lf 127557308727322) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597575) (lf 9329000500) (lf 114361558761520) (lf 1597575)) (node (lf 95668988559498) (lf 4832313396) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040714443) (lf 137999715434504) (lf 16040714443) (lf 16040714443)) (node (lf 141303956054201) (lf 122059750096904) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 647179) (lf 981896878281670732) (lf 972891882009591878) (lf 647179)) (node (lf 97318457409680) (lf 864791191127326774) (lf 97318457409680) (lf 97318457409680)) (node (lf 1126021967331868874) (lf 1130511268944838682) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3375389) (lf 8191264172823892541452) (lf 3375389) (lf 3375389))) (node (node (lf 153937533648904) (lf 819740901202378780) (lf 153937533648904) (lf 153937533648904)) (node (lf 106115691372719) (lf 1026943867054456890) (lf 106115691372719) (lf 106115691372719)) (node (lf 130307766132901) (lf 1130514569895690302) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293515) (lf 7969741119849947774998) (lf 3293515) (lf 3293515))) (node (node (lf 123158188507280) (lf 819749695953223724) (lf 123158188507280) (lf 123158188507280)) (node (lf 1035941177349128326) (lf 136347495776328) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 909419) (lf 738675003700232200) (lf 909419) (lf 909419)) (node (lf 3383707) (lf 7305703376888051138596) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 9060286522) (lf 8191327243009885143088) (lf 10000375941)) (node (lf 95119232770189) (lf 5771952180) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 666609718516678668) (lf 1728707) (lf 1728707)) (node (lf 140754267504828) (lf 7010429357724455305228) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 7600842271574581133446) (lf 9329000534) (lf 1071984269562069086) (lf 7600842271574581133446)) (node (lf 1387172460461588500) (lf 1008906378532274230) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6376087631) (lf 138002669273124) (lf 6376087631) (lf 6376087631)) (node (lf 3244331) (lf 6125012668180596998164) (lf 3244331) (lf 3244331))) (node (node (lf 981870491076804746) (lf 9150449837458353291292) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953575601) (lf 1116998268757803072) (lf 12953575601) (lf 12953575601)) (node (lf 128108608643239) (lf 1130525565817438282) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375457) (lf 1071957876451164182) (lf 3375457) (lf 3375457))) (node (node (lf 15235080355) (lf 864785692227010604) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 9150611993433217990732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958563) (lf 127554354970632) (lf 958563) (lf 958563)) (node (lf 981870486713761803) (lf 7969885242734605287460) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 139273) (lf 9060565050) (lf 972886383511928902) (lf 139273)) (node (lf 1433647) (lf 125351037157428) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 1130485979774369812) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 6125012663782550487052) (lf 3227907) (lf 3227907))) (node (node (lf 5570256915) (lf 1035953265466703883) (lf 5570256915) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 918839882200645690) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025179345) (lf 138001058709546) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424567) (lf 114361558532116) (lf 3424567) (lf 3424567))) (node (node (lf 12684861589) (lf 981870486714236956) (lf 12684861589) (lf 12684861589)) (node (lf 6644392003) (lf 981890278997311552) (lf 6644392003) (lf 6644392003)) (node (lf 136355080093924) (lf 738667307118723080) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359083) (lf 1044957169407737878) (lf 3359083) (lf 3359083))) (node (node (lf 125355399856260) (lf 8265060173910305767468) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249124496039062568972) (lf 126450951569494) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056371) (lf 882802288551657480) (lf 2056371) (lf 2056371)) (node (lf 94567060389932) (lf 882806693175001126) (lf 94567060389932) (lf 94567060389932))))) (node (node (node (node (lf 286731) (lf 9060401204) (lf 828759099868315690) (lf 286731)) (node (lf 162730271342600) (lf 9150611975841031946284) (lf 162730271342600) (lf 162730271342600)) (node (lf 5302214727) (lf 137998105485324) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 999906875724562440) (lf 16712130743) (lf 16712130743))) (node (node (lf 112710479093893) (lf 9328836680) (lf 8191246189211708604484) (lf 112710479093893)) (node (lf 16040583343) (lf 100061329965110) (lf 16040583343) (lf 16040583343)) (node (lf 52233044189211) (lf 1130512368188047382) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326223) (lf 1044928581433901068) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279781031942) (lf 981870486713958428) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559213) (lf 1117004865827602490) (lf 12953559213) (lf 12953559213)) (node (lf 15504007331) (lf 138001461477438) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 6272586621870053474326) (lf 3178821) (lf 3178821))) (node (node (lf 14966841503) (lf 864785690750517292) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 1008926169741606984) (lf 125907840311429) (lf 125907840311429)) (node (lf 893029) (lf 738672804676943880) (lf 893029) (lf 893029)) (node (lf 3506553) (lf 7010510435711887654948) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335443) (lf 100064886734902) (lf 1071957878195994672) (lf 1335443)) (node (lf 59926672416811) (lf 7114014772) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085573325) (lf 138000520839176) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058410315055288) (lf 127557845057544) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1302673) (lf 112159515033676) (lf 8191327255104513048646) (lf 1302673)) (node (lf 1466419) (lf 981884780365283382) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 1130522264061280282) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490077) (lf 6051207677487115059220) (lf 3490077) (lf 3490077))) (node (node (lf 50031738724379) (lf 981870486714007580) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935550622) (lf 125351439925306) (lf 105565935550622) (lf 105565935550622)) (node (lf 1062977070778040484) (lf 1130525565012131902) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3457357) (lf 7969759134248457289750) (lf 3457357) (lf 3457357))) (node (node (lf 2885984291) (lf 819749697295401004) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964805) (lf 1035940071327055948) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960527) (lf 972862187813158920) (lf 7449960527) (lf 7449960527)) (node (lf 3506559) (lf 8781442902787499622436) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221666949) (lf 9060401210) (lf 972881985465417790) (lf 13221666949)) (node (lf 97318390243469) (lf 126450682888244) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564352197) (lf 1130493675819008012) (lf 14564352197) (lf 14564352197)) (node (lf 7449862207) (lf 936830095748923404) (lf 7449862207) (lf 7449862207))) (node (node (lf 3288473609) (lf 1008926172627337306) (lf 3288473609) (lf 3288473609)) (node (lf 65425170161687) (lf 8265123229802647207990) (lf 65425170161687) (lf 65425170161687)) (node (lf 123160269373646) (lf 1130500274633703462) (lf 123160269373646) (lf 123160269373646)) (node (lf 3391789) (lf 7305649324896429572116) (lf 3391789) (lf 3391789))) (node (node (lf 51129237069845) (lf 1008892084880998428) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953559225) (lf 8486421113790339317824) (lf 12953559225) (lf 12953559225)) (node (lf 135805324288199) (lf 122059750285406) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490145) (lf 7969876227838769135638) (lf 3490145) (lf 3490145))) (node (node (lf 1351717) (lf 8486367059599694495788) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 1008926169741606998) (lf 120410282221763) (lf 120410282221763)) (node (lf 974931) (lf 855775192826560520) (lf 974931) (lf 974931)) (node (lf 85769020735499) (lf 1044953871812329508) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 1138699) (lf 136348770959418) (lf 114362766786634) (lf 1138699)) (node (lf 7449485359) (lf 1008926169741606964) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215052822) (lf 1130496974890811412) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3318163) (lf 7010456379322219577356) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 1117019160754192486) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 1026926274868150330) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321425) (lf 1130514568553513002) (lf 15101321425) (lf 15101321425)) (node (lf 3440955) (lf 7969849205141493235732) (lf 3440955) (lf 3440955))) (node (node (lf 1302559) (lf 85769021210652) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 1035933474525855808) (lf 15235326147) (lf 15235326147)) (node (lf 16644907238) (lf 891789696731021320) (lf 16644907238) (lf 16644907238)) (node (lf 3506539) (lf 828752501724708890) (lf 3506539) (lf 3506539))) (node (node (lf 6912532515) (lf 9150503889449974857772) (lf 6912532515) (lf 6912532515)) (node (lf 114912724082885) (lf 8486511200076538052698) (lf 114912724082885) (lf 114912724082885)) (node (lf 1126035161941164210) (lf 999895880608120840) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 981879286095626284) (lf 972878685722574886) (lf 981879286095626284) (lf 981879286095626284))))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096297012) (lf 855785095679164458) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 918834384642424884) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 138001460928574) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161204) (lf 972886377069330440) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7526974222789667537028) (lf 125353386082376) (lf 999913479639646276) (lf 7526974222789667537028)) (node (lf 401453) (lf 100062672142390) (lf 401453) (lf 401453)) (node (lf 12765570287955625001034) (lf 1130534358420930582) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3408153) (lf 1044931879968833548) (lf 3408153) (lf 3408153))) (node (node (lf 100066162565254) (lf 85769020932124) (lf 100066162565254) (lf 100066162565254)) (node (lf 1564735) (lf 126450683002938) (lf 1564735) (lf 1564735)) (node (lf 13134604253569890156580) (lf 16846028984) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342663) (lf 6493992586751244533782) (lf 3342663) (lf 3342663))) (node (node (lf 12953297041) (lf 981879282806980652) (lf 12953297041) (lf 12953297041)) (node (lf 56629748359235) (lf 1117012562409111624) (lf 56629748359235) (lf 56629748359235)) (node (lf 7315693613) (lf 101165136265224) (lf 7315693613) (lf 7315693613)) (node (lf 3375485) (lf 1044926384021225508) (lf 3375485) (lf 3375485)))) (node (node (node (lf 872488965) (lf 100064618528822) (lf 8191237171017337569328) (lf 872488965)) (node (lf 11068262641749675245580) (lf 105558888153140) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1008921229322190992) (lf 138001997414408) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 893021) (lf 130857453862920) (lf 893021) (lf 893021))) (node (node (lf 1433739) (lf 123154362794070) (lf 127557309120586) (lf 1433739)) (node (lf 3557187603) (lf 100062672257078) (lf 3557187603) (lf 3557187603)) (node (lf 6510321741) (lf 1130494776941264932) (lf 6510321741) (lf 6510321741)) (node (lf 3260711) (lf 828744804740546580) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897477251082) (lf 85769020981276) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 136347495776314) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1130522266879852612) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 7969786155846221561878) (lf 3490135) (lf 3490135))) (node (node (lf 3422904355) (lf 981879282807029804) (lf 3422904355) (lf 3422904355)) (node (lf 1477229061188665412) (lf 8412697194487219961932) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 16040706222) (lf 792723697592205320) (lf 16040706222) (lf 16040706222)) (node (lf 85771235524636) (lf 972878685588357156) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 73735) (lf 119852807700491) (lf 891820490707484740) (lf 73735)) (node (lf 103915460010125) (lf 981896874993221684) (lf 103915460010125) (lf 103915460010125)) (node (lf 14497235140) (lf 138001058463756) (lf 14497235140) (lf 14497235140)) (node (lf 210014103650366) (lf 8781316788803793485836) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1450129) (lf 119853881704459) (lf 1450129) (lf 1450129)) (node (lf 101717107957927) (lf 9150566945342316298294) (lf 101717107957927) (lf 101717107957927)) (node (lf 123160269275294) (lf 1130512369261789222) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375413) (lf 828753600833699860) (lf 3375413) (lf 3375413))) (node (node (lf 1279072873654468620) (lf 1116978477548503068) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 17248559289) (lf 1008911876090413120) (lf 17248559289) (lf 17248559289)) (node (lf 135805726941383) (lf 130855843307630) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391845) (lf 1044943975268007958) (lf 3391845) (lf 3391845))) (node (node (lf 6778429477) (lf 94563771940908) (lf 6778429477) (lf 6778429477)) (node (lf 981896882577490058) (lf 1117012562409111638) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 679987) (lf 972868784883023880) (lf 679987) (lf 679987)) (node (lf 94567328546860) (lf 828759099599880230) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 614411) (lf 105562176667712) (lf 15570960568) (lf 614411)) (node (lf 4228243495) (lf 1117012562409111604) (lf 4228243495) (lf 4228243495)) (node (lf 6510288983) (lf 1130512368053829652) (lf 6510288983) (lf 6510288983)) (node (lf 3547567) (lf 7453223273088327909388) (lf 3547567) (lf 3547567))) (node (node (lf 12013756563) (lf 774704902646890524) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 112155286896698) (lf 136352328261814) (lf 136352328261814)) (node (lf 17248821465) (lf 138004279935018) (lf 17248821465) (lf 17248821465)) (node (lf 3211583) (lf 8191246162823429537812) (lf 3211583) (lf 3211583))) (node (node (lf 4228112407) (lf 8486484144393913319452) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 981896874993221704) (lf 14161633475) (lf 14161633475)) (node (lf 61030076801099) (lf 738671705165299720) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408241) (lf 7453250302382673575962) (lf 3408241) (lf 3408241))) (node (node (lf 127005875298467) (lf 1035922479141011500) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 9150612001129799385178) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 108863999754248) (lf 2023543) (lf 2023543)) (node (lf 94565113888779) (lf 7305793449980110340134) (lf 94565113888779) (lf 94565113888779))))) (node (node (node (node (lf 1335429) (lf 125353654517812) (lf 1071957877793341482) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 1026920777309929524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966989007) (lf 137998104625160) (lf 14966989007) (lf 14966989007)) (node (lf 136905775456441) (lf 114362765885448) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 253969) (lf 9329000520) (lf 8781623064364780814404) (lf 253969)) (node (lf 106114751783085) (lf 864791189785149494) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765570287405265141786) (lf 1130496975293464602) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195163) (lf 7453340366678639755276) (lf 3195163) (lf 3195163))) (node (node (lf 5972877321) (lf 7527091322972686172188) (lf 5972877321) (lf 5972877321)) (node (lf 4228341815) (lf 1026940568519524410) (lf 4228341815) (lf 4228341815)) (node (lf 128108474425509) (lf 130854232694894) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162443) (lf 6494001593950499291158) (lf 3162443) (lf 3162443))) (node (node (lf 105563720745104) (lf 94565113954348) (lf 105563720745104) (lf 105563720745104)) (node (lf 98531217785703672605851654) (lf 1117015860944044104) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906480301) (lf 114359275798536) (lf 15906480301) (lf 15906480301)) (node (lf 3473789) (lf 7969759141945038684196) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1409392645) (lf 1035927976698888203) (lf 1044943977012838448) (lf 1409392645)) (node (lf 11068532859376786243596) (lf 1035933474257109044) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107619411) (lf 122053643190280) (lf 6107619411) (lf 6107619411)) (node (lf 2056381) (lf 6124985642184786214924) (lf 2056381) (lf 2056381))) (node (node (lf 1695879) (lf 126452897726550) (lf 127558248693854) (lf 1695879)) (node (lf 100067571941522) (lf 8265060179407863906358) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332690034775) (lf 1130507971080994852) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424553) (lf 936831195797438484) (lf 3424553) (lf 3424553))) (node (node (lf 120407060603027) (lf 8043645193033766928412) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691421873) (lf 1008911876090298432) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400242012121219110) (lf 138002669551686) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473755) (lf 114361558548502) (lf 3473755) (lf 3473755))) (node (node (lf 12013838499) (lf 94565114003500) (lf 12013838499) (lf 12013838499)) (node (lf 50032947060803) (lf 8412724216084984234060) (lf 50032947060803) (lf 50032947060803)) (node (lf 202317522370608) (lf 891802890870751240) (lf 202317522370608) (lf 202317522370608)) (node (lf 864776894657298443) (lf 7969849213937586257956) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1237127) (lf 125353654517818) (lf 999906881764573252) (lf 1237127)) (node (lf 8707655931444491223180) (lf 112157300195380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14497120404) (lf 1130514566540247052) (lf 14497120404) (lf 14497120404)) (node (lf 141303889002688) (lf 828744804203675660) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1543675923) (lf 1035951066443415563) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 1026920777712959542) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585320401457348696) (lf 1130525563401519142) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506485) (lf 7969759133148945661972) (lf 3506485) (lf 3506485))) (node (node (lf 12684861595) (lf 8412634117704157593628) (lf 12684861595) (lf 12684861595)) (node (lf 4765294659) (lf 1116998268757917760) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 1071978764957499486) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359079) (lf 999913476552638486) (lf 3359079) (lf 3359079))) (node (node (lf 125905692565637) (lf 1035922479140896812) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 1117015860944044118) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 114360618139656) (lf 2023635) (lf 2023635)) (node (lf 864785690750451723) (lf 7969786164642314584102) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 1663115) (lf 981890281211904064) (lf 1071975470918910040) (lf 1663115)) (node (lf 11879702695) (lf 1117015860944044084) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769417) (lf 1130534358286712852) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 828753600296828940) (lf 3244301) (lf 3244301))) (node (node (lf 29139004465171) (lf 8264916049926136627228) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638576115755) (lf 125351037042746) (lf 34638576115755) (lf 34638576115755)) (node (lf 6913040483) (lf 1130511270421233712) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 972891878654148628) (lf 3350935) (lf 3350935))) (node (node (lf 1302679) (lf 9150593952646429409308) (lf 1302679) (lf 1302679)) (node (lf 55530236715075) (lf 112157300195400) (lf 55530236715075) (lf 55530236715075)) (node (lf 13355938164705535475754) (lf 101165002031112) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3539313) (lf 114361558581274) (lf 3539313) (lf 3539313))) (node (node (lf 1035927981061849222) (lf 8412697176895033917484) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323533) (lf 1026943867457142880) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147447) (lf 122058139484168) (lf 8121147447) (lf 8121147447)) (node (lf 3892740107) (lf 7969885243834116915238) (lf 3892740107) (lf 3892740107)))))) (node (node (node (node (node (lf 286725) (lf 9328721972) (lf 8191327237512327004198) (lf 286725)) (node (lf 3288653833) (lf 1008900881645305900) (lf 3288653833) (lf 3288653833)) (node (lf 1062962225558880396) (lf 1117018059967381604) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986798647) (lf 999903577189629960) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017446539126980612) (lf 112159246352456) (lf 972891881472720958) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 136347495776308) (lf 16040452267) (lf 16040452267)) (node (lf 16644833497) (lf 1130500273559961622) (lf 16644833497) (lf 16644833497)) (node (lf 3244303) (lf 7453250294686092181516) (lf 3244303) (lf 3244303))) (node (node (lf 85771907383428) (lf 85766739230748) (lf 85771907383428) (lf 85771907383428)) (node (lf 1414164371814629402) (lf 1008918473160097850) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789635) (lf 138004279984176) (lf 15369789635) (lf 15369789635)) (node (lf 3506497) (lf 8781623037976501747732) (lf 3506497) (lf 3506497))) (node (node (lf 14966579355) (lf 1116978477548781596) (lf 14966579355) (lf 14966579355)) (node (lf 15369543875) (lf 126450683002952) (lf 15369543875) (lf 15369543875)) (node (lf 7315742821) (lf 972858889278226440) (lf 7315742821) (lf 7315742821)) (node (lf 3424633) (lf 1044953871141240858) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1204363) (lf 136347495333899) (lf 972878686393663536) (lf 1204363)) (node (lf 1417261) (lf 5771837492) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 137999849668616) (lf 14966972615) (lf 14966972615)) (node (lf 136904835801273) (lf 15570960392) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 81605370723245044590002182) (lf 1008918476045942860) (lf 999913479773864006) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 9150449851752004452406) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1126021967331868826) (lf 1130512368456482842) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3391773) (lf 1044946173620207628) (lf 3391773) (lf 3391773))) (node (node (lf 153937533632520) (lf 9150404801462079504412) (lf 153937533632520) (lf 153937533632520)) (node (lf 106115691372703) (lf 1035951066443415610) (lf 106115691372703) (lf 106115691372703)) (node (lf 128108474179749) (lf 138002669486142) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342667) (lf 8191102048734865047574) (lf 3342667) (lf 3342667))) (node (node (lf 123158188490896) (lf 8043600165833586163756) (lf 123158188490896) (lf 123158188490896)) (node (lf 126457193447558) (lf 981896874993303628) (lf 126457193447558) (lf 126457193447558)) (node (lf 909415) (lf 765696601867108360) (lf 909415) (lf 909415)) (node (lf 3408255) (lf 936845490522554404) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074117765) (lf 9328721978) (lf 1071984266475061296) (lf 11074117765)) (node (lf 130303739125925) (lf 119852807815220) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728659) (lf 1130484879725854732) (lf 1728659) (lf 1728659)) (node (lf 7986864223) (lf 7231790286609372577804) (lf 7986864223) (lf 7986864223))) (node (node (lf 1187857) (lf 136348502523990) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 1026920777310191670) (lf 1499191) (lf 1499191)) (node (lf 6376087583) (lf 1130525563267301412) (lf 6376087583) (lf 6376087583)) (node (lf 3260715) (lf 1044919785877618708) (lf 3260715) (lf 3260715))) (node (node (lf 981871590588432522) (lf 918820090991411228) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197744817) (lf 918839882871832640) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805726957799) (lf 1130534361910591562) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408225) (lf 7969849206241004863510) (lf 3408225) (lf 3408225))) (node (node (lf 12013887651) (lf 8043645201829859950636) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 1035940071595622476) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 958547) (lf 1071946878649925640) (lf 958547) (lf 958547)) (node (lf 981870490002604060) (lf 972891879727890468) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 4899086345) (lf 7114014731) (lf 999907981276201030) (lf 4899086345)) (node (lf 3288719403) (lf 126450683002932) (lf 3288719403) (lf 3288719403)) (node (lf 65426780905495) (lf 1130488178797658132) (lf 65426780905495) (lf 65426780905495)) (node (lf 3252619) (lf 6272586616372495335436) (lf 3252619) (lf 3252619))) (node (node (lf 10134659219) (lf 125351439925259) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 105558888153146) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345490649) (lf 1130507971483648042) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522871) (lf 972878684514615316) (lf 3522871) (lf 3522871))) (node (node (lf 12684861581) (lf 1008892084881113116) (lf 12684861581) (lf 12684861581)) (node (lf 13356277955) (lf 9150566950839874437184) (lf 13356277955) (lf 13356277955)) (node (lf 136355080093924) (lf 765688905285599240) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391851) (lf 8781650060673777647638) (lf 3391851) (lf 3391851))) (node (node (lf 1026915284114751620) (lf 8412634126500250615852) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124504285601153036) (lf 1117019159478976598) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1859795) (lf 891809487940616200) (lf 1859795) (lf 1859795)) (node (lf 94563771711499) (lf 891813892429758502) (lf 94563771711499) (lf 94563771711499))))) (node (node (node (node (lf 286739) (lf 5771788299) (lf 936845490925207594) (lf 286739)) (node (lf 162730942447624) (lf 9150620983040286703660) (lf 162730942447624) (lf 162730942447624)) (node (lf 6375989323) (lf 137999045009434) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 127556502716424) (lf 16577781943) (lf 16577781943))) (node (node (lf 112711552835717) (lf 119855827861576) (lf 1044943978355015748) (lf 112711552835717)) (node (lf 1450033) (lf 981884780365168694) (lf 1450033) (lf 1450033)) (node (lf 51133398212635) (lf 1130514567211335702) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227927) (lf 8781415867995595816972) (lf 3227927) (lf 3227927))) (node (node (lf 819742003734659206) (lf 1008892084880834588) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559197) (lf 119852807929914) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 138001998348358) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 828747003898052630) (lf 3211591) (lf 3211591))) (node (node (lf 12953313437) (lf 94562832252972) (lf 12953313437) (lf 12953313437)) (node (lf 15369543813) (lf 1026940568519524424) (lf 15369543813) (lf 15369543813)) (node (lf 893005) (lf 747680004065902600) (lf 893005) (lf 893005)) (node (lf 3539321) (lf 7305658340891777351716) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597587) (lf 864791188308672523) (lf 7305793455477668479024) (lf 1597587)) (node (lf 24741897609229) (lf 136347495383092) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 16845832200) (lf 123709085556881) (lf 123709085556881)) (node (lf 1121531562716496056) (lf 1071975465952673800) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1433745) (lf 1117004867103031372) (lf 1044953874094030918) (lf 1433745)) (node (lf 3691421747) (lf 1008906378532159542) (lf 3691421747) (lf 3691421747)) (node (lf 6510321755) (lf 1130525562596212762) (lf 6510321755) (lf 6510321755)) (node (lf 3522845) (lf 6124994653782087483412) (lf 3522845) (lf 3522845))) (node (node (lf 50031738740763) (lf 1008892084880883740) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935485086) (lf 1117018059967332410) (lf 105565935485086) (lf 105565935485086)) (node (lf 1044961022799544484) (lf 138004280098878) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3490125) (lf 828759098526138390) (lf 3490125) (lf 3490125))) (node (node (lf 2886000675) (lf 94562832302124) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 112157300277324) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040902862) (lf 127553683800072) (lf 16040902862) (lf 16040902862)) (node (lf 3539327) (lf 855785095276511268) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221798021) (lf 5771837451) (lf 999903583229689918) (lf 13221798021)) (node (lf 130304007577765) (lf 7114129460) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564352149) (lf 1130494775330652172) (lf 14564352149) (lf 14564352149)) (node (lf 210014640652382) (lf 7969660049559096819724) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1187981) (lf 1026940568519524363) (lf 1187981) (lf 1187981)) (node (lf 11437512784544503578662) (lf 8412697182392592056374) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008928926708908190) (lf 138001058676774) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440941) (lf 936838892378947604) (lf 3440941) (lf 3440941))) (node (node (lf 51129237069837) (lf 1026906483658915868) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953559217) (lf 918839884214009920) (lf 12953559217) (lf 12953559217)) (node (lf 135805324288167) (lf 138003609157726) (lf 135805324288167) (lf 135805324288167)) (node (lf 3514795) (lf 936857584211116054) (lf 3514795) (lf 3514795))) (node (node (lf 3557072931) (lf 864785693569187884) (lf 3557072931) (lf 3557072931)) (node (lf 8043708269824413548682) (lf 1026940568519524438) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 882796790993436680) (lf 974899) (lf 974899)) (node (lf 85771235967004) (lf 1071984265669754916) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 106507) (lf 105562176553024) (lf 1071967774337515594) (lf 106507)) (node (lf 3154468903) (lf 1026940568519524404) (lf 3154468903) (lf 3154468903)) (node (lf 1777753) (lf 1130500273425743892) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 7453178237092054122508) (lf 3449251) (lf 3449251))) (node (node (lf 10403111059) (lf 136347495776267) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 1035933474257109050) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821471) (lf 114360618754090) (lf 17248821471) (lf 17248821471)) (node (lf 3473723) (lf 936856484565254164) (lf 3473723) (lf 3473723))) (node (node (lf 2080595991) (lf 1116978477548617756) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 9150620994035402981440) (lf 13624729795) (lf 13624729795)) (node (lf 16644907236) (lf 114358604627976) (lf 16644907236) (lf 16644907236)) (node (lf 3539307) (lf 7969732114849716273178) (lf 3539307) (lf 3539307))) (node (node (lf 6912663591) (lf 981879282807259180) (lf 6912663591) (lf 6912663591)) (node (lf 130306155323595) (lf 1008926170412744794) (lf 130306155323595) (lf 130306155323595)) (node (lf 991349) (lf 127555160375304) (lf 991349) (lf 991349)) (node (lf 1008900883859898412) (lf 999900283486847014) (lf 1008900883859898412) (lf 1008900883859898412))))) (node (node (node (node (lf 1106053) (lf 123151745187851) (lf 909828291207708714) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 100061329932340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 16846028917) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583256) (lf 999907975236206600) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7527046280383705464964) (lf 126452897726536) (lf 127557309071428) (lf 7527046280383705464964)) (node (lf 4362477613) (lf 1116992771199549494) (lf 4362477613) (lf 4362477613)) (node (lf 12765570287955625000986) (lf 1130493676758532122) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3424537) (lf 114361558466572) (lf 3424537) (lf 3424537))) (node (node (lf 819742003734659206) (lf 1116978477548339228) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356244535) (lf 7114244154) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678076771388835266596) (lf 138003206307928) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408201) (lf 936838892513165334) (lf 3408201) (lf 3408201))) (node (node (lf 15100780689) (lf 1008900880973856812) (lf 15100780689) (lf 15100780689)) (node (lf 56630687899719) (lf 1026943867054456904) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315497005) (lf 855766396733407240) (lf 7315497005) (lf 7315497005)) (node (lf 3391869) (lf 828755800930730020) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1409359877) (lf 100064886964278) (lf 936857585955946544) (lf 1409359877)) (node (lf 11068532859376786292772) (lf 981890277923356724) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123159329751184) (lf 138002265882632) (lf 123159329751184) (lf 123159329751184)) (node (lf 208914994790492) (lf 5534689831825006821388) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1695883) (lf 123151745466379) (lf 1044953874362466378) (lf 1695883)) (node (lf 3959873587) (lf 1116992771199664182) (lf 3959873587) (lf 3959873587)) (node (lf 6510321693) (lf 1130496975964553252) (lf 6510321693) (lf 6510321693)) (node (lf 3309863) (lf 7010438369321756573716) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 1116978477548388380) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028272) (lf 918839882200711232) (lf 175926223028272) (lf 175926223028272)) (node (lf 56631493189671) (lf 1130525565414785092) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359067) (lf 8191147084731138834454) (lf 3359067) (lf 3359067))) (node (node (lf 6644129827) (lf 1008900880973905964) (lf 6644129827) (lf 6644129827)) (node (lf 1477229061188665352) (lf 8486484170782192386124) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 131407076245678) (lf 101166075904008) (lf 131407076245678) (lf 131407076245678)) (node (lf 819740903416971292) (lf 999900283352629284) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 188423) (lf 119856096297018) (lf 909834889216999492) (lf 188423)) (node (lf 130303739076749) (lf 1008918473160097844) (lf 130303739076749) (lf 130303739076749)) (node (lf 14497235092) (lf 1130507969470382092) (lf 14497235092) (lf 14497235092)) (node (lf 17249018081) (lf 6051207673089068548108) (lf 17249018081) (lf 17249018081))) (node (node (lf 1712273) (lf 119856096428122) (lf 1712273) (lf 1712273)) (node (lf 105015777091751) (lf 8412724203990356328502) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610177917086) (lf 1130514568285077542) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391797) (lf 7305658332095684329492) (lf 3391797) (lf 3391797))) (node (node (lf 1279072873654419468) (lf 918820091662532636) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 17248559281) (lf 1026926274868330560) (lf 17248559281) (lf 17248559281)) (node (lf 131407143297191) (lf 138004682899566) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424613) (lf 936859783234404374) (lf 3424613) (lf 3424613))) (node (node (lf 55528894341157) (lf 981879282807144492) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982089117834) (lf 1026943867054456918) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13651122103079349665842) (lf 999890383049900040) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 819749699509993516) (lf 7305703377987562766374) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 1155211) (lf 105558888153099) (lf 130855843856494) (lf 1155211)) (node (lf 7449468967) (lf 1026943867054456884) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882121) (lf 1130514567077117972) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 936838891842076684) (lf 3383707) (lf 3383707))) (node (node (lf 14161240211) (lf 7527046286976412385308) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 5771952186) (lf 16644513974) (lf 16644513974)) (node (lf 17248821457) (lf 1130534359763107882) (lf 17248821457) (lf 17248821457)) (node (lf 3244351) (lf 1044943975133790228) (lf 3244351) (lf 3244351))) (node (node (lf 6375596055) (lf 981870487788011548) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 1008918473160097864) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 747678904554258440) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441009) (lf 7969759136447480545306) (lf 3441009) (lf 3441009))) (node (node (lf 127005875364007) (lf 94565114232876) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886871693) (lf 1035947768177016922) (lf 130305886871693) (lf 130305886871693)) (node (lf 991351) (lf 111063023042568) (lf 991351) (lf 991351)) (node (lf 94567328989228) (lf 7969876236634862157862) (lf 94567328989228) (lf 94567328989228))))) (node (node (node (node (lf 1597573) (lf 126450682724363) (lf 7969885246033140170794) (lf 1597573)) (node (lf 783720904639398026) (lf 1035927976698888244) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040730831) (lf 137998641561608) (lf 16040730831) (lf 16040730831)) (node (lf 136905775325369) (lf 972888576092618760) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 385041) (lf 136348502523976) (lf 1071984267817238596) (lf 385041)) (node (lf 106114751766673) (lf 8043645207327418089526) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245066907) (lf 1130500273828397082) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 7453376395475658784780) (lf 3244315) (lf 3244315))) (node (node (lf 5972860937) (lf 819740899860201500) (lf 5972860937) (lf 5972860937)) (node (lf 4228341807) (lf 1035947767908483130) (lf 4228341807) (lf 4228341807)) (node (lf 130307497681093) (lf 138004682702958) (lf 130307497681093) (lf 130307497681093)) (node (lf 3195211) (lf 828753600967917590) (lf 3195211) (lf 3195211))) (node (node (lf 123155906789520) (lf 1116987273641361452) (lf 123155906789520) (lf 123155906789520)) (node (lf 98531217821735768226848774) (lf 125351439925320) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307430383788) (lf 972859988789870600) (lf 130307430383788) (lf 130307430383788)) (node (lf 3506557) (lf 1044928583044513828) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4630618117) (lf 100064618692662) (lf 972891880533196848) (lf 4630618117)) (node (lf 97318390292645) (lf 105560230330420) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586627) (lf 138003608223752) (lf 6107586627) (lf 6107586627)) (node (lf 2105581) (lf 6272559594774731063308) (lf 2105581) (lf 2105581))) (node (node (lf 1433759) (lf 126450683002891) (lf 130857454665838) (lf 1433759)) (node (lf 1387172460461703204) (lf 918834386655871030) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510338139) (lf 1130511269615927332) (lf 6510338139) (lf 6510338139)) (node (lf 3457321) (lf 7969669061156398088212) (lf 3457321) (lf 3457321))) (node (node (lf 711654513434574986) (lf 8412580074508629049372) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953575613) (lf 1026926274868215872) (lf 12953575613) (lf 12953575613)) (node (lf 13208400242012120989734) (lf 1130525565549002822) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490139) (lf 972878684648833046) (lf 3490139) (lf 3490139))) (node (node (lf 15235063971) (lf 1116987273641410604) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 1008918473831350348) (lf 58829979623499) (lf 58829979623499)) (node (lf 24696963120) (lf 909817289648668680) (lf 24696963120) (lf 24696963120)) (node (lf 85770967253020) (lf 7305793448880598712356) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 1368199) (lf 126452897726522) (lf 127556503666756) (lf 1368199)) (node (lf 8707709976289488486540) (lf 1117004865827602484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775721031) (lf 138002669076492) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 7453160222693544607756) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 123152416636939) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 1035927976967716918) (lf 105015642841255) (lf 105015642841255)) (node (lf 193520556818524) (lf 138004279902246) (lf 193520556818524) (lf 193520556818524)) (node (lf 3522869) (lf 7305703368091958116372) (lf 3522869) (lf 3522869))) (node (node (lf 86322065875085) (lf 8486421093999130017820) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 8265123235300205346880) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266164902) (lf 1130534363252768862) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408231) (lf 127557308694550) (lf 3408231) (lf 3408231))) (node (node (lf 94569074278532) (lf 94565114118188) (lf 94569074278532) (lf 94569074278532)) (node (lf 51132458639373) (lf 1035953265466703958) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023603) (lf 972870983906312200) (lf 2023603) (lf 2023603)) (node (lf 864785695783780396) (lf 1044931881713664038) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 1155085) (lf 1008911876090232843) (lf 1071978769453793374) (lf 1155085)) (node (lf 12819243183) (lf 125351439925300) (lf 12819243183) (lf 12819243183)) (node (lf 6510288969) (lf 1130488178931875862) (lf 6510288969) (lf 6510288969)) (node (lf 3260685) (lf 7453232280287582666764) (lf 3260685) (lf 3260685))) (node (node (lf 3557007381) (lf 8412490002516081475612) (lf 3557007381) (lf 3557007381)) (node (lf 34638576115739) (lf 126450682888250) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181475939) (lf 1130512369932877872) (lf 7181475939) (lf 7181475939)) (node (lf 3375425) (lf 999913476418420756) (lf 3375425) (lf 3375425))) (node (node (lf 1564831) (lf 1026906484061798428) (lf 1564831) (lf 1564831)) (node (lf 55530505183301) (lf 1117004865827602504) (lf 55530505183301) (lf 55530505183301)) (node (lf 13355938164705535279146) (lf 855765297221763080) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3359091) (lf 972878684917268506) (lf 3359091) (lf 3359091))) (node (node (lf 1035927981531652230) (lf 8486484153190006341676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886822541) (lf 9150612004428334268512) (lf 130305886822541) (lf 130305886822541)) (node (lf 974951) (lf 15570763784) (lf 974951) (lf 974951)) (node (lf 9328607284) (lf 1044943976341749798) (lf 9328607284) (lf 9328607284)))))) (node (node (node (node (node (lf 548871) (lf 112155286732811) (lf 1044953871946547238) (lf 548871)) (node (lf 3288637449) (lf 9150593961442522431532) (lf 3288637449) (lf 3288637449)) (node (lf 1062963875027648652) (lf 1117019159479009382) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7986667575) (lf 909834881834975240) (lf 7986667575) (lf 7986667575))) (node (node (lf 112710479126669) (lf 112159514787912) (lf 936857587298123844) (lf 112710479126669)) (node (lf 12819226791) (lf 100060390441014) (lf 12819226791) (lf 12819226791)) (node (lf 1794139) (lf 138001058545686) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 7969759128750899150860) (lf 3260687) (lf 3260687))) (node (node (lf 1237015) (lf 918820090991247388) (lf 1237015) (lf 1237015)) (node (lf 1414164371814563866) (lf 1035940071326974010) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15369789603) (lf 1071953476190060592) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 1044957169273520148) (lf 3522881) (lf 3522881))) (node (node (lf 12819095703) (lf 819749693805723692) (lf 12819095703) (lf 12819095703)) (node (lf 15369609413) (lf 7114244168) (lf 15369609413) (lf 15369609413)) (node (lf 7315742797) (lf 999880487445102600) (lf 7315742797) (lf 7315742797)) (node (lf 3449251) (lf 6272640672762163413028) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 136348770959412) (lf 999900284157935664) (lf 1335435)) (node (lf 26941055131685) (lf 119852807700532) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 93466340442120) (lf 16040714439) (lf 16040714439)) (node (lf 1153058410315186392) (lf 130855843250184) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1187979) (lf 1035940071326973963) (lf 127557309087814) (lf 1187979)) (node (lf 105564995960976) (lf 918834384642572342) (lf 105564995960976) (lf 105564995960976)) (node (lf 1126021967331803290) (lf 1130514567479771162) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3440925) (lf 8781559983183671934988) (lf 3440925) (lf 3440925))) (node (node (lf 1269787) (lf 85766739279900) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 123152416636986) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130307497435301) (lf 1130522266477199422) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375437) (lf 6494019608349008805910) (lf 3375437) (lf 3375437))) (node (node (lf 1335331) (lf 8264961094718503436332) (lf 1335331) (lf 1335331)) (node (lf 126457663250566) (lf 1008918473160179788) (lf 126457663250566) (lf 126457663250566)) (node (lf 909359) (lf 101165404733448) (lf 909359) (lf 909359)) (node (lf 3441023) (lf 7969786163542802956324) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221601413) (lf 112155286781963) (lf 909831590682116158) (lf 13221601413)) (node (lf 130303739125901) (lf 123151745351732) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569923) (lf 1130485979237498892) (lf 14698569923) (lf 14698569923)) (node (lf 7986864191) (lf 7305577262904345001996) (lf 7986864191) (lf 7986864191))) (node (node (lf 1140957193) (lf 136348770959446) (lf 1140957193) (lf 1140957193)) (node (lf 34638307680279) (lf 1035927976699150390) (lf 34638307680279) (lf 34638307680279)) (node (lf 123710025195727) (lf 1130534359360454692) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309867) (lf 6125057704176870785044) (lf 3309867) (lf 3309867))) (node (node (lf 1286173) (lf 85767678918684) (lf 1286173) (lf 1286173)) (node (lf 17248559295) (lf 8043699256020504772672) (lf 17248559295) (lf 17248559295)) (node (lf 131407277777095) (lf 118761215402072) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440993) (lf 7305793441184017317910) (lf 3440993) (lf 3440993))) (node (node (lf 15235113123) (lf 8265006130714777223212) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 9150621000632472748108) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958515) (lf 792724797103849480) (lf 958515) (lf 958515)) (node (lf 1008892087766876188) (lf 127557308809252) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 4899086345) (lf 9329000506) (lf 127556637884486) (lf 4899086345)) (node (lf 3288719399) (lf 7114244148) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151174) (lf 1130493676355878932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3285391) (lf 6493947545257412608012) (lf 3285391) (lf 3285391))) (node (node (lf 10403094675) (lf 126450951569419) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 981890277923356730) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321433) (lf 1130511270018580522) (lf 15101321433) (lf 15101321433)) (node (lf 3359035) (lf 999900282278887444) (lf 3359035) (lf 3359035))) (node (node (lf 103914386137229) (lf 1026906483659030556) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624713411) (lf 1026926275271098432) (lf 13624713411) (lf 13624713411)) (node (lf 15638249700) (lf 792710503452475400) (lf 15638249700) (lf 15638249700)) (node (lf 3441003) (lf 6272631660065350516762) (lf 3441003) (lf 3441003))) (node (node (lf 125355869642884) (lf 8486421102795223040044) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939107644646129676) (lf 136347495776342) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859763) (lf 114361020841992) (lf 1859763) (lf 1859763)) (node (lf 94567328825388) (lf 909828290939273254) (lf 94567328825388) (lf 94567328825388))))) (node (node (node (node (lf 548883) (lf 9328836660) (lf 7969786166841337839658) (lf 548883)) (node (lf 162730942431240) (lf 1116987273641803820) (lf 162730942431240) (lf 162730942431240)) (node (lf 7449731147) (lf 137999716098084) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 1071964470836232200) (lf 2039929) (lf 2039929))) (node (node (lf 112711552966797) (lf 119856096297032) (lf 8781541999571487998020) (lf 112711552966797)) (node (lf 4362477613) (lf 1008906378532044854) (lf 4362477613) (lf 4362477613)) (node (lf 52232909840411) (lf 138002669158422) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 7453277316283856453644) (lf 3277079) (lf 3277079))) (node (node (lf 86871553228934) (lf 1026906483658752028) (lf 86871553228934) (lf 86871553228934)) (node (lf 12684992669) (lf 123151745466426) (lf 12684992669) (lf 12684992669)) (node (lf 13134604257418382426180) (lf 138002266783818) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3227975) (lf 6125057705276382412822) (lf 3227975) (lf 3227975))) (node (node (lf 15100797085) (lf 918828887084269612) (lf 15100797085) (lf 15100797085)) (node (lf 1026932878448541828) (lf 1035947767908483144) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 892973) (lf 765694402843820040) (lf 892973) (lf 892973)) (node (lf 3187075) (lf 936839992964333604) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597603) (lf 100064618414134) (lf 936856486444302384) (lf 1597603)) (node (lf 59926403964941) (lf 105557948629044) (lf 59926403964941) (lf 59926403964941)) (node (lf 123159329751244) (lf 138001460477960) (lf 123159329751244) (lf 123159329751244)) (node (lf 1153058409375531192) (lf 127558247759880) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1695889) (lf 119855827861590) (lf 1044957172628963398) (lf 1695889)) (node (lf 3959857203) (lf 1026920777310076982) (lf 3959857203) (lf 3959857203)) (node (lf 6241869901) (lf 138004279803930) (lf 6241869901) (lf 6241869901)) (node (lf 3211559) (lf 6272568606372032331796) (lf 3211559) (lf 3211559))) (node (node (lf 85231410240267290920763402) (lf 1026906483658801180) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144030826654) (lf 126450951569466) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1062975421309026468) (lf 1130534361105285182) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359063) (lf 7305703369191469744150) (lf 3359063) (lf 3359063))) (node (node (lf 3422871587) (lf 918828887084318764) (lf 3422871587) (lf 3422871587)) (node (lf 48933166964745) (lf 1117004865827684428) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040902830) (lf 747687700647411720) (lf 16040902830) (lf 16040902830)) (node (lf 774704907143184412) (lf 891813892295540772) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 882795696851353733) (lf 9328836666) (lf 127556101013566) (lf 882795696851353733)) (node (lf 103915728511117) (lf 136347495497780) (lf 103915728511117) (lf 103915728511117)) (node (lf 14161584277) (lf 1130496974353940492) (lf 14161584277) (lf 14161584277)) (node (lf 210014640652350) (lf 8191020978444014092300) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 11879456909) (lf 1026940571136852058) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 8486484158687564480566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123160269373598) (lf 1130507971215212582) (lf 123160269373598) (lf 123160269373598)) (node (lf 3457325) (lf 7969732111551181389844) (lf 3457325) (lf 3457325))) (node (node (lf 1279038238836817932) (lf 1035913683047874588) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953526449) (lf 9150503900445091135552) (lf 12953526449) (lf 12953526449)) (node (lf 128108608413863) (lf 15570960501) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539297) (lf 7969885235038023893014) (lf 3539297) (lf 3539297))) (node (node (lf 3557138469) (lf 9150449846254446313516) (lf 3557138469) (lf 3557138469)) (node (lf 927853687049044106) (lf 1035947767908483158) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 891803990382395400) (lf 811091) (lf 811091)) (node (lf 1116978478823964700) (lf 6494019617145101828134) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 221195) (lf 105562444988480) (lf 118761215950936) (lf 221195)) (node (lf 4228243499) (lf 1035947767908483124) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348809) (lf 138001058529300) (lf 53332287348809) (lf 53332287348809)) (node (lf 3482023) (lf 8191048000041778364428) (lf 3482023) (lf 3482023))) (node (node (lf 12013723795) (lf 136348770959466) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 105560230330426) (lf 136902151184567) (lf 136902151184567)) (node (lf 141302345441489) (lf 138002669322282) (lf 141302345441489) (lf 141302345441489)) (node (lf 3506491) (lf 936857584076898324) (lf 3506491) (lf 3506491))) (node (node (lf 4228112411) (lf 8265123215508996046876) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 1116998268758081600) (lf 14161600707) (lf 14161600707)) (node (lf 61030211084363) (lf 972854491231649800) (lf 61030211084363) (lf 61030211084363)) (node (lf 3285391) (lf 828753601236353050) (lf 3285391) (lf 3285391))) (node (node (lf 88859811120685952352403462) (lf 1008900880974135340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 9150593986731289870426) (lf 114912724082829) (lf 114912724082829)) (node (lf 958565) (lf 104465953177608) (lf 958565) (lf 958565)) (node (lf 1035922479140667403) (lf 127555698212902) (lf 1035922479140667403) (lf 1035922479140667403))))) (node (node (node (node (lf 1138821) (lf 123154631229492) (lf 972878685991010346) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 981884780365135924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 138003608412254) (lf 14027448523) (lf 14027448523)) (node (lf 206716307144792) (lf 127556636950536) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 7527046286980976582794) (lf 126450682888203) (lf 8191327254005001420868) (lf 7527046286980976582794)) (node (lf 4362477585) (lf 864791188845625398) (lf 4362477585) (lf 4362477585)) (node (lf 12765570287955624935450) (lf 1130494776270176282) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3490073) (lf 999900281742016524) (lf 3490073) (lf 3490073))) (node (node (lf 1543675913) (lf 7084369465202851627036) (lf 1543675913) (lf 1543675913)) (node (lf 4362592315) (lf 136347495612474) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418382180388) (lf 138003608961118) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3424585) (lf 7969732112650693017622) (lf 3424585) (lf 3424585))) (node (node (lf 15101075613) (lf 1026915279751774252) (lf 15101075613) (lf 15101075613)) (node (lf 56630687883331) (lf 1035951066443415624) (lf 56630687883331) (lf 56630687883331)) (node (lf 15906676941) (lf 882787994900283400) (lf 15906676941) (lf 15906676941)) (node (lf 3416479) (lf 7010528450110397169700) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483101701) (lf 981884783653765174) (lf 7969885249331675054128) (lf 2483101701)) (node (lf 11068532859376786292748) (lf 1008911876090232884) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 123159329734800) (lf 16846028808) (lf 123159329734800) (lf 123159329734800)) (node (lf 2105595) (lf 5682263784414951669772) (lf 2105595) (lf 2105595))) (node (node (lf 1302663) (lf 123154631229526) (lf 999917878491463768) (lf 1302663)) (node (lf 12282388643) (lf 918834385313693750) (lf 12282388643) (lf 12282388643)) (node (lf 6241755165) (lf 1130500274499485732) (lf 6241755165) (lf 6241755165)) (node (lf 3375401) (lf 7305586274501646270484) (lf 3375401) (lf 3375401))) (node (node (lf 87421711769747) (lf 864776895194464284) (lf 87421711769747) (lf 87421711769747)) (node (lf 21475369022) (lf 105558888218688) (lf 21475369022) (lf 21475369022)) (node (lf 61029808136231) (lf 1130534361507938372) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 855785094336987158) (lf 3391835) (lf 3391835))) (node (node (lf 11208532131) (lf 1026915279751823404) (lf 11208532131) (lf 11208532131)) (node (lf 1477229061188648968) (lf 981896876067078220) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 131407076245678) (lf 855774093314916360) (lf 131407076245678) (lf 131407076245678)) (node (lf 85765799510027) (lf 127555698196516) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 319495) (lf 123154631229498) (lf 114362364133444) (lf 319495)) (node (lf 6936768500368374268044) (lf 1026932871938015284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 118761350267028) (lf 1130511268005314572) (lf 118761350267028) (lf 118761350267028)) (node (lf 17249018049) (lf 6272568601973985820684) (lf 17249018049) (lf 17249018049))) (node (node (lf 14027202705) (lf 1117012562409111563) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 8486511180285328752694) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843297) (lf 138002669289510) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 936839991890591764) (lf 3424565) (lf 3424565))) (node (node (lf 10537361557) (lf 8043699236229295472668) (lf 10537361557) (lf 10537361557)) (node (lf 9445602264933595545776) (lf 1035933474257289280) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266394310) (lf 1130525566756962392) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457381) (lf 7969903249436533407766) (lf 3457381) (lf 3457381))) (node (node (lf 55528894275589) (lf 1008900880974020652) (lf 55528894275589) (lf 55528894275589)) (node (lf 1679437) (lf 1035951066443415638) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 127554489204744) (lf 2056439) (lf 2056439)) (node (lf 94561892663307) (lf 7453277330577507614758) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 1269899) (lf 105562445103168) (lf 999917876880851032) (lf 1269899)) (node (lf 7449600047) (lf 1035951066443415604) (lf 7449600047) (lf 7449600047)) (node (lf 5973401673) (lf 138002669142036) (lf 5973401673) (lf 5973401673)) (node (lf 3178765) (lf 7969732107153134878732) (lf 3178765) (lf 3178765))) (node (node (lf 7748434236364146507923) (lf 774704903586414620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 119852807815226) (lf 136352328261814) (lf 136352328261814)) (node (lf 1153045214564909264) (lf 138001058758704) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3277119) (lf 7969903248337021779988) (lf 3277119) (lf 3277119))) (node (node (lf 6375858207) (lf 9150566931048665137180) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 1026932871938015304) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 58830516477995) (lf 765693303332175880) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457393) (lf 882806692369694746) (lf 3457393) (lf 3457393))) (node (node (lf 819750800901554310) (lf 1116987273641639980) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130306155323589) (lf 9150621008329054142554) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121147495) (lf 13960151048) (lf 8121147495) (lf 8121147495)) (node (lf 1116987274916986924) (lf 8191237165519779430438) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 1204359) (lf 9060565044) (lf 855785096081817648) (lf 1204359)) (node (lf 95669055742090) (lf 100062672109620) (lf 95669055742090) (lf 95669055742090)) (node (lf 13893198023) (lf 137998775795720) (lf 13893198023) (lf 13893198023)) (node (lf 141303956185305) (lf 127556905418760) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 647185) (lf 112159246434380) (lf 7969903275824812474438) (lf 647185)) (node (lf 864788446912544912) (lf 8265006136212335362102) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245001371) (lf 138001058578458) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 7969885229540465754124) (lf 3277083) (lf 3277083))) (node (node (lf 153937533648916) (lf 8043600157037493141532) (lf 153937533648916) (lf 153937533648916)) (node (lf 4228341791) (lf 119853881704506) (lf 4228341791) (lf 4228341791)) (node (lf 125909316706469) (lf 1130511271360757822) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244363) (lf 7305658333195195957270) (lf 3244363) (lf 3244363))) (node (node (lf 123158188507292) (lf 819749695013699628) (lf 123158188507292) (lf 123158188507292)) (node (lf 98531217821735768159698950) (lf 1117018059967332424) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 999881586956746760) (lf 1957999) (lf 1957999)) (node (lf 3539325) (lf 828759099465662500) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2483200005) (lf 100064887128118) (lf 999913478297468976) (lf 2483200005)) (node (lf 97318390292621) (lf 1116998268757737524) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586579) (lf 16846225416) (lf 6107586579) (lf 6107586579)) (node (lf 2105533) (lf 6493920523659648335884) (lf 2105533) (lf 2105533))) (node (node (lf 1695903) (lf 126453166162006) (lf 1044957173836922968) (lf 1695903)) (node (lf 1387172460461703188) (lf 9150503894947532996662) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510338135) (lf 1130512369127571492) (lf 6510338135) (lf 6510338135)) (node (lf 3522857) (lf 8191029990041315360788) (lf 3522857) (lf 3522857))) (node (node (lf 8043492070650799079562) (lf 8486367050803601473564) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 1035933474257174592) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407277777123) (lf 1130534361642156102) (lf 131407277777123) (lf 131407277777123)) (node (lf 3539291) (lf 999900282413105174) (lf 3539291) (lf 3539291))) (node (node (lf 11476983971) (lf 864785691287486508) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 9150593979034708475980) (lf 58829979607107) (lf 58829979607107)) (node (lf 24696946736) (lf 114360215437320) (lf 24696946736) (lf 24696946736)) (node (lf 85771235688476) (lf 7969876235535350530084) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 1630343) (lf 126450682773515) (lf 1071964475802632260) (lf 1630343)) (node (lf 8707709974640019669132) (lf 119852807929908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775720983) (lf 1130525561656688652) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 936831195260567564) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 123154631311456) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 1116992771199942710) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520556818520) (lf 1130534359494672422) (lf 193520556818520) (lf 193520556818520)) (node (lf 3359031) (lf 936845489448812564) (lf 3359031) (lf 3359031))) (node (node (lf 103914386186389) (lf 918820093004709916) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033746499) (lf 8412697187890150195264) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 138004683096174) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424615) (lf 8191327228716233981974) (lf 3424615) (lf 3424615))) (node (node (lf 125355869642914) (lf 1116987273641525292) (lf 125355869642914) (lf 125355869642914)) (node (lf 12249124504285601153092) (lf 125351439925334) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2056419) (lf 101166881308680) (lf 2056419) (lf 2056419)) (node (lf 94567060275244) (lf 8781442903887011250214) (lf 94567060275244) (lf 94567060275244)))) (node (node (node (lf 42334217805837) (lf 1035933474257109003) (lf 130857454469230) (lf 42334217805837)) (node (lf 16040468655) (lf 1117018059967332404) (lf 16040468655) (lf 16040468655)) (node (lf 8120967257) (lf 1130493676490096662) (lf 8120967257) (lf 8120967257)) (node (lf 3293453) (lf 828755799320117260) (lf 3293453) (lf 3293453))) (node (node (lf 3556941829) (lf 774704904928591900) (lf 3556941829) (lf 3556941829)) (node (lf 34638576050203) (lf 7114129466) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806339) (lf 1130514568956166192) (lf 6778806339) (lf 6778806339)) (node (lf 3408193) (lf 127557308678164) (lf 3408193) (lf 3408193))) (node (node (lf 1826975) (lf 9150611967044938924060) (lf 1826975) (lf 1826975)) (node (lf 97926681079912863791333380) (lf 119852807929928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13355929156955920744490) (lf 882786895388639240) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3252619) (lf 999900282681540634) (lf 3252619) (lf 3252619))) (node (node (lf 8486322024707295297670) (lf 981879283881033772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062963875027697860) (lf 9150621011627589025888) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 974935) (lf 130854232637448) (lf 974935) (lf 974935)) (node (lf 105557411659787) (lf 972891879862108198) (lf 105557411659787) (lf 105557411659787)))))) (node (node (node (node (node (lf 155659) (lf 112159514787892) (lf 1071984265803972646) (lf 155659)) (node (lf 162730942447652) (lf 1026915280154820652) (lf 162730942447652) (lf 162730942447652)) (node (lf 1695823) (lf 16845283336) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 114362363183112) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293049477) (lf 9060401224) (lf 7969885260326791331908) (lf 95118293049477)) (node (lf 16040452263) (lf 918834384642457654) (lf 16040452263) (lf 16040452263)) (node (lf 52233044189259) (lf 1130507970141470742) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293455) (lf 8191120057635816423436) (lf 3293455) (lf 3293455))) (node (node (lf 5838921751) (lf 85767678754844) (lf 5838921751) (lf 5838921751)) (node (lf 1414162721943142426) (lf 112157300195386) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007363) (lf 1130534360165761072) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 8781650059574266019860) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 94561892728876) (lf 14966579351) (lf 14966579351)) (node (lf 13758931077) (lf 136347495612488) (lf 13758931077) (lf 13758931077)) (node (lf 7315742765) (lf 693636807732150280) (lf 7315742765) (lf 7315742765)) (node (lf 3473785) (lf 828753601907441700) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597579) (lf 100059450884107) (lf 127555698294832) (lf 1597579)) (node (lf 26941055131661) (lf 123151745237044) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 138000118136840) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410315186360) (lf 999917870841004040) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1187975) (lf 112157300195339) (lf 1071971073811923014) (lf 1187975)) (node (lf 105564995944592) (lf 100061330079798) (lf 105564995944592) (lf 105564995944592)) (node (lf 1126020317460381850) (lf 138002669191194) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3473693) (lf 5682272796012252938260) (lf 3473693) (lf 3473693))) (node (node (lf 50029725442067) (lf 918820090991296540) (lf 50029725442067) (lf 50029725442067)) (node (lf 105565935550638) (lf 1117015860944044090) (lf 105565935550638) (lf 105565935550638)) (node (lf 1062977070778040516) (lf 999903578733396030) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3391821) (lf 828755799991205910) (lf 3391821) (lf 3391821))) (node (node (lf 2617548835) (lf 8412535047308448284716) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 1026932871938097228) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960551) (lf 114359544266760) (lf 7449960551) (lf 7449960551)) (node (lf 3473791) (lf 1044931881579446308) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11074183301) (lf 112159514787898) (lf 114361961480254) (lf 11074183301)) (node (lf 103915728511141) (lf 125351037042740) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569875) (lf 1130488178260787212) (lf 14698569875) (lf 14698569875)) (node (lf 7986733119) (lf 7453151215494289850380) (lf 7986733119) (lf 7986733119))) (node (node (lf 3288473613) (lf 1008926169741606923) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 100062672371766) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195679) (lf 1130496976098770982) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375405) (lf 6493992585651732906004) (lf 3375405) (lf 3375405))) (node (node (lf 15944730714125) (lf 981870486714122268) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171377) (lf 8412634137495366893632) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777063) (lf 138003206504536) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473761) (lf 936856484699471894) (lf 3473761) (lf 3473761))) (node (node (lf 8338730055520019054755) (lf 8412580083304722071596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416455883) (lf 1117004865827848268) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 101166210138120) (lf 974947) (lf 974947)) (node (lf 1035913683047514123) (lf 8191327236412815376420) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 598025) (lf 136347495383051) (lf 1071965575314260038) (lf 598025)) (node (lf 4228259887) (lf 136347495612468) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151126) (lf 1130494775867523092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293443) (lf 828747003226963980) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 1117019159478976523) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 1008911876090232890) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345490641) (lf 1130512369530224682) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 127555698065428) (lf 3391803) (lf 3391803))) (node (node (lf 846763051944411276) (lf 1035913683047989276) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161584323) (lf 9150611986836148224064) (lf 14161584323) (lf 14161584323)) (node (lf 136355080093924) (lf 882782497342062600) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457387) (lf 6493992588950267789338) (lf 3457387) (lf 3457387))) (node (node (lf 1368103) (lf 918828889097732140) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601103884) (lf 8412724223781565628506) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1728691) (lf 972874282441244680) (lf 1728691) (lf 1728691)) (node (lf 981879282806915083) (lf 114361558679590) (lf 981879282806915083) (lf 981879282806915083))))) (node (node (node (node (lf 548899) (lf 119852807651339) (lf 1044931881982099498) (lf 548899)) (node (lf 1400875) (lf 100060390408244) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 138000118751274) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583256) (lf 114362497417224) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6346382602072256233604) (lf 123154362794056) (lf 972891881875374148) (lf 6346382602072256233604)) (node (lf 3288702993) (lf 1035927976698921014) (lf 3288702993) (lf 3288702993)) (node (lf 50033349713947) (lf 1130525562327777302) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 7969786150348663422988) (lf 3293463) (lf 3293463))) (node (node (lf 100065692762246) (lf 1035913683047710748) (lf 100065692762246) (lf 100065692762246)) (node (lf 105565801250972) (lf 125351037157434) (lf 105565801250972) (lf 105565801250972)) (node (lf 13134604257418382426148) (lf 13960151157) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3260743) (lf 6272631657866327261206) (lf 3260743) (lf 3260743))) (node (node (lf 15101075615) (lf 94563771777068) (lf 15101075615) (lf 15101075615)) (node (lf 1630279) (lf 119853881704520) (lf 1630279) (lf 1630279)) (node (lf 7315693645) (lf 792716001010696200) (lf 7315693645) (lf 7315693645)) (node (lf 3219847) (lf 7969741127546529169444) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 100064886849590) (lf 7969876242132420296752) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 918839882200645684) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912791199888) (lf 138001863180296) (lf 114912791199888) (lf 114912791199888)) (node (lf 2056411) (lf 1071978764487606280) (lf 2056411) (lf 2056411))) (node (node (lf 1302667) (lf 119856096297046) (lf 1071984267951456326) (lf 1302667)) (node (lf 3557187619) (lf 1035927976699035702) (lf 3557187619) (lf 3557187619)) (node (lf 6241869853) (lf 1130534358689366042) (lf 6241869853) (lf 6241869853)) (node (lf 3227943) (lf 6493929535256949604372) (lf 3227943) (lf 3227943))) (node (node (lf 85232590831888008332066826) (lf 1035913683047759900) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015575691422) (lf 1117019159478976570) (lf 105015575691422) (lf 105015575691422)) (node (lf 1062977070777794724) (lf 138002669535300) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3424599) (lf 936845489583030294) (lf 3424599) (lf 3424599))) (node (node (lf 6644097059) (lf 94563771826220) (lf 6644097059) (lf 6644097059)) (node (lf 48933166948361) (lf 8265123241897275113548) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407076245678) (lf 765702099425329160) (lf 131407076245678) (lf 131407076245678)) (node (lf 85765396856843) (lf 114361558663204) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 1105927) (lf 119855827861562) (lf 1071961177267748926) (lf 1105927)) (node (lf 130304007577741) (lf 112155958018100) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564237461) (lf 1130500272888872972) (lf 14564237461) (lf 14564237461)) (node (lf 210014640521278) (lf 1044916486805815308) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14026940557) (lf 1035947767908483083) (lf 14026940557) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 981884781439172662) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926708908190) (lf 1130511269750145062) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522861) (lf 6494001592850987663380) (lf 3522861) (lf 3522861))) (node (node (lf 1279072873654468628) (lf 85769021095964) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 141300197695665) (lf 981890277923536960) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526599) (lf 16846225616) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375461) (lf 8191246163922941165590) (lf 3375461) (lf 3375461))) (node (node (lf 6778363941) (lf 918828887084433452) (lf 6778363941) (lf 6778363941)) (node (lf 981897982156300426) (lf 119853881704534) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 811059) (lf 114360349671432) (lf 811059) (lf 811059)) (node (lf 94561490010123) (lf 828755801064947750) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 352267) (lf 918839882200645643) (lf 122059750834270) (lf 352267)) (node (lf 7449468971) (lf 119853881704500) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769431) (lf 1130507970007253012) (lf 66526963769431) (lf 66526963769431)) (node (lf 3514795) (lf 8781343810401557757964) (lf 3514795) (lf 3514795))) (node (node (lf 14161207443) (lf 774704901304713244) (lf 14161207443) (lf 14161207443)) (node (lf 12886417590) (lf 1116998268757737530) (lf 12886417590) (lf 12886417590)) (node (lf 15101272273) (lf 1130525563669954602) (lf 15101272273) (lf 15101272273)) (node (lf 3522875) (lf 7969885233938512265236) (lf 3522875) (lf 3522875))) (node (node (lf 6375596059) (lf 8412697168098940895260) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 112155958018120) (lf 15235342531) (lf 15235342531)) (node (lf 59930564976683) (lf 675621309442588680) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375473) (lf 828755800259641370) (lf 3375473) (lf 3375473))) (node (node (lf 127005338427555) (lf 1026915279752052780) (lf 127005338427555) (lf 127005338427555)) (node (lf 130305886871749) (lf 1026940568922259546) (lf 130305886871749) (lf 130305886871749)) (node (lf 958517) (lf 107764488110088) (lf 958517) (lf 958517)) (node (lf 1035922481624170540) (lf 1071957877524906022) (lf 1035922481624170540) (lf 1035922481624170540))))) (node (node (node (node (lf 1204357) (lf 125351036878859) (lf 999900283755282474) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 1008906378532012084) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448519) (lf 138004682154094) (lf 14027448519) (lf 14027448519)) (node (lf 136905775456473) (lf 1071965570347876360) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7527046286980775231620) (lf 9060565064) (lf 1044953873959813188) (lf 7527046286980775231620)) (node (lf 532529) (lf 7527136373262611120182) (lf 532529) (lf 532529)) (node (lf 12765561280206010400794) (lf 765696606900404250) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162395) (lf 1071957875780075532) (lf 3162395) (lf 3162395))) (node (node (lf 5972877333) (lf 819740898920677404) (lf 5972877333) (lf 5972877333)) (node (lf 4362592311) (lf 1008926169741606970) (lf 4362592311) (lf 4362592311)) (node (lf 128108474425541) (lf 16846225592) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457353) (lf 8191093041535610290198) (lf 3457353) (lf 3457353))) (node (node (lf 15101075601) (lf 1035922479140732972) (lf 15101075601) (lf 15101075601)) (node (lf 98530627489893313900199942) (lf 123152416637000) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676909) (lf 891795194289242120) (lf 15906676909) (lf 15906676909)) (node (lf 3441021) (lf 7453250307880231714852) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630585349) (lf 1008906381418037302) (lf 8191246178216592326704) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 1026926274868150324) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 138003205521416) (lf 1728595) (lf 1728595)) (node (lf 2056429) (lf 6051198665889813790732) (lf 2056429) (lf 2056429))) (node (node (lf 1433735) (lf 125351037157387) (lf 127557846040664) (lf 1433735)) (node (lf 12282388627) (lf 8043699250522946633782) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 138001058660388) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 7453160227091591118868) (lf 3408169) (lf 3408169))) (node (node (lf 120407194837147) (lf 864776896133988380) (lf 120407194837147) (lf 120407194837147)) (node (lf 21475369008) (lf 981890277923422272) (lf 21475369008) (lf 21475369008)) (node (lf 13208400242012121219142) (lf 1130514570432561222) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3440987) (lf 891813891356016662) (lf 3440987) (lf 3440987))) (node (node (lf 11476967587) (lf 1035922479140782124) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 9150566957436944203852) (lf 1663051) (lf 1663051)) (node (lf 24696963180) (lf 882795691481792520) (lf 24696963180) (lf 24696963180)) (node (lf 85771235573788) (lf 1071957877390688292) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 581639) (lf 125351036928011) (lf 972885284000301124) (lf 581639)) (node (lf 8707709976289488486564) (lf 1035940071326974004) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14094467220) (lf 1130512367516958732) (lf 14094467220) (lf 14094467220)) (node (lf 17248821441) (lf 6493929530858903093260) (lf 17248821441) (lf 17248821441))) (node (node (lf 1204243) (lf 1117012563684425818) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 1008906379203444790) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457348696) (lf 1130522264866586662) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473717) (lf 7969741118750436147220) (lf 3473717) (lf 3473717))) (node (node (lf 10537361549) (lf 8265060165114212745244) (lf 10537361549) (lf 10537361549)) (node (lf 1597507) (lf 105560230510656) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 1130534362850115672) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539301) (lf 972891878788366358) (lf 3539301) (lf 3539301))) (node (node (lf 125905692565667) (lf 1026915279751938092) (lf 125905692565667) (lf 125905692565667)) (node (lf 51132458688581) (lf 123152416637014) (lf 51132458688581) (lf 51132458688581)) (node (lf 2023651) (lf 792726996127137800) (lf 2023651) (lf 2023651)) (node (lf 94567328596012) (lf 936845490656772134) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 1400971) (lf 981890277923356683) (lf 127557845844056) (lf 1400971)) (node (lf 11879702699) (lf 123152416636980) (lf 11879702699) (lf 11879702699)) (node (lf 8120901719) (lf 1130525562193559572) (lf 8120901719) (lf 8120901719)) (node (lf 3195149) (lf 1044925282898968588) (lf 3195149) (lf 3195149))) (node (node (lf 1220629) (lf 8043555121041219354652) (lf 1220629) (lf 1220629)) (node (lf 16644571321) (lf 123151745351738) (lf 16644571321) (lf 16644571321)) (node (lf 1859683) (lf 1130507971886301232) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 1044946174157078548) (lf 3309887) (lf 3309887))) (node (node (lf 1302683) (lf 1008892085552283676) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 1035940071326974024) (lf 1613893) (lf 1613893)) (node (lf 13355938164705535475786) (lf 792714901499052040) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3482023) (lf 909828290133966874) (lf 3482023) (lf 3482023))) (node (node (lf 1035923583015338118) (lf 8265123224305089069100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724033677) (lf 1117012562409242714) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147479) (lf 118759604551688) (lf 8121147479) (lf 8121147479)) (node (lf 100064886702132) (lf 936857585284857894) (lf 100064886702132) (lf 100064886702132))))) (node (node (node (node (lf 1335431) (lf 7113965579) (lf 891813893100847152) (lf 1335431)) (node (lf 94569476931722) (lf 1116992771199516724) (lf 94569476931722) (lf 94569476931722)) (node (lf 14966972619) (lf 137999044263944) (lf 14966972619) (lf 14966972619)) (node (lf 141303956185273) (lf 118761215164424) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 253963) (lf 981896874993221643) (lf 1044946177512521798) (lf 253963)) (node (lf 105564995961004) (lf 8486367065097252634678) (lf 105564995961004) (lf 105564995961004)) (node (lf 120410684874907) (lf 1130507970409906202) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 936859782563315724) (lf 3293467) (lf 3293467))) (node (node (lf 1261056275651919880) (lf 8264961085922410414108) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 96111964126363120197550110) (lf 1117012562409111610) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 130307766132933) (lf 1130512370872401982) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260747) (lf 936839992024809494) (lf 3260747) (lf 3260747))) (node (node (lf 1008911880251736208) (lf 7527091331768779194412) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 113263053914246) (lf 126450951569480) (lf 113263053914246) (lf 113263053914246)) (node (lf 7449960551) (lf 127553415331848) (lf 7449960551) (lf 7449960551)) (node (lf 3359103) (lf 7010555471708161441828) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630683653) (lf 105557411708939) (lf 127557308907568) (lf 4630683653)) (node (lf 130304007577771) (lf 112155286896692) (lf 130304007577771) (lf 130304007577771)) (node (lf 1794259) (lf 138004682096648) (lf 1794259) (lf 1794259)) (node (lf 1941693) (lf 828743704692031500) (lf 1941693) (lf 1941693))) (node (node (lf 1695919) (lf 7114244107) (lf 1071984269159415896) (lf 1695919)) (node (lf 11363716796102272647188) (lf 981884780365398070) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6376087639) (lf 1130514568150859812) (lf 6376087639) (lf 6376087639)) (node (lf 3195179) (lf 8781325800401094754324) (lf 3195179) (lf 3195179))) (node (node (lf 981871590655615114) (lf 864776897476165660) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12953575609) (lf 105560230395968) (lf 12953575609) (lf 12953575609)) (node (lf 128108608643271) (lf 138002669584458) (lf 128108608643271) (lf 128108608643271)) (node (lf 3318163) (lf 127555698081814) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 7527136367765052981292) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 1026932872340865100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974965) (lf 972867685371379720) (lf 974965) (lf 974965)) (node (lf 85771235803164) (lf 936857585150640164) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 73733) (lf 126453166161978) (lf 114362498351174) (lf 73733)) (node (lf 8707709976289488437388) (lf 123151745466420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106488855) (lf 1130534357749841932) (lf 48934106488855) (lf 48934106488855)) (node (lf 3219847) (lf 6051225687487578062860) (lf 3219847) (lf 3219847))) (node (node (lf 3422773267) (lf 1117015861950873696) (lf 3422773267) (lf 3422773267)) (node (lf 135802505322663) (lf 105557948629050) (lf 135802505322663) (lf 135802505322663)) (node (lf 193520556802136) (lf 1130500274902138922) (lf 193520556802136) (lf 193520556802136)) (node (lf 3408183) (lf 7969786154746709934100) (lf 3408183) (lf 3408183))) (node (node (lf 10537312397) (lf 9150503880653881835548) (lf 10537312397) (lf 10537312397)) (node (lf 5570650179) (lf 8486484164185122619456) (lf 5570650179) (lf 5570650179)) (node (lf 136904835916005) (lf 666609712007053320) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457383) (lf 8781623039076013375510) (lf 3457383) (lf 3457383))) (node (node (lf 1026915284114751620) (lf 8043699245025388494892) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249052438445024641036) (lf 1117018059967332438) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2056403) (lf 855780690384781320) (lf 2056403) (lf 2056403)) (node (lf 94567328710700) (lf 855785095410728998) (lf 94567328710700) (lf 94567328710700)))) (node (node (node (lf 80999653353768227677749252) (lf 105560230330379) (lf 7969876249829001691198) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 126450951569460) (lf 11745452199) (lf 11745452199)) (node (lf 8120901705) (lf 1130494776001740822) (lf 8120901705) (lf 8120901705)) (node (lf 3162383) (lf 7010528436916257636364) (lf 3162383) (lf 3162383))) (node (node (lf 10537312403) (lf 9150359765465805717532) (lf 10537312403) (lf 10537312403)) (node (lf 32439015923739) (lf 136347495497786) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 138002669371440) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 8191327227616722354196) (lf 3440961) (lf 3440961))) (node (node (lf 10671579287) (lf 1035913683316555804) (lf 10671579287) (lf 10671579287)) (node (lf 13758931139) (lf 123151745466440) (lf 13758931139) (lf 13758931139)) (node (lf 1941613) (lf 891794094777597960) (lf 1941613) (lf 1941613)) (node (lf 3375481) (lf 1044943975536443418) (lf 3375481) (lf 3375481))) (node (node (lf 3288653861) (lf 9150566939844758159404) (lf 3288653861) (lf 3288653861)) (node (lf 936861435992506508) (lf 1117015860944126048) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974903) (lf 114361960480776) (lf 974903) (lf 974903)) (node (lf 9060286516) (lf 999913477626380326) (lf 9060286516) (lf 9060286516)))))))
set_option maxRecDepth 524288 in
private def p35735 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc317911aa3c7057c0cc51e186ba11841ce51df8c5e134a8eed175050200a411051db832a133a8ecc62f081a10448e2ccfd226a33ea8e1c57306ba12341e2519580ea465268bd1351a75314668b91b5233a47146288ce09a17035c06e86b1193131468ec83291a2e47148da828502f60cbc16182dd18a2321402d91c302d6037402980c7044e09bc03791db23ba030420380a30d06198c34581091a22106420b8d1508c2342a8eec0d31a21476e03c87f30ae634328e1cc9d22ea005c01481db238547668e28cf4a39301e420a80c0a38b0a148d34d17850a016c8e281b5239205ec68b51d78efa1a2a8dfc68b0efa1a0a68bc285019647140da8073237e016c194832f01820b0c16e91bb23aa07dc8eb8c9d19ea345c13484070a9a321402980dd23b203240518d0b0d06198c345810908c2344420c8d14a3b318bc6188c27186a105420c81a3186630ec2b98461179d475e642816b19394756036806f1931474e0648c34a38b05ec8e251d1993205ac64051cf80e6057c8c951cd88c204228e5c28500b6472616981f4a38f1db434e51c5850a0cbc16991c3996e470667a8205185532ee65d8c21075632f28dfc1bd044146f6298839ca36707445e95185867a46061698326865305ec8c28329187e46cc8c0819902be31e468d811505aa32428ddc15723590ca619491b9a35e46d28dbc78f0d3146d631c863704b6097c03b8281236146ce19486390c6e029405480ab06560a6c065825b04be46c60db82208e3f0fb46a94665883e134a002c12f0d321a7432f86650d021c7c0518005077d46be0bd827b06820caa194c3291a3546b631791a980ea04fa194c329234f05ec19f832a8d6306048ba4329a33202ac058919d19e60ca413d8d07044a33141138c5f0086023c16a8c9102be469a346c68d0eda1ac28d3cc79022a30fa194d1a91a360cf4683817b0652077466281ff19ba469c8d5c2d3065d46a60bd832b234f0ca4142827b19ba341c0ff81dd198946963d0877aa33b01dc8ce511b87da0f3a359c079223519a633486b2a3471e8c8d0c7950ec5467e35980a30cd21a1a8cac62f23294676140821c83cb43f46ad41dd83ba00640f2519b85aa466619f8326a32f01d48cac0eb0285464e020808ea32318bc207840b231f34f489a8d42a31b461c662518b815202ac197518980b60a148c3c1b503e90ca61949185864e460619f8d1a865335748c083290c46346a8c1c05b050a06d40fb47758b7219b63368774a30346044ee8067187d4606194846b062219ca86bc539040616e2339c5f30c9a194686b860e8653357419486730ca22832339c6350baa456c314855f0ce626f414b8d0722ff09ec88846738ce6354a8bec05d06c60e8a339cd570c6e17743398d3d00ba43fc1d1852d22f7006c01681da8ce70eb461f46518c5e0ca44ff83110b0216dc3b786730f3e194425f89f4a2f319348bbc79f0ce61e463c88632a2eb18bc8b9c07502850ca61888328a2e3108c269516f825232ba86cc5f321b10e861b1863521fe0e8421184f4865317cc8b74327865202ec193516f8c9a1e7c339877f182e18428b6c0bd06551b8e23c91388ce319c4371515386061b94339877f0c2107068a986e4837f06fc0e085e8a2d712cc26c51698bea183a8b3c129029d45962f9864ea2c71e04369c7950da545861458332a2bf18041c98464a2bb10fc229515b8c1219541768628a2b306e401751578ce61bea8aac5ff0c9d1b763d086dc8dab02fc268466b8daa0cd433586fea2a71e843685151857a06ee31981bb0da91a5608382cc8cdf19bc34a514f80ce11d46cd514d8726019c6f847338f421cca8a5c66b0dc20b32396c7a10e591a9635291498f0a1b528a3c60508e2041c233514584fe086a8a1c595070a0ff28a0c4810ca6189289fc64b227b16dc89dc79f0f421dba89cc60f086b135c3c187850e8910b621680ad086944de0738102a2170dac885513580f210741b583d2a267038c08151318ca618b2897c10300520782896c3090c8144ae05680bd033544a602e839e8e1f1c3c3b6868ca24f017420e83a10a7f14fc2a485e8a24b02cc05c802ea24717b428a91218c661d4c0ddc7850f2d06e60dc81bb0bd1447e02e841d073d447603c8c3b2237107c1e94ef1884e030275eceff1d7a117c778511982fa132a88bc6070c55136e25d84da8347121487e9104833b068c054819ca22b13a4889c41908654446068910f869a0a92886c27d0b65442e03c841d079544262798640a20f139c32051059866123461d510382fa06640cd91018cae190287cc07906ca43e287fc417099b01741b183a08993133405e84c8a1fb05f487dc4e90832133a87cc3e9082a0f2a87bc417073d43d631983330f261e5437e46138bf211f430950f3861a1902878c5df21df0c2c32050ed895a0eec2c284910c661ccc875c7a10f2143a6141821ca1cf17ac308850f21cb1e043a8c7950ea1438e11990e18c661b343bb8798a1bf177c86ec5990c8113062608499081a192a86dc4ab09254366308864d21af1dfc86ac7a10f3d434e2f585f708ee184a868c5e30bb215642aa828703e9433e2f584790c2943362f585f90c25432e2208443005d43262c682930b79431e0de827f03f9431625584b908721242861d0c3154e11e456050c388de11cc555460f8bd6183a1d8c3930761) (ReplayFast.packedGroup 6 0x476e372883d0c5e2b3c91c9241183e05dc09f819515ae12ec2648c3aa33718bc8cd807501ca05540a0483b863220ea8cdccb918f6307c08c8c9d195232b431182f299730164071810e90c332e48cd8c7b23b632ac0c388610221476e31791db1639493613e9208a337465465c86e5233603948ba80bb017a060c6478649243b16c4648519b997246542ef845323360bcc642519b8c5e2c742408b130992466a67ac279230d32e6548810716251b963728cf5193e3424177834d145218e431b8cf724ca05dc8dd8cb904be07344dc4cf5864e49340c0832f050a09ec8cc926d199633d40ff8cb6a3b712fc58946e5a4ae1b940e4809f14391b96372925324ae476c92c8181065e0a04550833d0c7218dc12b8a1d135217bc15681cd24394966550833d24b20a14144926919ad49663178acf065e062492c8caaa3b71b949299257154232740c0925b065e02fc8ed46e59a12495c50e8c11248e495c2ee8637055a0c0c37287a10da21dfc15d82bd0392074456c852924ce2b7431181171a49499e2f98610a4af494c15992570392499c1938c11243a28ea933d25724ce3424936cc9d02f646bc35891bb0052005c8da81daa4d7157c2ab52699936080c60f5267867e495c64f9265069a33da932c0750c7218bc31b828b02ee050c8dd8029002e076c12d8c2d0442080c13f8ccc99af335c664525f8f4649763ca8734a4af17fc159925f24ae17bc18186e50dd21bbc3d087850e0e1b4437087ab05760b2c0e881eb24ca49743275265a2aa177431b926524c618bc5f984bf17c149963178bef097e2f72931c55f0a51495e930915524ae1e8a930c62f14de12fc532525f8bfe17ac308878124af1e54373921ea4a7495c1599252a4bb18bc5fb84bf17c9496e3178acf24b312fc5635257943a495615692538606494637287a10df6493e14b8332a49b0cfc64e524b8f0a1e0a924c6870145491e64f9195190d32166429245a32a3272921c4670c9e1cc6398874b0f5148ee2f782ad057948e6198923b2471490691d8aeca47f325464f85e10baa31ec17582c724762a4291ec33d193948ee18c83151541455e19991570dc948e618b8a90a46f17f425e864ea46b0ab415d52339a421034696523180ea087c10e8029017645d2917c20f069a46ec32d8c4f045632d2916c177237546560bf9194a43f0acc18c8302a39f032c8e752158512482620d85b0a3a71e843cf9164a2a717ac15691529a9f32642b98ca4807f0a2c6a78c51007e474a6a7c03f1a9e474e6658203185544168828c1e9a9f0a242d685470b62106c6a751cd884e16c2685c41b018102860298cef19ce342c0b991cc807f0a2c01f80a119ad130e14484c3065d4746207840b243d466e25f8c8ea327061416a832ea23b0a242d84cb381ca1ac2331c1b503b5197e05480af2325027e2f7809e898702f42d8412b880e16c201fc03f01430a248d3409f855a487201fc0a1013e05a41328055233a18bc32f89fd1372080c912812b0986309c61e8c1f035645d410a8029002e00ac06b80e50d82077c88e8c1b0efa148c6198661185e0d6c01f80108cbf168419440a18516028232dccb3241231320d1c62f19d244d467340a199ae0ca48cd82690c5e05ec8d3833f015602c405f8281033205140508663236a02348dd83cf0cb6197c06491d3184e307c0d18573052a2d8232fd1d52459196e8ea8ca5191630cc06e80c90cbd0286317809d01421034209841123ba485432d867523a234fc87e8d40a3a318bc1e7921107aa00c40404663867e0c9c16191a7050202fc058805504d218bc8e883b707a6485c01586b123aa028c34186630d5e080c61391dd245706ac29a81eca3a347441018c32a41b1df435751d1828a469c14080bf02f6466c02a826900e248ac8dd91d10ae64834916c203183a307c06e865ea41b18bc06491d3183e068c14789fc8cbf015431780a30d02080c32f8c1f09a61a64882812ea3a33204685920d23a148ae038814502f60154134922701461a0432f86bf2456320468591d102aa48a2915c07104d206ac2b98203042a089c60c5229990231a408a8c26a44f03240638c18a44b07fc1018c20996708bc1138cb2a4470164088521580aa09a433f80a3081a104410191dd8c5e30cc89a8c3099af466c62891dd242a18bc63f8cd702e6336487e8cd4a3bb01a4036806f192a331c0c091dca42b03246114cd798a231fc90a8329244209a4317817b234e0cfc05580bf064e0b0c8df84d30342336422e8cd709de3352910c62f081a104490fccd3226a33428dfc053014646fc084521581ae037490a521d85760704181521b8f421b9290cc0d309de068290bc0c9018e474c88d8c18a42b1ac464a5213817a0cba908c62f00f244d41e78c5707da34e2907c5ef0576458c30851d180e218bc8e88c9901461a0432f8699025e12342698ceea41b46740648c26a3b718bc64e91db1a29482e22e8bcea413089462451dba3b646b2903c5e10baa05ec8d382e7065d481666985351a6d43ae2e9863321d61dea901d1770c9d480686a874ea3ff34e48fb8d4aa34b174c8d2874ea3fb033c8fdc043011d47e63c786bea3ef108c8ef51f58cfe1e3433a51f38b422cb288dc415223547c620684111a6d47be33191ed8d06028a8f5c0a307321a0c8f4c77d0e19479e02a805719a147960d28220a237)) (q (ReplayFast.packedGroup 6 0x1a043c786990d7e1c6c10c8217001e002c0d981b10446089c11483c1025a43ac1ea8145012a30228ded1cb23aa05a4699c17d193e30446968ce31a5205e46998c8701460374340878f0d321afc38d91bd0ae612341e2835f025e0f0c007813306c212d4321821505fe08a487551bd82d234cc05186830efa1c343178d21237a44d41618d1f255b11848df51f1a3e234f42048d42a52334a40c38c86a51b446c6905283a52e099c671521d9a06151467d4d338c5e102c2078d211a2f44d468f4d099a1209cc13a8ccc9a1333741388d2c996f345c6a04a89a51a34ca48ac64919c520ae29a928c8d0f15cc58e424982f2092405e80bb243a09240be8c8f017619249038c86849317842ea810525224a0c684831105d60b1c138817702d202f40288203040224549548c9d1936324c1a68c6d049220ac3438c98922b080410182c702fa24549568d15069a340248ac0bb15120bf43798cb7069a4a8c09484bb122a063454e4cb799c231b465b4a898c5e2a245454d09a5224abc1018d0919ee0d3495852b38ae6338a941d28306624a4408280bb0406481c958c0a901760a9467b52af820a02ec903528386624a4408285e10baa0c44175928302fa4ab605480bb04060a9468052ab8446084a954c17d19554a0e1639282a54f13bc2195283a5060c54544c4bf15114a9618b8a88a5430c5c9415291817602f49509290a54718bc54d831915c94a860be8cd901760414903864919994a7e0238102a53b0bf418f529b817a02ec2d8529999e631b4662529784da098c67b5295817a02ec204840d1a76356c2a9c5530b694a4e2b98d40a52316c466e51d18c5e4742947c27519e532ee05e80af00a218bc65f913507a632f41ab836508c232ec1cb51bd817a02ec05a80af0c5e348489a83d31a3e00b41ab8461237a07f28c3c0bb016a461a8c6c2c3017602d48c6528d87560e62945c53103ed4a2619882a4a50f02f405d85470b694a162099190a50718bc18a8a8aa5031924679527f8eda1bd28d8c0bb054944361988223053932d667b82c71905092606180c5188e0d3412482a68d8b1cfc36246f3996a337c03b91b08d0f06ac343831f05fa19249338cae8d0f1bcc37b877d0e7e1abc34381ed014614c4209910d232149ee93d8cae98db06dc636410f80b2043a93ec059030e043293dc2fd19e549d602c80e324e949e60db825aa4ef016493ac17902191c4637c8710a4df01cc11e821ca4cf09f42d8513382be44ca8fad1f50145498634080a2a45f337c17e8cf6a39701dc92c51c1a4ae0cda636c0770476087a632c1b523951e7e08a8c6c8f070bf41094735895610e425c84928d63034435846e780b633d2360c18104f60caa358d1950bc217548d7925b05d5130605d8c62863b01bc109413f8dca302c18e813e8877081c35d8786863b465403a86390bc2175431b8177237646e418e82e4839717ac933413f981646540e5843b18fa01d43178177027e055408a8c648877302c372843b03b646542f085d5005206d435882ea887b0a3419b443b80ea18bc00b817702850c76175925904b603441a6925a86370c5419941cb887a17ac93387830f0a1bfc10281c91816465403a86e502ee13048ba91bb0052470491881cb039a0cdc51d922f069a337a0e5cc0b00ea07240bb91bb22ea00a48e0862f087a17ac933877f0f421e7c3c087950e6a1b9c2f9803500a226644fe87f11372072c1568303060e0c7418d821500c210ea21ec2050392302c8ca80750dca05dc8ba91bb0052130436081cd238226e4506843d05da272a8e0c6390c6e097c12e915784ee0882360c6e5150628a493082ed14760cdc18a86fd0e0a1e5438386e70f560c0c2e5864e898317842ea82e5235e470221ec31522ad10ee36086bf0efa1e3c33086810146130421d843d002149a612b825d019a496a8abc2ad013e0c0c1029156a47f1e8c91ec7950dcd32a63b686c298c702a41524c0b983e32746548cad1816318c311923d16262f949378a64a47b32b464e8c630c46120c033862f09ca32ac25f8b8e98c748f464d8205192632b46548c63008e080c64a81b503c2148c2ef8450a47b307c91f923d247e1b942f085d524d249ce1a682e4a4df0ab415e86db0e0e1e2c9335269a47e1b942f085d524de0d34171523f8dca49a48d7923f24de17842ea82e3195a49c631182f6a4df1b9416b8c9ca47f46bc91f827924db03441525269a35e49a21cfc05d082e0d8c1cf5269995a32a463185df193e034492d8c95247e080413880e31926011c0818451028a148c0ee81e10446092411d81a5188e32648ea80c50062085403f867d8d8a1cfc33e5265819a092414e525b84f20a928fdc073019a09248fd5257a4961bfa654cc9d183e495c17b811b1952188c6565257a4ae307a92cc1bd04fe088292bc6e5193a045463d82d7069a494e64a82031935199e36280110e7e199a920cc8f0c92324291cc27903e9476e308919b8c661e043ca879290c30e14296483b8dae1aee3bb86ba8dcb1b94430831923b620f43178acf23361b94430883b247249049298c6302ee45d409f8029032a31b456b834d097631ac63b8203099e319c05f81f4a4a71b9443091db107648e49208115190a0d349298c7b02f20442929c83d0c5e2b3c8ca817722ea320c09f80290406065463f8ad703ea12ec05f84cf191d) (q (ReplayFast.packedGroup 6 0x14401a81a90cce0862114c24902ee02f405d862f04520e6c65191350aa64ae21cdc22902ee09248e591d502d202f405d80511a8e05e40bd817d18fa31dc05186810f1e1a6435f871b2482154c8c3812f237a0e6a8c3c62f248244d48c691c32322037409982fd05fe30446948d210ae60f141e1800f06be0d8425a8643230e08528e1cc91238634b2920cc8919ce347c8e1c0dd05fa04ca8dec12f0262037417e8c86a323321c64583bd0789463e3249292a31b4b2467146898d12028a6a3c22902ee09248e591d502d202f405d80510c5e05e40bd817d18aa31f45448c7705fa028c340878f0d321afc38d929b197644d467a8d2f1a8e03740964d47982a34ce3248d40982b12bc17e8573091a123c1de821704320f0460a8645231934be647848d191533d66ad848d18c132ee69e86491a7531f663e826d04de347c2a98d2c98fb472c6718ce70aa64a2a37ad28b0de931de05e80bb0c5e16c49428d3b252a4ac2630c62f231d31563178d1f1a5244d42468d209513068c2468cee845305dc12491cb23aa05a4028929b237a08a46578c99258a09bc051465f8ae634821cdc0dd190108a632f8229253609248e5862f02f634cc6718d2d0736321c2308d210ae612345e746f599c609bc696465f845246f494d81770492472c8ea816900a204140c2929119c634b413780a30d021e3c38d839b238634821cdc1770492472c8ea91bd02d20144114929b1a5a338c13780a3017a02ec05a80af0c5e0f4c94383651a3908a68de929b045205dc12491cb23aa05a405d80b500a20c4494580a30d021e3c34c86bf258a05e40be865f07361bd409692c90016036c06e821318c2088c67a91cf18fa08ac62246f58492472c0bb927b05fa4ada32fd1d50cbe04cc06e92408cbf49ec17e92ae873705140bb8249239647548de816900a24a6c94580a3258a05f40bc8a890d061df438686810f1e1afc34c822902524b241cd865f18ee315465d822304261bd40d48c7c997702f405480af0c5e18dc0478095003601141e983fc98ef47ec62acc770c92317a32fc07b028e31dc3248c78873702d405d80a902d209240bb91cb23aa08a48de929b2516014405192c502f205f4964910d15121a0c3be870d0d021e3c35f8311017a02bc317863719ea0e6c95f92ab25821bd4111865f18aa4a2420046f582ee09248e591d50426085c0d48cc5198615cc65d439b816a02ec12482290622472c0bc8cf5015218e431b807b04ba0e6c0c7829c873718e405a80bb049208a494d831102ee472c8ea91bd02d24a2c0bc8cf50c6e01ec12e80a902fa4b248868a8907360eb46a3844f1a5d0e6e0bb8249239647548de816900a24a6c94580a30d0a1db437a86830efa1c3411480a9017602d495d8531073612fc8c852c9a55e33ca67ac5e10baa33d4963d11105c94b168de929b049205dc05e80bb016a02bc31792b907a64a1c1b28ca0a5870f541e752ab9902311463e865f03524aaa960c0bd015202bc31783cf012231642468c5ca57f09248e5929b251646f4114817723aa05a405480bb016a01240208c4d221a3152944c36507a52a2612491cb25362a2495b8cf295134a6c54492b902ee09248e591d5237a05a4028928b01461a043c786bf05fa4a241098223257d4a2694d8a8925720bf40bb8249239647548de816900a24a2c05186850eda1bd411480a9017602d40d291cb251607d41619289063d4afe11492bd815202ec15052bb83f60a741618331063d443602880a30d0a1db437a86830efa1c34340878f0d7e0eac1ac83990a6207dc0fd81a50586084c886831e98ef323c63b8c5d01ba051c09652b98492472c0bb92b5827e4aa66a78caea51f316462f848d078b15cc1e2528b84da4a3a544d1bd253605dc12491cb23aa05a405e80bb016a02bc028862f076e0f3c1e983e9151233cc6728275250e028a544c02d237a4a6c0bb8249239647540b480bb016a014413680a315124a1c3248d34a50f1a0c3be870d06ae00b402883ab25160e62544c1770492472c8ea91bd02d2014413680a30d061df438680bb016a05f49458a88a37b4a6c208840f02fa356a8c8c0510c5e0e641ae84c9151134ce0be817b1a51340e8c28d14845309241148d3319ee31449438d02a31b06cc0d891878b2643aa1dec26d05fa00340078133077a0862699c2291a0608a412492871a0e05f4209c6491a0108a605e80bb0b6205dc12491cb23aa05a40288c51250634cc114824923963144941918d230e1034209518782fa092462891cb250608a48c6817723aa05a402880a30d0a1db437a8649255233bc17e831f0586461c1028cc2a31b05dc12491cb23aa05a4028927b02fa356c8c880a30d0a1db437a831f040a4632114c24923963144941817723aa05a405e80af00a218bc8de8229195e49ec0bc817d1922356c06e919101461a04341878f0efa1a643868133091a350c89a83d31a7a0d5c1b28461072e0eac69a422980a205dc1248c5123964a0c8de91d502d208a495b85730826028c341877d0e1a104c32485a702fa2a2605e80af00a218bc6a0913507a634ec1ab83651511104e3178413256908a68ea8c0b04524ade0be92af8c9233ba114c169015202bc31782fd0c8a192411492af0d7e1e3c34080a3256b10440be8cb6a56344d46a052af851a085a114c62f163a1034245848f0146) (ReplayFast.packedGroup 6 0x3054677857305fa019457e4cd78aba31f629a8b2c982b09dc937468b988e00dc6a0868b1a52305462accd91a06314260ac03715131c2404d827b24820caa345cc47006e356c206806d00a205b413a80a30d021e3c34c86bf0e361a2c8e58cef0ae60bf460a8219001604b2345cc47006e356c206806d02da014413a80a30d021e3c35f8cd90d1633bc2b982fd03560862345c03719b2311c6ad840d00da05b4028827501461a2c384c2031a011a2e03b86810f1e197433f878d0cea00dc036805104ee49bc10e822118ba088c0d2803107734a4403f83b9024f049c0084037988e343401b87090d162a24062928d1a5d2a2601b8c471a1a1c24345837d04de01e4942816f00da014431780a30cfe1e3433a8c5518a233dc6918a891a5d20ae113882a98ab311c01b8d0d0e121a2c04d82790142348c8c28d108d1705bc036868b04f24aec345827918a91a2e63e868b18ab1924942826d00a2028c33f878d0cea341c03c862f1a8e354c544c227082a20ae96192908d17192434547099a1a311c3848a89105603240628d2f04f64ae2415cc471a1a1c24544837d00f218bc05f83d306ca0d5c1309135250a05bc036805101461a0c3be870d105609ec6ab8cf90a6a333a415cc4706fa014462a8ccd10563472544c0790c5e02fc1e9836506ae098489a928502de01b40288a89014631f606286491a8d2a2632486830efa1c3494280511a7a34d41d584bf072d1c266868709151203240628d2f235e4ae2544c037188e1c241be826f0c5e343489a928502de01b402880a30d061df463e8a891aad333e66b8cca95131abc03c862f151243e420a83d306ae168c6674c7d988e4a14036816f006e1c241be826f00a2028c341877d0d5e18bc6869135013602845448d38814301e431780a0951309bc04d805119aa348c0d58535065e0b0c0f64709988e343432487088e3f03342024709a5561a2e31780790136354c050c41501aa33d41e94037988e00dc05091cb251a338a050c03701421a2c1408277199a080c67b468b8142311c01b837d1a1a026c949868b1a1209a4139832b19920cf4665468b8c5e01e4110802d07a20f540db821d0446175489a85dd0aba4a140b7806d00a2028c33f878d0cea4a44699808d0b42168c8f9812912fd0df61948d2c814300dc3178d0d226a311c942816f00da01446798cc719c609cc1be929323de02821bec03719c609ec93d40a18d16026c19782c3014232048c98ce0806f343403c8c47250a05bc03680510c7218bc31b871f017e09841e783d307aa00b400d835706ca4a048e582791512339466f80370756032463e80a300f619fc12d878d0cea1c24041837d0cb6142c0ef52818e3e4a0413b92b6a577032495ccc4f223633fa95bcc470c924aae66e92958406341a940cc4725011c7e6868c4725261c7c8e59280a52701e404d80c30192031463e8221003e030420a8cff24de316a38fcc4706223424686928502de01b402880a30cfe1e3433a86490e3d4a4601880829a67312c1008c488e3f01e4036862f19e608741108223005a06dc1e88cc507aa1c7c01a808318bd34362468d0d25223484142827b1a654a462468c47250d3436623848d1a8619246908d0d251b46bc628528b815a0a92686c09b19a61924690832b0406343419e8cfca50f19246a14c47988e4a2c9049286a51709f41438d012513080c66c5287988e352a920c33d1a29482e29885ac990f49646434c47a416311c143827d04c202fc058848d02de01b43179241226a0f3c88d83e907a60d5c62785ab0a62355c67cc051081e47bc6674c4f819203146274ccf80a21c341cc83ab199e080c67c527b99be49961018cc6a4830a1c13e8d32a417311c143827d237b33548c8c20319fd355e668820319f534ce67e8d258406334a32fc0770442007c32f4c47a412311a32fc6390c6e01dc10e8221018206dc32f4c47988e123469f4cf580420302661c225007d321e1108cd9036e08046614c47884216c2622c0cb0181197e067825e873701dc1418221005a18bc21083d28493106c114c2830b61026e05d80bd02ee08a4062809b188e329c88d85b12571026e11480c5017a02ec317817b02fa026c9088c450b6209241cd8d291a82356c17e8686873709246228229018a02f404d921102f618bc1cd8b1d190e192432f4c87988a18bc1cd80bb017a16c40bc8c911aa62c2c22e84bd1aae13bc58b439b849202ec05e8229013616c462280c5242205ec0bc862f05fa321c6968d210ae60e6c9058d24873705ec05e824905fa0e6c6914249817602f412485b102fa05ec8e5918c988b08a406280bd013648440be817b017631542d88cf51a6605f411480c502f231142469191023235528c8c17d1a9602f41cdc0a9254d026e0be817b02f208a40628249239618bc94d809b231a46f417e8b1d1616470c2b991910735470e6ad8461192146f63178d29190e34b46918c5308c2446c32f8bce81374a6c0be817b045203140648d2f23220e6c246809b1a0146466a38649230f317488d8d4a9a8f317c88d8d52873734cc6a1409b8492472c11480c502fa31f40bd8d2f05fa05e462280dd2536026c0bb91d501760d742468d5b18ba15cc1cd8cc323f6062c9324d2f9a52348c629848d251931166978c452236323263eccef189a33b4246911b19d131de2308b0a8737)))) (q (q (ReplayFast.packedGroup 6 0x9e48e5803500da026c028835f0dea028c340878f0e36037c070cce31a460df40508c111a41037e036805101461a043c7871b0d7e1a64056827104f2016c01a862f06c20bf458e910d026604c432486471a6a003400580e101be305c6a990f904264a1c2c385751a1a0efa1afc06d0c5e108420d8d3f1a46304c676835d04da0bf40518b1d0d0215bc2ba86470f1e1a6438d813306be04c2688ccbb1a4131868e58035013618bc26986878c5e34ec6778d5b226a0bf43438d4098931a043c7871b04e2472c04d862f188f134c42dc03500da356c677885b1a8230461ae83c48c872fac25e8bce8a67472c6248cee86c31924623435f9aae0efa17fc16d02de34a2138d1af006a18bc13882ff080e499c9198c611a2d0bfe1388d23013618bc17f90fb1a510bfe1388d2301aa3044666803500da026c028862f02de14cc9338d0906fa028c340878f0d321afc38d8c611a3e017489a8d211976030413b8ce3035615cc1e28b1d042a0f0c006835f06c20bfc3218593025e343625a90ea997718bc03b92b311a531861be8ccd0c5e17742ea838f1a2114ce1388d23199a00d431785dd0baa105c20d8d1d1a3d09c604d862f04e2101c26985328d5f18bc87e8d388a6718bc29992851ab6104420692b1197514ce203926684e309c462a80350c5e17742ea84190846109c62e80651a223352138c27124ce34bc0b6806d00a209c49338d09014600d43178533071e44d43578c6105fa463c58e4c6180ba026c3248d4b19de035469946af82da01b402880a30d021e3c38d86bf0d3200d43178d53188e318406a82fd03560ef41df88530262084c1ea807d028a088c04a8c5e8a67342401a862f0bba17542ae8cbb1a1a1a043c786bf0d3205b401a806d0c5e356c60b8c4705fa06ac58e81310266084c58d864701b6038406f82230b0e14cc8758c790296473c62f427184e234243578cbb082e461e6a586491aa51abe2ee85d5071e1574697816d00da014405186830efa1abc05f80b3006a18bc8c3853516360bf418c864919de47940f6518782da01b402880a30d021e3c38d86bf0d3200d43178d5b182e354c6238415250e0bf41de8b1d230b04c409983bf0ade15d43238d57896a038406f90ea84e302fc05c816d00da026c02885e10baa108420d84251a7e352c66a8d3904e2028c341877d0e1a482c8f08c8d22220b8c088470b8e16351e3c7871a9a6701dc13b80c0879f01e41e74d3181a2066a697ccd90c923372696cccd1a1a0df268ec37d1a231574686c5350b422fca01bd11d06f900d601b862f013600d42694d038c5e43f46914cf9819a335a65ec62f21fa46bc6914c158c5e133e03c83d2806b00d401b84270832348c2678cff18a230261018cd4899f026c05f8035006e1064691832b067a344204ecb070b4e2c1201ac037013618bc01a90fd013906a616385731521027625b91fe80cb10642118d38806b00dc01a80c5197a01cc06481a9013a0bf4061809b0c5e17742ea838f00ca133c66b9267182a351c2ae911b079e33541f884e50a6a302457d4cd780b609e40604065806e107c0324cbd8c5e43f462d4c158c5e499c87e8d3f1aa615cc65e41a98c5e43f467f409d8c5e43f462d8c1519d9019601a80c50192027401b80510832317469f8cff18b60d7460a8ced03521e3c38580650b460e620d4c6990d7e1c6c0d44cbd871e17742ea8cd719a93036317841f24ce43f48de4c09875a0eac69840358c5e00dc04d866500691c7e03c862f07a60d9401083cf0c6e09e4050871f018100d601b809b0c5e00d420384d28aa70a1c2a942178406487201ac037013618bc269803504da01b40b6805101461a043c786990d7e1c6c65e81a9006e106469f41b3815a02fc15041a985fa09b40b6806d091e122c1de857307820864432821707aa164c00581a9036606c41118645025a051403e90eb18123034021809699eb109c672c2870b611d8e3b1879519c31e8c3254cbf884e499a65ec037013618bc2698c5d8832109c6a94035806e317401a4c878c5e43f46764c5d8c5e026c3324035806e026c3848c5d006e00d4624cc4918ab026c8ef4c49a3961064676403598aa09d40b68037190e00d46244c57813618bc8b88cd09893026c317812719920ee405f84d2877301dc11081b7040a32c2093c09b0c5e134c20c9190806b01dc0368051014600dc04d827718da305410e82210446069409391f71a6e1a043c7865d0cfe1e3433a806d00a232f462b80350771049e036805101461a043c7865d0cfe1e3433a8c49006a08046698c4b06ba049a624c6810f1e197433f878d0cea01b40288cbf18920d740188127824e01fa643c09b0c5e43ec6764c55806e1c2462a4c5da3ee47c262accf300ee496466e9295188f33cc03b925919ba080494c4a8984ce09c466447098c5e026c345c42709a500de62380370d161c2442d8d291512315242dcc5d00da05b417e885a98bb03148c3485b9ab609bc31791351a76104403c8051014619fc3c6867510b634046a5911b082a20ac62e485b8c5e44d46ad8d3b082209bc02880a30d061df4357885b013609e40508d4a90b7356c1378d3b013601442ee85d519b215740d5853503da216c16182c70222323a384c0370d1633bc03c925919b21c2403c8277190d1a2e62380371ab6350434580c9018a340462e91af1a52) (ReplayFast.packedGroup 6 0x463c31780750136050c06b9195001a00dc64891c319ba0b1c8df80c50b510d7e317835e8de7003495a46878de602fc05c81e5239602848ca862f0166026c0a180290bc21754343482b80de46fa050c00d027e026c6538caf0142353a379c6f30e1302fc059800d027e026c317841918ba107c6538d3f028615cc014822119d91bce0f280bf01361bcc05091868de7079405f80b3013618bc2b79195028600a407286af84421aba2b7c00d027e32bc64a856f1a9d04ae0958c888d5f003409f92290cfe15cc06f4687817e4b1c91c467f9922045463c40df81be322a2d4d1bb18bd15d66798535198d15be63682011925104e00683c5995e0f0e3248caa80c3018464043b9a48e327c317807501360df60a180e5022a31ba1afc07502860074124c0d10181079613e85b1001a02cc926809b0c5e329c8ca8143191a03940d1c11518e904ae08a8c7081bf04546394065a32a320431780750136050c0728061822a31a201bc17102ea323c8ca8caa806b1de43838705066d003603080df001a00d4095832918a201941019220806b003401a862f006e04ac94281a304920bf458e85a903c90926006812b250a18bc919837d1a5244d420886ae825700341248287025509261af862f21fa0ee4944824887730034124820323a10d8611389b086bf003404d862f06be34e489a8d3f081647fa1afc00d080e3394204840f1a7e30346a54249801a101c67280df001a026c1248cfb1826102c42742dda5424a8a124c00d01be10242078cfd181a340201bc00d013600dc94281a30492104420685750c5e32da124c62f03c9068e00692850c5e354c6a58411081a1abc89a8d3e80cb47646834037801a00dc03281a308161c246774065881e321c6774037880e08a2006c0df006e00340328c51122904c689a855c80cb0034144809b065e00dc032826308264824161806d19aa0b746728c8d06c20d7c06e816b2559019601b800d242a33b403b92591811003601b80df006a01b404d80510c5e09c412491cb2506028c340878f0d321afc38d83b90ade19fc0328d2306fa347c89a8d21197615cc1e283c3001a003c1ea812f042a0514111822718a6033c04a406580ca4a0c138806d0c5e0bf458e8853026604c4379800b01b605141098223044e089490889fb0c9215cc34391f71a6d19fe2b783b904e201b4028803701be09248e5928301461a043c7871b0cfe1e3433a80350c5e216c691837d1822348403c911b082a20ac629485b8ade0ee4138806d00a200dc06f824923964a0c05186810f1e1c6c35f8699006a026c31782fd10a604cc098800d0016036c0a282130446089c11286f310b627ec3248c4693f731e462f8cc5008e27ea42dc62f006a0bf4429806d015a106420a885b251e19240478c79008e3312379c62f163a16846a9456f8492472c01a856f00ca339c678864780b615341d2456f8ade09241dc809b239618bc269918c8adf09248e58ced19c60ee4679827100da014401b80df2506028c340878f0e361064324885a877309c40368051006e037c12491cb2506028c340878f0d7e1a6414383b90ade348c20d85b50a8e34aa2b7c287006a01b431782fd10a604cc098800b01b605141098223044e08949048c7518b633046728047015a023a1dcc287239633b420d85b50a8e33c2124c0370ade0ee4124841319ba315c37943b9849200dc1c783b90c8e17542ee855d01be00d43178b1d1636169c95549fb819e023a1dcc5d5049217741c7855d006a18bc6968249006e104c66e8cc707723154379c64919b10ee605f83b88827080c01b4249849209c60b68d0305fd0926124827101be4a5c01b803500da014431780a30d021e3c34c86bf0406333417e8853026604c400581450426088c1138225189647f46584249806e09c4124926484e3302401bc0df006a026c3178cff04e200dc683841319f6304c20b86f319be15cc0338b8e8de70a0432f441398a2332468386390c5e17742ea8637071e14d42ae8bf316360804209820f0ae6084467e89fb2236096a209ccdf05021bca01bc2710622037c67f859d083600da138c0df04e233fc209841918a909c606f8cf702da33fc124827119bd305e17e82c71515304e31791c4922b080c667484fa3ee340238fc2170b55104e67b84131a0d191e17e856f84063332138c06d00a2037c94b80a30d021e3c34c820f006a026c317922f109e04cc06b80dd04e114ce6808461190509c60868c8281bf00d404d862f04e2016c8e5827901be101c2b785b10c8e0df4206853301aa03042d488d28c8f4a1401a809b0d0e15d68fb86ae8adf101c13c838f081214cc050926723e114ce38f8d3e81bf037c0b691af197a0bfa06fd1af01be09c413c91cb00b600d404d80650b6215d463085330add15d6691837d01aa028468880c08a6718bc299456f922a33ca032c06506c215bc2ba86490d0d15d669184171a3d15be1b08d53082e34f21b0c41b084a34e206fd1af01bd03860518d470d01037e1388279239600d4036809b00a2037c2d886f501461a043c7871b01c23124138827901be16c402d8035013618bc1b0853385fa214c32480c101aa354a06fc271239601b402880df06be1bd405185331a46106469445338d021e3c38d835f04e2472c01a806d0a66216c20c841f18ba304469f435f884e106c6a540df84e2)) (q (ReplayFast.packedGroup 6 0x6a204dc06500ea18bc0bb81430052455c03291950bc21754175800d185a05dc8dd81250dca465404d80a1801a30aa04dc34d05ba003431b8c231866307461382c7077615cc04d8c3f249a100204dc10b152d019603291cb0136037c14385ad0a8e32b204dc1e508260bf41e280652396003431c862f0c6e30a404d80a105f62b9414689b11856095c0da821285f7003467a91048143019431c863506aa084c00c82fa813700343178c3f0142026a17dd1cb05f6032c039800d1852016c31c862f0c6e0a1c10981b51842095c112808f1362062c7789104842700341098c31050e016c31781f505ae473460e910518ee30ea17dc00d185230cc31c862f0c6e096c60c8361044e43f44dc89b108020bea209c065239601821e2c06501a209e41e282a487a705e406043c5801a0d3461543b9815202b42694295801a30ca147c00d1879084e2128552834701dc8744065842e01940f2413f850616d2085c31507710196032862f014343f4093409b801a04fa032c1a3013601941e1828300ee08840db800d244a308a032d29b001a30cc04d812700c20f0c17e862f21fa026c544816d00da003461180a1220a30ec02a81ab081601943c786810de2028c085829515c9042e02c82fd02da01b4198929d0586042c06b81330d3a1db4361828f04250d86006862f220a0d8460c43c3801a30a21dec68501450bee1dd89ac81370034616809b02fa0bea1dcc62f15222a2c1dd8a86872f00341638c1c86fb003461f42fb813602f493381a2842f003460f409b813607960068c2c825710e4876409b813601dc13b8221003e04ac09381a981aa1064060412b8256068e0068c3f027f192461d412ba49a049e0068c34822347d4041409b801a026c08880df024e04fc616862f0256350c32491711a8104ae2f085d5025504fe0068c2d0baa04442ee855d024e037c2f0809b05d60bf409f8cd31916350c90282c7151d04fe093811101be17842ea809b02570bac17e800d184630740d48c3e824f044406f85e10baa026c175862f19c633a46638c8119e60b1c0939171255d049e6798c0f0c5e17742ea8ce70aba15d45478acd15b60bec247848b0c8a15c42b690ea8223003460f809b00c232fc050c5e10baa0bac006862f184630746169105182d026e030809b0142037e9548c0a8143003431785dd0baa308c6168c33187e0bf42b98b1d220a47dc2ae8c7d1861026e068827d00b217842ea8111221e0b8a032c71b0d7e1a64246800d184630b460381ab05fa0ef48c2821880c3003461340378182008c086403384fa0a92006c033001a00dc09380df18a100de0068079013618bc030814300560f4c05f80a0801b00cc01b8065196600cc04d8285065e0b4c3cf803301360a1419782d3001a3212093d1af00650196019803701360a1419782d3001a327201bc00d027e00dc019806101420a04144812b065201942b98d2481434654903803280c30df401bc033001a026c2f085d504f60cac197833d248a0b9a019c00d07720284006809b0c5e00cc030805b23960d7c06f80370c5e44d403c800d0136049c651814300560f4c20a8d38824f18bc03c809b03ca049c0a1802b01ca0f4c20a81a2824f003404d80510c5e326c63d91d5195e032420880a30d061df43868127182a0d5c1b28ca107560e5c23084d31955079604d9195024e3054015810c824f003420a8ca681bf108467240378cca00da030c0a100660184317807901360df40a1802b07a6105420f918680c3003404d8421182a00ac8ba9252806700cc09391cb0de618bc03a809b028603948ca80df0066049c8e586f30c5e01d404d814301ca00ac8ca8061001a04fc8e581e50ae648a20f2c05b1a7a35742a683a2824f02841be862f00ea026c0a180e5232a049c1018412824f320c08a8c6a80c300cc09391cb00c21bca095ccfd19be15cc6834127801a049c01b87090b51049e0508033024e18bc03a809b0286039401491950256134c01980a1024e01d48ca862f0136050c0728413006602846848127232a18bc03a809b0286035c2b7838f23e2080c67e8cb5190614cc03891be825702fc3574127801a32bc64a800d024e0f0a019c1e519ca02840f28033078a01d404d862f02860074015812b19a20e9c2a28cda825702840f28033078a01d48ca809b0c5e050c00e80e5005604ac10b83a6878b003438f8c948067079467281e5078a46542d480a10ade18bc03a809b028603942d882830066037a2d4c00d013618bc26980368adf026c8dd8c4e80670d742048071151218bc03a809b028603948ca805101461a043c7865d00ca00cc209cc7f022a319a019c62f00ea026c0a180e501ae01440d580110066080c63543c583ca3394050837d801a494a1afd2972506337a0f2c0b30c5e026c0f2814301ca465420d81a3834632320f2c00d0836329a050c00d013618bc0508c9f248e01d41be40a183ca026c34383c5239609e41af80a0878b1a1c006809b0c5e0f142098079226a0f4c651802b0285104e0f28687013615bc1af827700c318bc03a809b028603948ca841301be18bc03a809b028603948ca800d027e15cc03044138c5e01d404d814301ca465433f43c58d0e026c31784d303ca1a1c006809b0c5e104c03c83d3005645d41e2441383ca0e3c6848687001a04fc04d91f108260d7c13b92c900de) (q (ReplayFast.packedGroup 6 0x17ac66ec58b0cc1336e2ef845699b310fc66ac38508ad334e038806f0afe165445288e5190a33046624cd18cae13d2667c2ab062e0b32647c5f30c221e0491e8c8e991703dc40d8c8b10b9333624c84bf1175322e6458cc98dd2452491d4cc791ca33162d0857a991701b40378c8a99831d843924cbf8e86135a65ec505005d32ee25d8494996f0a0419543e38b160f8a65ac10108ad32ce2828503005d31f62598c7c996310fc2504cad887e128a647c06d00de323a655c291046932a692b83349943064c0c680c0993f01ac037830b061a21f43f68c9d852608d264dc7670ef5324e3c882ad1923486c1834c8f90ba322e40d8c89855a0c1a643c59511ca31ec4704c8580e201ac1f14c7b80e201bc63d457d8afe01c4035806f096222942cc85950fda239447084fb0afa1dac3678c83839e08da640d24b0ec931fe8cd860e98fb01b4035815098f713ec2be4c4580e6311263cc01703b531de022809098eb0f3c267836508091e3602381e08e1f014c230878d0e1e0422639c0c707b200ec0884c7198de40d41d7902a98df0eac1d6902e98db05fc075813a98d716642014c69815a02ac2d84c6781ca05dc0aa813a849f034412791e298c705e41a081a098c313c43204c5f830a043262ec4850995154620c84d08a9f153c2a885e898b712142694c57887e129a127d1cf049e0d2a62acc55022a046c7aa4c559d6e046477a4c53a36206621b7c36f06da17a2126d1cf02be093c126910906960672627d10903390d4e13d833d187d0d2e1a9834b0c81312e20b83a698930d3c3204c4784f603441a0829c987f03541524c3d8eba30ee0148102864b0d1c32042d5830a09ec19e82d5064930de2558660986b09f415043d380b20f4a619c0bb033130c6068842e985f0bf40b6812c985b09ec0c481a8985700ac8944c29890a43f2613c4230749308e211912898430ab41804c1f871a00b40f04c1d85761b4c37e83329837032c0cc46658196199260cc4a709a5305e05580a90655094e12982510c81304e90d879098230d8c8944c0f805a0e32606c461021130262708432980f007c0ed4bf38372078a58dd10903412b6e382863284b305ec0cc425584b218fc12a4acd8b121c9a54bc28906552a2602180cb04a227ee0b1808e86d30614911436786d20d9c2f449158f2e1e863a484d68f3b038c086479b8c4615a2332c4330d0210ba174c04102be1992170c2e10bb60ba218fc6c324fe0c7a002c0710009044603581108f3317e48a9479586d6449a3c1c06f0f051e4e0388c108f1f015c915478d881647821d0c05d07411e16023912e8efb01ac9484777801a44123aec04703b514462f685108a2717b4289412d80da04b2041c06b010508560378214825f01b4097413380da04ca1ccc057073101fe035807e878301c41e0439d80ae0e720f6c05503d904260298108877f01c41df408180d6020215fc5ef057d0af62f782bc858317bc16042bb8bde0aea10cc06f043118462f586108c2b17ac30a45158bda1452286c5ed0a19143e2f6850e8ea71e143ae472f8f0a1cba38ac7850e291b863c286e08d731e1435c46938f0a1a4a3a5c7850ea51c9e3ca87928e331e5439346c98f2a1b22351c7950d4500463be80108e0f1e3438c47058e0e1c12377c7070ddd1b6e38386da8d9f1c1c36746bd8e0e1af2355c7070d551d263a587488e771d2c39d472b8e961caa354c74b0d511d9e3bb87668ebf1ddc3af47298eee1ca238bc7770e2d1d563bb87548ba71e842e947618f421d823acc7a10eb119763c7865c8c671e7431947978f3618ca3c9c7930c651dee3cc86328cc31e5c31945d38ef6174a008c6610021197632e801090b70bf40b6826d063d191e20b8646909f016c91c479f8bde48d23b6c07722891cfe02391368e47017487b471f81a644521e5c0790795025e0398096812701cc04941f580b607d21e6c07907990f4603c83d083fb016c0fe41f980b607e20fbc05b03ed07ee02d81fa844301dc110421b80ee086a10ec0770439087e03b821e894718bc25144a58c5e1292253c62f094d128631784a082270164089409180e60242047c073011d02560398094821b0164086413d80ea04f209dc0750275050603a8140895318bc25443a380ba0e8a1d2c05d07491c6e1db80a28e1b01dc8ab4709801a477237cc36b223d1bde02d90c68de7003461d46f1801a30da366c00d18611afe0068c2e8d63003461146af801a308234ec00d18391a660068c1a8d2f003460c46878b2a1902342c6d70d071ddc366468187f2442233fc3510c8216540ef4665819601cc048808f033219942cc830904ad19de0bc92228ccb032c0398091011e066c0cc859904a24402322c59904ad16a632b8575861243722b8c0ab0b6515be2cc83fc8adb05f4272819a8aa713940ce43a780ba0e9a299c17d09a5123e3118482882713941e2c17d09a10d8689584d085f732a434e42dd81a610ba109c73f0ded050e2d18bf282171be439140a3814245fc01c409b867a318c19540658f1a1a5a01cc09b00ca00346198c2d00e205dc8d68155028a46ec8ca800d0c5e30a460e92271832306c133805302e200e4085807f0cee1e3c34080a3186a102c87e8c3a8217003411182272462309a04dc09b00b601948ca80750c5e17842ea8177028600a491c82e5069a1ac206fc0750306) (ReplayFast.packedGroup 6 0x184c3e890f78f021b4c91d50ed857a43ae36d878b0c1d431e2bf8640a017315c41a4f9f896a12bc4504f978b2e190275fc07300ee096c12a85971d7d3e562878f898eaa1b5a7c2c2ab01f60af27b3c2ab05793d962c388648f7f17ac6ab87f7106e1efc91d86db0c66315c25588349d83315c07d88109d5b17ac18c90d89d4f06ec3cf48a9816602bc03c807509a2129240cc7810da61e7a129c25305e51fee1088c128f8b17e43d8c5eb23b510c62c388a884a7044c0588079002a009432a81f50f620c2c1a6833f032a00e43e28ea70ff6094c0ed87d11d5a073c40c88210422190405980a500ee1654218829120153ab603b8ec084a70cfc1a6830b00ee3ab41294ea780f20c2c19f8039032a0d3432a807300ea17bc62b864102ce15fc07b8ea71d5a1f5c3f487eb247612ac0dd4ead802a0094863859703c13a9e2bf82ab0bde0054012822303b60af436b86db22921d547538ead0c653b067b28ec105fa3e246da82031f3d3b067ca8f0f058e3e12756c07900ee12ac42a81cd1eca237424582111f2d3a9e2bf85ef1192073433084b11142165446688d3101b13ec2874803877612423e2c8290fee20dc2f782ad0f7e0af436d80790072315c32088350afe3d9a3dfc07300ea03dc0b347b182261ec43df87c501f61fda3e2cc5701f61fec40881290f8a041c40647c580ea361c03388028f7f1ecc3e287bf020e453c3de47b180460054081811300ee01d475687b30f6e1ec415982bd0da21b743df82b31d4d1f1662b87c3016602bc24087bd0f7e132c3e28067020e12e46ce4ead9d82008c00a8103016200940fa81131d5a21340838eab1ade080c1a68eae9d5b0294057819b1d82008c00a810319ee3ab2760c023002a040c41487f7055a0af436c866f0d523b0425784b3106a33dc41b4ec19d82048c033882e9d8311ac8ae814f025220d2753c605020e3a9c1664ead822602c401281f5056601dc03a90eb057a1b448748ea7020e0b1c45781291d813a9e75682fd1d4d43ae03a8811101a04a40838ea6a1d30acc36e921b060604a445786958c0a1a5246bc8d718af01e403a8c569ecf12ac3194f6580e601dc03a8e5f1eca089c7b350c780e601dc1a68254a02b005401281da822702bc01181128a7b14f42f44c978ef619b42db4c1380ee01d41838c9718253dee2c38211060e15e47afc7670dd53d563ba877a9e071d9c2bc4ef5863220d2778c25b016202941524ebf802a00940f046718bf219c275bd14b0f4934f636d8d3c8ce30b3430786710f15355e2c3883c9aa710cc2004d4f855a45426a5c07700ea3dec80a82fd2091350e05880a505413506336877a9a7f17ac63f4d3d8f16184269dc27f037a07da69cc2791a5934de02280929a6b161c108879124360c02697c6350387070c0e285e89a5b06d40fb4d2b8bf61932694c0d102f60302692c3ef0c81348e1a6829e9a43034468fc17d0181347621283a49a2f105c2174d118b1221f2686d1d30efd341e28a8d03a1ca1842289c4fb0a2534062dc8cff8cda1e1a62acc5519fe045408d8f5f0ae63ca267fccff02323ab42b98ebe99ff3b642b98f0299fb392c08c8e3299f7497c2494cf585de18a2663c0d3019639221dfc48d077d19f6113807f0cfa0c7265fc7490f2d32ae03b82810181327e14281f4991f03c48b94c8b8096148c0f04c83809600ba473c60b0bd1239629685950b2e025a470c17f01d6044a46cc41d1915233e39d87a90e721d9c2d08577054f171c325429f854e02ac14f48bba2921bfa129c25704b6055c129821700c20bf40f248a584f60cba44ad0d50c9521f627c850e90bb136441cc7490f511f1e32a8640860b039409d41518b421932082c3050ed220e4354806b020a1f1c0368150907304143e38c8f11ce12cc41c430580e201bc6414105860a04123f6c5e30a4d0c1618288cf191e239c3f6848111b11fb6235806d00e212ac25d8cbb0afb497465f4305991e239c64f862f0afa190432988d90caa21f442e806d00de0c5418286ef0f5648dc45d46cb8ece33122bec06b00de15fc2be88e10b2e331c3f6876b0d9e32aa2bec57f191e239c038806f0d96166447288a5198a1da43958c850afa20e646c84810209206e21f84508d971fb42f6857f193e20e407b8c8f11ce225436786330afa2364240843f08a2206c1bb86ca912b1fb42bf8894993f01b4037830d0fda206c42e82ad060e1bac341858d193d20e641c863119f6236445d85fd097a44fc2d088e4907318bc64788e700da01bc41c86410caa21f442e8cd3862a494418248398afe33d46698c8511c222942f6883899f7323c4738cf78902457267ac7250ec2331a645c36b074d0416645810499e71d2c3b24c83998a2392365c59100d601bc0e982370d9645243a582bf0b9e144a1f0cc7b19820f8244ac06b00de320a1f2ccc107c90416082889499df1dec666c66d0b79321e0678092907315fc64d8c86820b45744678453086e333445d87370e7649742fe84bf0d721cbc3d4874308ea119c327810519de2362082c5d9191e239c3298629020a179c2ec8c8f11ce0c44083883905da0bac43e81e700ce0a5c1054cf1897633be25584d899db1e040e54ce98b0631ea666c06d00e210dc21f8ccd119d126625f8498998b16046624ce7887e115a671c3150609331e038806f0afe331a66fc1cb2496))))) (q (q (q (ReplayFast.packedGroup 6 0x44562cc808d0809443e18a9164a21b1e04882c6d3057544060e8879ea1ef43dc30a50fb83a6164428a50e980b2367a116c1cd0b0e08b23e1c5910f85412e2559202a04b162448a448b8c120bb424550179f2e0782809c2971bcd30761558c1ca0170a5c19b4f0d88be3c327e9c05d00b637347c5cf8b040a3f4a7f7c1ff0402379a7eecf8905753f56101811b1d8d3e8e6c781171aed3c8e02d80591e46362c08d8eaa9e47016c08c81171ae522e645c88b108f6221a45cc47108ea223a449cfa3112622e47e68d9d80ba01647138d9d08be384a45cc89311723c8c7ea88311c0702d405381a090630bb4418833f1c053f5603388869e47016402d90031ba604647914fcf852e21c245cc8931f4622e27e6c05900ba02e40538433216a3d6485183ad1f8b117c44348b980b2017402d907520de418c79e8feb08be3f143038609117207ac4184fc5a0ea017483180591e7a117c05b86290caa21c461f829720493e8e05c80b509a1224e05c80b509a2224a7bec1ed0d1a04226a5c1151e71224e05a80a71a96188c30d81a105da341c4494f6f83420c2c0cd4e0380b236741638e029dcb37e479e81151dc9225644a87408ab716c42ad4f698b46192a7b2c31722aa3c2e1998ef58e0a1eaa733d1490e89224e009801f1d4e07847338e2300b6019c416889303d64002760c0b7014e0a92753c05b1c4640041008fc49d2b080c1008f9c9cfb20b40f588929ccf017402d8e5d8a0215626ecc05d1be2080c80f4d578026007c0f04d4ba0de341e05c80a70865304e0bf810c91bb006c0108027005a432c22a469f884a0e9a33dc54d1a5915c605e80ad0341126e0568570825b0d941e5407f893645ca001c1bf03e9000617e8227000604b4000800b04c5000e34f91c70d8a19ec3c1800300fd234e11182270436376233ec48d0265098e131867c919b05ac06e810891830dcc2f448b581ce006408148af814e02941b28049005d217e13581ec90b305741824853824a0edc25247398ece1ce2426cec91d9a117c754403780b200da41ec05b03ee009406048378b260f723fdc58f0ff520d632b912c906718242b286249053173c15f481189f614323fdc37b0a191d8e3b187550a1e171c2e7861122c60afa3b1c6d70f0e0afc2e586108b93160425d87fb0b9a17243b185768ff712ec2c088cf095612ec24847f78b3e13fc2bb47f5861a1664046825a8fe70c5c19a47ef808a025a3f5c355051616e23f2d05d1bfa0eac83347b38bde3a9a3d6cfcf1fca15cc7f745b58e961dca254c60709171954313443181ee0afa116c66122920aea089c22d022621a441485f90c2210c42f587d71eca466a218c48b10aa06543db84af0861122e255843198ae214a089c22d1052094c32a84a9022610c4313848b10be1f5c05980b1014a01e403b82a1052207ac7ea8fcd10ca16bc2b98fdc89171f5c05980b1014a0054012855f054210cc42c81df0522073c7d14431816602c4303848b0992213442f87ad10ca16d42d3907a822712041298655109a20a408980b3016218a4303885f0b6a21942d381071e8108b612984310f66195c11687e5090218a43f980b3016202bc30387ef0b6a0cbc2d38319209d1f961298195016202bc03b87e50f960844197831920211f9612980b3015e01d43f284850252134c7be87eb042212fc46047eb80ee01d47b747e584a61fac3f2821118ae234a3f5cc571de91f9605880af00ee0cbc80847cd890218a2116c7b3086208b446b87f50b1a06543e682b3025212bc3fd88ec8fa70c6469a47d1845e39f23e1c1cf0a291ece12987b30f8602cc057807300ee01d462b87e509963a547be901705fa089c825834120491f0e62b87b3115e12ec45a47b38f6612dc3d6807900ea12923dfce5d07b23d1a3d9c43104a602cc05880af065e134418c904a8f5b12fc25e88c88cc7041c79e44a9816200940fa448b816602bc03c80750bb2134425444318862402c41b87d31aae12ac41984b90fee11c42f789148863094c80581950f6604a424587d2845b094c3d684310f7e08b43d98c57106a04a4245c07700ea3dbc108883c845b044c12987ad08621efc2fc848b0cc608b42c68c57102201e403987c31f3e100c1bb83850fd623323e1c5eb0c661b6c760923a845b17ac058807300ee009403a84af02520acc7b78e671e1608b431986ef06060b1c0fa8f6c8cc71eb4218811304a61efc24582b30bd601cc00a80750afe1f0c25781290c66304c7338f0b0dde08ac1818f69058e198c7b647c38226094c3d684310f7e122c62b88c90f8613bc45781071e711f0e62b87c31a9611dc45747c398ae0c4445790e90efe434a245cc570f8617e412987d10bd601e403b80750f9608443088f6f20261e0424587268fd7074c68347e9a1aa19323dfc195106e0acc0ca830b00e601d40b380f7102a48ec368921b11ba084418c830088631eb43f487bf18ae17ac21887c30956184c3c087270fa3161c3e5443198ae13542f5807300ea0c2c0b380f70fd612ac3e880b3014a01e4039857f0b26354c21847eb8bd6204487b86128f7f13543d9830b0f7d1fa63d685eb09661fa46ab879118ae1ccc41a81290e6a20ca3f4c7ad096617ac2c687d18e4e1e0430947ad8fa6094c0898c570fd201d43e887ad02523c2c08387e48fa317ac0398075061606540b387eb01ee) (ReplayFast.packedGroup 6 0x384c60482032065196e02c865f001a341c33283ab075a196c75d867f1e91196e32f800d1a0e19941d583ad0cb6425c780867f91a619fa32dc1af0cca0a8c32f8c191a0e0eac1d68c730cb6080c76f465b88c202e405391bd085e196c1018c6e98e702e4053805b00b23b5c7908ff3200a46f42308c728ccb06bc151865f1832341c05c80a700ba016c02c86651ff23b4c78e83af08ba46f47f88c731ff5199632f8d07001a017402c86651e9a3ad41d791bd1e9e3d12332c1af0546197c60c8d070172029c02e86651db631c481a91bd08ba40e4639c65b085d19960d781730cbe341c00680b9016e029c02e804f003e099408c8eef237a442446990870cca3bb42178c6b1d3a4274205821b18e6089c80d4d698c22458c15e4c198cbe0a8c02d8c191acf3fa410190229833017402d83ad1bb23f8a32fc05d1afa197c0508df11bee0ea46f788d31a0e19fe00e80132376442232fcd071afa0a8c0d780b9016e029c02e80590026007c8de867f0de2379c7088d9b08c210bc6b3859907f230643f0821b0cbe35b26b3c6f1221119fe0d78d7d054619fc6f5910711a6359c22d828f1f9a3f3a6b3c05d1c2921c605c80b7004230548d380388cff46f405c80b7014e017402c8013003e10bc33f86cd1bc6365c22e88710c8216641fc87e11832086c32f8d688cff029c05c842f237a116c1d4865b1bc219fc438c6571f9d19fe35f80b70026007c320859907f21f8460c821b1ace197e33f8dd28cb702e405b80b5003e234c8c283f704be1f8443886410cbe196c1e148718c3e195c4618871219242ae67f81ca9afb0a8c0d7805d00b21a646bb8d7f1af235bc6c18461075235f44698fcf0172029c2198fcd8cae0d2432042a385463f3446f83471d813f3631f8fcd211702dc1a58c3e85473f3405c80a700ba0a8c46f908b1be237dc1d48def1e9e10ca845c8df1f9a02e4053805d00b210cc845906102323cda845c8df07560eb482b8f4f91a6442246fc05d116337d482f83ad20d921662738e22854706bc151834f1d8120c684583af215513ae1d583ad212d0a8e25b82a289cf0eb485b42a39f9a190405c80b7016a029c1a681a109ea30c42cc82a2835f02dc0d788b111be20c427583ad1e9e139c888906c89cf0eac1d684e7001a02dc053801d0026216446986412362449c1514859817202dc0539057187e21642174f4f835e22c446f883109d646f47a751b1803a004c1868102a35f16440e982c121133e2428a4f4f89ce384c1d683ab001a190446984e92129384e1d6805b1ffa080c81d44eb91be20c402e805909d6384c08c8f4a9c27017485044eb906222c40d788df09d213aa469c0b9014e46ba42cc34721ba0a82279c28b04063f4a275c4e7001a02e4053805d21520ebc84490a3237a46c2273c4e7075a13ac27990b489cf139c02e811910b1139e02e80591e9e139c7a5485989d642a2418c8df116206bc02e88591c1e387c6fa88311c2601641d48d991c46381c22f84eb11a5470e68681ca91a702dc0108013003e46f4320851f22220e346f283fb0b321f844698d6aa37b007400991bb82c2040a42cc0b9014e2164217510780ba382e70a83a91c15216645881af11be20c442c9106a297029c009914aa20f02e405a8451087e134a42cc1af1162237c41883e907ea2164709c0b9016a477a6f4c0b7003e088c10d8dd31ac208946b1485990b2441a6e9c227045e36ba60cc87105261f8242cc0b510b202e42268c18906302e405b80a700ba007c7138df91c2636741d48e211c5a38248c288310c7618f432b8c3f10e210bc6f483f70526097c3f0483180ba384c71383a91c1238846ce805b1ba61bcc05c80b5014e11fc4618831033205848d8c641235f0fd421748df916213bc46f51878076089c08848df91be388427288b09987330c0304ff7816e029c1504fcd8172008460a80a29df338641ec8d6a91bf22c402e88df075613bc27290a29ddb02e405383eb085d237e0d788df11613bae875923a9d9710bc6c2c5950ad5237e22784ef09ca4242458d187017202d445884d11f9922c605c80b51162134471348b19dda224c46f84731161302602e805b1fed06be0d7805d00ce35fa0d7c0b9014e06bc1d68d851e023bf46048f049b0b06bc6c28d0707563bac77c91451d953be602d82011da936160d783ad1b0a46bc2728ef8a35f02e405a84e11df745742694d859dfe13bc77d41af9b0a46bc44988b90906360a0d6c1af035a174a8d7c4e91b0146b62198d809ddb135477651278616040a776c893224e3bb28cac6d70d760822776c8931dda02e405384330906387a8c9c4fb0b06143a8c8c5010a51463e2b585690a0214b28c6c0b7014e15ac2cb82a09ddb3bb48c3c893090545fe3c4874909b9351e6a386aca2e313e42864eeda2fe0eb41d591711dda02e4053805b003e10cc7fe908f230a08047e151858a461e328bfc893224e02e4053805d230945c68b8917ea30b10cc850517f9126449c02e8893090642aa8b8c89307560eb48b88483212d45c61d68eed0172029c2278433216d3bb605c80a71dda45962198efca2af1b4c1604eed8172029c02e915708663bb28abc3ab1a0e3bac8ab88930ad5455e02d8ed50a4608047655153875641528a5c165011d45162918d56a26f147c320512f8be6192a893c47908da230a88fc57f0e4d)) (q (ReplayFast.packedGroup 6 0x1d8e2c487628e1f05cc38743e18b120f820cfc0d1033d20c60688c6289d713ac41845c98b42172233ec16f0cf9233e2c088ce9977035468b4caf84f634a224cc4390931328e2558cba990b162c642478384da1e0a3c9c4090f251e3e137878e993717ac86c44db8956136a64cc27d2221144e2c18512982703ac6094c95862e45523bec0c50ef90416036862f00e2329489a8ca300de32648e58c95073632bc2ee85d5020905063178141005646a405e84cf030200e23bbc0b500ba1b3431780b90eee134c37946138bd6184a03fc18300fd31ee25584b1113d207e1e783cd087e205e1b28456902701b40378c88900b109c14180c0820b14d42ae8104846f08d42bf8237190a1ca42f7857f0ef5200607b82c08fe306d40fa42378bde15fc038806f046e16544538c9b198908de11b85ef0afe238c64d83e580e201bc66242378afe08dc3f8859907ca229a11bc57f00de01ac0e982370d9e17bc31947f18afe1fc41f2cc7b09f61d943a583e183a2143a11ac2351ba60f84400857f00e201ac2cb8599102e207c402837b07ca31ea1f0c801046a15fc038806b1bb2201440987fd05261f3c2cb8817103e0dec1f048139bb2201425a87af1c0606544094dd99bb208d2709c4510bb218a2701c57f096220142ca8817103e31ec8d087711bd316842db4dd98b32374e14887ce9b8b11442ec8624846b207c2d08dc50f9e15fc038806b00de08d43638761198937162bf8597102e207c63d91a10ee216e26e0c1cf0b2221f26d3c27903f5367e014801703c127ee06589fa833f0d340cf4d95836a07e26c2c5e50ab135f62de8cff0c29217e0d5885e9ad716042c58589177d352e30583a2825712fc0954c618b4616845cf4c078c1614042aa44e79c46139c85248ef8b6a16e203fc0f300fd237e0c18304913b12bc8b348718bd20d9c3b6c509005d19462f986508cbf06f43b6448f9f16080c24745ad8b5a23bc0e888fa8b5b07340e7890c8b5716ac05f85ac8cb7168c32687a50dc21d4c16585cf0a710f7e13c81f6869f163c286426589620f7a027c34f009e099432d83ad00b23d5c1d58f490d3a016c79088df04063cc232dc0590d3a016c6cd8d8b075236646ca8d9f11be197a1a7c04f180e099432d834e8cbf363c8a284a583fe36221a7c0b9014e10cc02c869d00b6129478f8f5b228a188c1a78f1303fe3cba32dc4ef009e196c02c90e904ca129432f91451b11197e02c804f0cb6301c34e90e90c460d3c6c7805b03fe362a32dc265009e129402c8f5b00b2016c78f914504023c4a252c05918c20eac7a3404f809e045432f84a5009e301c13280f71afa352c4388457087e13bc27280b9016a008400e8e211c0e1184456865b113a0f2c70c848d07b2369c6b581570279196e7118d8509e2190420283490cb535f62418d4b8c46352a32fc04f022a301c4388d7d094a197c8a28dbd00b6373c311834f1aff07fc6f24d7d894a013c08a8d4a9adb128c2674d4b8cbe388a328c6510c9532fe6ea8deb03fe3702639ccbf09bd31762708c5c91a713b432044a5809e04540278117009e129407b8458894b013c603826501ee129470f47e18bb2179c17544a58de202d405387e111a6386c68384e92212389c7e68461033205642528da8980f013c6038c73022a045c6fb4c73980e099402c8d91075a3cea603c04f00b2301c6c8865f1a95301e02781150cbe37d246fc8d3211513ce1f4842e84cb0994027805900ba13cc08a8f368fc3457487c44f391be013c13287e1180e45142794c07822a017402c8f5091bf099402788df022a017402c8f4a91bf03dc32f84588fc30d34760465b816a029c701819909e2058e0b1864089e713cc02e8fd3091f08047d0439d8026301a132c05d009e37c402e82651a0e383a132c05d073a38442408265032a0bda132c05d016a029c132819a873b017402c81171b2d0ba62ec84528547149c0d7c5e308ad013e05c80a7009e10cc0338df500ce388c151848f009f019c32d82a3035e01743f08c73009e09962778e0e809f013c2778e06809f13bc1ac8777081e02e405b80b5009e3604630817308c2237c1278d6b222237941328711073a14c429a85b31c4909960358265018e1a22127c24f239e09141744c7380ce0a8c2778df498c301646cc4777896e02e405a805900420074317869d182a45d423087771159306630a88b999fe16da42cc83505ed1f8603382a3035e017402d80590d6237346e38d8b1ae611846e78dd509da188c42c863f236222e48a58ff70fc237a46e2485980b61ac442c4c0989de123a42cc8590c81237e8de8c609173188c00f82f70eba20d424148598172029c765467f8a02149a32dc2a3089e0a8c42c865b09de3bf232dc1af0cfe0a8c32d8859117211841bb846b0c46237c1da87170f0e185446148df8546196c42c8623181213bc46f8edc98131a641a748b980b213bc75c48598cb60a8c42c88b90d32341c31188df1dba0d3e8c68ec1064b0d3c19248df80b6080c76a48b98172029c8b248598172029c8d6467f8cb60a8c33f805d1afe3bcc311805b1da615ac29182011d9119fe22782a28ccb168c29b44a5894a1234456465b8cb60a8c32fc0b9014e4a9a32dc2a3089e3b82151c1af0546196c46f865f1c3e19fc42c84b708b6199445c467f80ba383a332c4f50c3e11fc461465f80ba) (q (ReplayFast.packedGroup 6 0x3bce779934f89f615e29a6c5a10af13e260e88f88a533160494c4f89a44a3e24406534b83a63f767ee880ca6930a4c01ac0350b794cee99d83329e071dec27d8f02a68f22ec15e53458da61a429a1c4ff0c06167c9a0c1eb0a71482e21088c1099d1ce639c857687bb0eec1ee5207a40e482a8f0c5ed23c1098e0d58262a67f0a442dd533d850e000a914c5f724514cee3368700a6730a5c6be533781de043a99ac0671c3d431614b89bc8e6f1cdc8625333883e0f3a998c2910b714cbe1bb918ea65b10541e7532b852235f2399c5a12591124e3998492a65312f47b45327a6224c960228166a64710e425c9146a24f16848935305a60a129a990c5fb17054c7e14985b8a63b1d643b749c585220a5c4e2531b8b4217fc32553198b4233863938ce0a62f107c1e65315a58e33fc8b45313850e07d297cc5010a55487690e92f913314c460b380cb0125239e28088e698ff18cc36d82bb0b9631fa987d30f0b0a161c4f0530f9776164c501530d8bfe19321c4c595003602241c491cc8cb717fc32d4c9b8b42326a985c28d0665354e0398079014a02cc6a9522989fe167c914530981fe115a983c4ff0b3e15e2982c41f09a14c0e25e84bb14b94c0623e847714bd4bfe2f58dd2a5fb120c22852fb8906116297cc59314b14bde25884ab14a14bd605280af03414bce23b847f16fd4bc625884d6a2a317bc8a852ef896212ac55b51cda39a100a976c0cf08654bae2588914a5d30e14973c36507994b961dd85c88afb12e42be90c4a5c712f42fe85a10c954b8623d8c728f431e5c25e846d0f4144be2d0912ea55f160495752df8abe18aa94ec58125394b762c689a8a5b7168c89f5165886e17448b252d9897a2d3a907c2ab0bf2483a96bc5d90892189296acf0b0c994b4e0e682baa5a3106c21952cf886e1142966c77324961842243c5a10f021dfc8d090d5198a121c89752cb897e44ba964cd0103954b1e2d185b6a58b15642ab842522514b0e25f864aa58317e43085165a2ca115a95fcac9095a2ae2907c1c9241d4aee0dc81daa5730e1433f52b78b4215dc2e3864ca56b11e46e952b3839a48928f7c5f923dd4ac639386fd066d4abe2c68a0ca55b03ec16052ab897a45aa332c3930cc94aa60e992978be64a5a951c4b309622572950c36507a14a762c5858d13cd1cde3978736a53316342c48a06a52f072c87387810b9e441294ac041011d4a4e07b846b1e8e1852948c4b109562ed28e0c4bb23814a3e25884ab176119ae07d866a977b4a3c25684ab17794a3e5f684b1176d4a3630585090bd14a2625f84bb17b125e69448bed095e25e2944c4ab096625d2943ca53095a29a2942c067024549fe2f185d924fd4a0e941890b095e29a2941c4ab09662422940cbb9095a2f9a93fc1f10ab949ee872860ea4df0dec6815267887e11448ae926586ca497e024838ca4b303dc7b35253a21a144a928d25112be12c44bc5251896a12cc5de52479ece03dc8ae5245a48a294c25a890aa48b12c42598904a48310fc8d1c04b008e115a695c5a70fee468c6954435886a185260ec3171839340e2c18d03102148d636d9234a47f169c2fd864aa47312fc5e952358b960aea919c0cb011d48c625e864aa45f182417682e2a4530e4c23992290c1d48ae3ac877ea4531e1c3af85369e3b13fc2d38f1c997b14bc29483891979489e0e880671ae144367c482c0a19b4434866522585560aea460c371118148863bd87670fed481e2c19206a43b161c2c2898ca4231084060520ba41616442c789e6a417281c2c98bbea40f161c2c289e2a40b10842ae51ff809e20b28fec043012147de7c482bea3eb105427a466b862e19aa8f8c415079947be2f78c7ea3cb12f448a51e386d610741e651e189f6160c890d1210a1d4436155910ca3bf0fa420a8451088210fc26751dd882a10ca8edc6070ab94766094894aa3ab3d1c30751d3a2c618528e8c5fd097e480a8e6c4cf082a101240bc079005e040c40b51c58056133a8e0c4bd179532d61c38cb4a37b0c243e351bb81ca040a8d8c5eb0bda29f244dc04f113546b6027886a9ddb0c5c7764897809e225a8d4d18f0a5d34a62fb8d28a34f00a40158221017e133a84bc0bb017a425a8cdc1810655459e0928c88a2cb03dc15e514f8ca619028a5d1c10c1d45163b0876ea24f17fc18b864ca20f03dc0928166a1d30dcc2674d4f8bde353a86cd23b22c6072a84ec4210506425a0e2c1c5036e14a284bc221005a133a76bcf691dae1e92845c0d30865421e3a484dea037443430a466b8cd63d9a802c55f0a023d3a33fc55f0cfd3fee8d08ff78ee216da7b4c5fb1ed13f4e27d83e09f9f34442dc81ff0a713e2e235915a9e9f181c2aa4f4ba2920b027a4c107229d3d1e8ab87809e8b12fc5ea4f2f803607823b1c1d10ec53c7e05d81a0838332240e0879e9a1b34343074f1d872614da789c31516553c06894855c8ce716843394ef38ece1e9c3264eed9952433276ec3891db707642964ed7a496072a76ac5a31a553b4e0bb80c09d9707241604ced8e4e33b23ffc04f0ffd3b262f987b09d7309dc1524eb5897a29923ddc04f0f753a766408cc49c4b02ac0548221005204ea70cc319243e380e91f864c9bb316246014dd3a3361852694c46f18fd318e2c4858114f5000613380008ccb17ec332424f8c6e093a131c0c704c5) (ReplayFast.packedGroup 6 0x10baa18c2d105b215042f4542f871a00ac081542d8282085aa15c58d0b12275aa14c0a9017a10baa13c41525cd50961db84a0a84704eca0cc0172831508615983028307060c09d541f830e488aa0ec04b005e0e0c0f1541b80de01b4731541980560e329cec02d00564e72931c50124c5505e0de827f03e950560fd80bb24453c2e76a82971e150dce1b984a7094614aca09c365262d504614381faa3eb13148fa84a0a81f0a2c2de41e38096078aa06c5f50b4e192a1b9c5e30946129c1b99316a5531634954540b8b424d9c8c947eb86221dc43f5434f86f616dc2da834ea7ef054418893f6a813432c22854058ebe1e9aa00c5890b423fea9fdc6db0f3d0c7e2578726863b17ac25a8cec85f3072c3c3866d258d06c617c81b1063e0c727fdc4fb0eaa1d9c9fd850e9ba717ac25a8dd29e073fec2bb4eff80963a3a75ec5ed1e053ade2ff8eb722a936760bb813a981b055c0bb813b003a3112461c599053d0d160df81f886770d1419d8640915b05cc60648938c1a120a404c8090906223ca008892909317f475b9236901322b440480b9016a134442480591eba389c08a8efe915b501444788c308e2202445648c3901202e405a84d11b3a22b645688c29b3b223c02e8059097a36747ae81151d7922b64498849a2ba22b2404c88f281222b4449940b1012230c2f980f7109211f4775540ba81222b405c80b509a2367444780a700b6502c238900303420d341019040a817017402c8f3d20ea117c8315409817202d4268843f0946007400981550205501e77a9032a80b11f4447473582521cd2a01c2ad060522b644784bd097622b2a00c04f27ff12f444353fd8b4641ea8b2c6d3055a45942e953fba69e07241078256a7f3179417553938a02017402d9392a7ef0a2c1aa4fcf89f216243d187a50f4e1d443a9866d1f9d4fd62cb81af0a594b26148858d2591223e027888ea7e70234635536d8b064db29a7c583269d3b762cc8edc9023160c40848618b2a2182642c4b119094f462cb93d0a36317bc8d850258bda40927eac2011fa9342e2568660913b034c68546a5913a1a9491d4ca9995218429f8c2ad21db03ec87653ef84fa34829a3d34720654fb62c0858b178d3b8e7718df7022a3cea9f5c25f04ba0a6411053e9897645529f3c31525a94f96039807908054f8e2758e28a7c3236462583fca5ef17642ed80f4a50f4bdc94353df8a060e0c2934001818e00029eec31514414f6e2f285d705c94f6623b847f11114dbe2f9936ea7af182c2ac4d29896234a29eac43f088645ca9e9c3d100714f4628281d70a5107160e28220a79f02ac78f53cd82ee45ca9e5c211046500fe1e1803f0d2d4f1615693c4a7930bdc832502d839a40b22bec4ab0af94f1e1c1844108ad4f069e08b17095a2c0a9e0c4ab09622c0284cc225184141fe3248faaa01b083c610500982f6305c0d04f93a13241fa3e8d0090fa23e4a747c07927813a16742900d1d1e08ac7d24e85a78e08941178e84a78f39d41138f98a78b0c5418153c3878600e466186aea13342543249098a70b04e49c2519d84ee087201fd19d007e089c0304c79805231e29e0c365005d4efe1e8850306ca14b2140c28104414eb69d6899a9987467466153bd8ae608529ddcc1500714ee622b85d90bce110c86581b518bf0b9c62f82e2a76f10fc97e4d679ace37da9b7c5fd26dd41e614281f6826b04d40bc80f4999f17fc6675033862a0cd2816d30b11761e7a6f2cde5205a0eac8195049a09241d432490789dd3111c09c8ee9276b4c5c2534ee98942128c1e68139224904de09b84a29c03380477453ab8c164e9c2f4539ba7364eaa9cfc31515093e1e59384bd16293a569cf8db31d2a3e1a979c47d25e5081e0e68206a76707343cf53b185ce4ebe07785e8a75b28ac1088a82a74f0ad49d6538780b602dc9c3539fa74e4e7a9d6c2b7005d4eae577831915454ea625b84a0a74f08140ff8dc6a74b37ec81382031fd9457e21c84bf22bd4e8e865802f01fe114a9d0c08d08014a962f382e2992717bc6494f43862a4a92700cf43022a38029cfcfd11d2a37729cec2b906cd4e6e18b831515254e6637087a4a72f039c07485e8a72b0bbc31353938abe181c2ac539182f60caa9c7c2ad05562a329c6c81903953d9614b8f64a7170c5476a5389852e4e0a9c3c059016a0cac170486b809e0a5c4355385888e128a9bbd37714654e0e2c58cee9eab0a5c7aa538193d611d44e9537f8b4244fa64dc31719354df623b847f13a14dee84482ba971f2de42568b8ea6f312fc8975377897e28c29bac04f0fb94dce2d0907ca6e311041bf8450a6df17ec5f1536d89f615da702c3bb06f638129b5c5a11a0218529b4c0671b7d4d9e3a88ff6a6cb073c9ac449389261e429b1cef50c9933ee2fe84bf087233ec32551f7885610a40604d298bd634a2289c1d323ee144a9a8c4ad17751db6283876ca59f160c9a84c9586ee4b3a398c37f08ad119e2fe8107192a1cc42334d0d8be63432406c58310191b2636486fca6c30a4410650e58b22160c506480d8c1e4394406535f832203023f4c7e90edd4d76148935b80ce08329acc583052e23bc40653578bfa10e425f8cfb0c9d4d56083847507263d3242ec85d0c9d4d4e2d0864b26a3480440642a7854e15e244ac2970b7113662fe85a1112a136296cc4bb25b1)))) (q (q (ReplayFast.packedGroup 6 0x6a61de8e4500aa38cc06b801d0046529406180c11c92106420a8e4d0e1e391a075c029035203aca5583df1c7903ae09281a905a600a433e827f050a38ec72080eb042519f60d494a885a70ef47228055003a008c01494a5080e10442078e511c9a0a1c0fe80c1056e03d422383b8835300a40d4828505a607d20d4c055024a4bdc01481a92956392471e884f04f230fc15b92728353390472785471ca206a41de8e450822084c2a9d1cb1c75084e1de8e4500aa38cc036816b01ae09d48df845f1c96118472680532492084c93091b7185e216c0a283310aa506a61de8e451ca2104402a8e3302d601b4029827501ae00ac01494a5058606a471e94ab03ea505c93080bf1c7646dc17e8133090a133c723867d29651ace71e868d867a0cb22a7c27b040638f229ec0551c66007401194a5185a03547208cd7058e38e21decc2b082e392216ac68d10bd06a613c80291ef903ae16181f880ab01540758e3d04f252bc72440eb9e2638e471f82d72961015602a8e41211e38e47898e3d05aa38fa02ac0eb1c6a035c01486b300aa471c0d4842708423934723867d05fa1b0a0d4c6b301de03b462181a90a7a393a0d4c5b30d65015601580ed01de1acc0758e3502da01b413a908f1c720154a5183bd00460074a52854f1c9a39240d4869f9e2638f22a7cc43081e39142a7869ea947007401194a501860304a4dc41b1c911ace00e8023294a394435980c30182392420c94a28d87088471d46b39ca203ac71a816d211e38e402a806d04ea035c0158029044238ec0d582fd0d8608642b98e4729360ef48e38133090a1acca51549b8056104472487231c891b0e036827501ae1b0c8fc91c724c204cc208840d090a391489a8e46a11f423ca4d54b1a94a488aa54c02903ed526e01481f484eb52c4130802903ea52c4a4d8e5104ea52a2a4dd4b104c200a4a4d54b389a63932a58ce3904d638ec13080290441233615a927f251909ce13984610a6a2332a57cd5f01aa52946218e39040238fc71b8d23069a2c6e125824716354ef613793bca95b19a442f54a59c92357c05e80a9254e5292a55c0c91abd52a61698e40a94f15340fb549ba93607daa52c17919f9528e3248e4ca9433044894949f86da115a7bec2c303e9002e72482871ca202fc05d86491c9a13a4268400982e2014c163800723da46fc906800b03d9001e00380091ef95276130827904f638e472081ab058e23360f6868d11994ebe07693aea937151c727549980de09b48f64c8386ce320aa4bc33d1c7d423e16b8e3e85a70b4c71f4f138406357a2a1c6f91c8d14f62a1853c9caf165c8c74d8da11e0eac70f4a9f9e262d9a547ca9f062e0c545474a9d953a0c645734d759aea045c6c64e539ca608ac1128e569ca7394c1138f10a92b00640488254a9273ed47f682011bf5524618a83171519523e078813aa73f0c5c9cf53218bfa4c82731c31521e931ce2588c729147165445148c9842201e4039807700ea01f47418e63077604a443248a3870a4f92450c8c9114612ac45048c9895a12c4464473989722452248c3bb0b0a1ce4248548d8456089c76348d7895a235aa45c59921e53dde0948f76a913176c2f28554a90f16044765347855a4d1aa42c0b3015e315c24084caa907165c41a4d538b2a354a6b2c07300ee358e6b194831ac208946b25483844e08ac6d85481816602c42d890049b0b176c6c24dd7816602bc2684d639ac636bc1178dd6a35702c405791aaa8ff0a9412a4cbd8b2a32f2a3ed195057d3d1e7a381caa8f7168496442b9805a00ac15c54798b2a149a0d7c385035e2182a3bc585096a1c9a7c4c5831f1151d601584450307129c0c184a0a4f749ec40854738c62516aa38d471162e12cc4945471895e12ac495546f86fe0f24635546d878e13142505351896212d44955291a5224d445f54edb8b2e0e2c76d546b84ba033404854698a0a075c43053638b0234fa158c31526c640ca07cc2b101f20af2a33c4b30e4d441618a92548a2344142e785109a7b17e469e9224a8cb173c15d54638b124a5aa19c3ed019e50ca8d2d1a50a1951861fb8c76995317e46544307855a084418352cfa59e05429a0c1d12719180e3019340a8bf20ec10353b18eb21b427fdc28b1ff5474e07b91d2830b0b8c1738185276204328e9d23b08d6474aa2ec4a711be128216dc5e90aba06fc16d4fbf9b7a0eb47df4c0f8032303a16dc28505b607d204bc041012d516e0e89296a8b31404a2bc595070a149a9f7c5970a513f6e1c284509f23109c9f74cbf997e3e4410182011f4d3e467c882051fb551560289454855f0abc15e545580a6015c6cb5453836a1e32a28c62f0c8144e62fb84b92271490e2fe9242a89f4eec1b28038a89b0124228544b86320acc18048038872200aa24c5950a5d511e07280e90945227603b828311390dd61e48374a54b17649524a9f95d60c6454f52b7850608822bbc581288e1d9c2bb92b70b8245daa23c7a70ef616fc3265445882e0e92a21cfb5204e07fc7f654419dea1fcaa1fc0d309e94b360e681cf14f9286696685bc934f50fc50c81cd134d50fe0e881cf13093c861018f20a87b07ec0fb82d9037d50ee84482bea873009c1c6543784420952a1ad3970205458e23985f70c1e458c969412d883e04b2a13c3e9284d04f6242813c83c7148c0f15433882a) (q (ReplayFast.packedGroup 6 0x4dac145940081eb072c3c3866d0c16181c2ec80f31572162c2db85a115ad03ce2418fda81d708141da40df8312134206bc0cf011d026e2cc93a080bf17942eb82e280670fc49504027804e403c1158fa6804f08bc1138f9a801f0fb4643801b23e1001e6638006801706d46414009882a13ca003c00902e6392472780070c8e3912003cd5f000e00241028e371c7e302402f400780160a1c728827f1c7601bc1428e4104c202fc00481ef001e391c2798e4306b2001a007ce511c7601bc1ae80078a621044a558d5f00a2001ca5282051c6e322c72183ab073247a408691ed02e238ca005c05b001252ac6af8051294a310c72491c91c8e01c40058e4508120d741028e4f001e38dc71f8e511a5a31943f882d705a20b6413485310a82390471985e902e247b48f48399075a0eac72584491c85002e724805b294a105c06080271c9e153462540099c9238f4a528e4f0016105c04d8e39006601746998e3b035610cc0078e511976002414f88c30446035c35691f9277a150a06bc29f1abe310c100885f1c6e0b0c1238e3f229e0bc204dc2790a9a20f2019c00b082e310c06f800f1ca2529402e8d331c7609bc65d83d5001206ac150827b006639041f583f51c8e390c206857306b60f0438e8721241a1b1442f83190431002e0048c431c8a026c724800f1ca2035c21780eb00160f542088d5f04ee38ec01983eb07ea391c721857307560f04385839881d70d741ac8e4709e6390a06fc42f0b5210ca06bc0d71c92357ca528c4304020a7c58d8e3681af496c71c40c3a82e1b9c12e409b817e444471f403398860c9471f4009813638e429880090066394429a8e4511b2392465d90ff18d60a7a004c09b1c7214c47278009186a0a8472880bf0a6a3914266856511b2392465d85950805002604d8e39053214c40048e450a6a16ac72840098a62529406184230012109472840099c9a525c00440c380ba030401383a6813714c472782791a7234ec7248c3f05420c2412e85970ac902660df81f680bf05cc6ca82d719f9003e02a800f1c950156069841b254d003e6af8007294a11ac0868cfc801738fc06a8c3f064a166415040098c923902003c3bd1c8a03ac71a8007081e10247268e471c92127487e4007801239440618e39000e393400e80231f221a7a004c009000e39340d38e3d001e015471980c31c72002c13a83bd1c8a14d404d4009801e030c71c83bd1c8a015471982750132017c72885350012037c7204099817e003c0618e39000e39341de8e4500aa38cc06b80992956392471e853d04fa09dc0848e511c761a3c29a94ac80bf003c0618e3900aa38cc13a80d705120a0c7208e3b02e20b1c415400f818638e40038e4d077a391402a8e33294a117c725800f2956002c7248e3d017e138429e827d04ee132c7288e3b0a6a217c6a380f2801f0ef472280551c66117c72580c31c72001c726801d0046003c0b88e4109ca357c02f82031c7a34841a0857080bf02fc209400f818638e40078e4100be037e13d869e80bf030c71c80df1c7e0b0c0078e41294a3c4c359400f877a391402a8e33018638e40298275058e042c07a9261001e0e540618e3900aa38cc02980d703d2197402f8d5e801f0154719827500a647b490691e9018638e41de800f1c89037e08580c31c72001c72680eb1c6a00747898e3d01be3922085c10b1c7a069e06181739e2638e2085c0c31c720ef472280551c66014c13a827d04ee394471d853500de467c42f40c3800e3934061827f1c760a1c728806f04ea09e471e94ab00aa38cc02982851c8205c4344810b01e602fca5284d281e703ac71a83bd1c8a121424e87931c8d030e0758e3501e600ac00b801d004600a462181f503ee4eac2a08e4e8017007401194a50186030420c8e48800f00a40038e3900160a147be80071c72002c14280551c6605cc1de8e4508c209d406b81a7237e01bc2a941a7805206a2005c0071c7200a4720800b034e52ac71e8279035306a429881f6834f39041de8e4501ae0154719800b115a475c0038e3902e611840298275237e526471d827f01e9002e0038e39058600a400581f4800f01547198007058e07b472040079e2638f41de8e45034e394429a81ad00aa38cc0b9846104ea035c0d48007237d07b67898e3d077a39140d38e510a6a06b4a5282c303d906b61de8e4500aa38cc06b827704f638ec72082c705aa22b204dc0091c82026c71f41a79e2638f402a8e3302e60ef4722846104ea035ca52827d294603d48df82c3042503d6014806f0d8503ae0758e390d3e03d4728801d0046529413e824901ea526c72840f581d638e402a8e3301ea06b471e94ab034e357c163854f1c8106b607a80bf077a39140758e390a6a0154719816b01ae529413b827b1c7639040d5949d05fa0b1c139845f0f1e393472586ad236e392462e813281eb0ef472280eb1c7214d402a8e33294a03d40d694ab035238f4109c2c71c8207b63468e3e835b03ac71c869f00aa38cc0758e39034e38fc1638e4101ea529434641a7877a391420880551c6605ac13a806d00a61a2438892490cd203ac71c8535001f07b4007839900ce357a07ac3bd1c8a10440758e390a6a01540928e3302d601b4029827501ae310416182b701ea10dc0d492490d1246fc334871108c63c4c0f6800f034e06b41cc86b526b5) (ReplayFast.packedGroup 6 0x12f46808a7f0b564ff21e3c663143a0bb453288ad14ee12f46808cb1078e422c837466394ca22b453b84bd1a020b0c0838dc1086e128c4708f5d1ec2188c3314dc194ca041c4568a77097a321c9214d79876e10fc9d44d5fa84204946564d47895644e269cc8ad14ee29bc25588ad14ee2994237913914dd34ce2d18c969a5b041c67e47fb94f61fec5254d1fa226106405484d09a2322b453b84b10869340653288ad14ee11c46808a8322fe434a680c8ad1a0205f426884191496019c6fa86231c45340645683c5149622b453b847108324cd21b0c17d06c133f618c82b3109133762c585b6998f157c53f82971ed2168c89d85ba997707c40e34c8b8902456a643c319145122b645684e509d22994525806718cb11d470f4c5d8b463f3c7b44c438b1600d2619c2b30d292c6e2fe831506363bd43274a998902114a071c481021a038c0778452892712bc094849291df340430848c38a022182456c8ad0ca62a0c2f9865718ba28ea456ca65118630cc5418b1b14522a644568a3a9187319453d88ef08d630cc54186150f0e1c5c6218a3b265626646438a590b32230a643c46b14960dec641c067076931966218a3b18ca165c461c3090c8206544614c6598662a0c477846b26562662621cc4318671204477cc331476063c27a88ef1506456c50e8c2b14de29949118107097e3d74620c475149523be6198a3b032a31044618c6511de17cc6318d3e98cb3194a418998988330cc51d8195122212bc62084f498cb16347644c3398662a0c2f98c5d8c221e2c38290331451310e54185f30c2230b43c34c41985629ba619cc3314fe168c2fd82b1145130ce30386250abe318c617c297006930b633682970b7930ae40d9427196130262c68660963718bc37984bf14dd2a662bf858d106a2662477c47714c9230e488862f0282302c514812914dd22b6869885fa4ae40ca42dd21d1a7d20f62af848a905750fc21784f4902316049b54227a0323a5c11390288fe716842d18c048fd316541e48381080514e627f85a70a7108e603e84b521c208e21efc29107bd1ce62c485a126ce204238ec7e90b6d084e2d18212845f08bc7298e54843312b410c470f81a20682346c2b906dd0e9e0f58107059d0dd6083843a86430dd436986fd064226741d387f313790e9e1d383750dae1d7c3aa8321133a262c4ed8fd313ae1a349a189d88d1b19543038625089e4be21d3c3750dae1d544c583a70d1a07448c989da8d1f120440d43a786ea1b5c3af8321133a27649a189da86eb262c190925913390c86387871d074e26f439c915b08d60bb432a860913161a3c240844f089627444ea84bd13560ab419088f1064712cc48a432193a212f42fe868f0fbe1f74185810106ea0c441908323246e480c3d184ab247a274c1818125032232b4253841f01810dd634787df0fba0d5493a891505ca0b8425884ab056a4e9c13c89cf13a6529c1ba47398e1e1ce21d3c98b0e3a1c3c07b8739074d1e4e886887c874f1e4c4eb81d1074e20a637e900a8f27157c4ec878f9e160c544d547398b16273c430942a8e3b122c4de870f0c12262c14f82970e3a275c294852b0c76113c312471d83a23e9a388d10d1a211c3e4c5870f13ae03dc27b86e68e1f03dc38785e50bba13dc2f1898b11ce27644ed859f0b0226ac15682bd0dae16ac3af866d0bf6435c6fe470f8bca177427b85e313160bb44de82970dce275c47389d913b6167c2c085b90ef21c2e382900a8dcf074488683e08d8712cc478409985ca0b9c14280988d67147c2b246ad896e32b234fc48122611a3e2f7898a8d1b157c4eb468983a217bc3bd86330eaa1b6c34445918b22074c3a886d30d135194287405380a60144090467d8e0a40ca338c8190c2919a618a92368cbb0ab49bd4647895611b439c45b58a8e5042117c07b1ca63c3c1178f248aa70dbc894454f815630ca2a1c0cb012914f62d0934e879710541e543bf88160efa279c0470086059a266c2110375132e2bc8f5f0601125606584638082024221dc0fb023a4d147b3440f86de0e8a206cf4315311026263813687bf16342d188ef1b810ef6659852a874f1d4436988290a1d0e662c5831c872b160c75e43598bde43d217dd0071f96080471842f18c220a5c21d42d7896a18ca16ac4b519b90b4e0338dfa856f4cec2dc42a1880a10041b284ce851300ac00d8102850701e402d8287242109fe20a83ed079d09de03c841f1a3d009e0138e911cee089474442758c7618fc1aa42739e723b8408a8df484df162c2c48bb084d32f3425e8be884c33b8c1308eb102363642130c119022e35e2124c5d90bce0b92123cf631c5e0454783422b8b3210ba10cc3bb119e1252109c58909f216dc2da850c8017016c00541ed887e17cc8ae845708d60ddc93d41e9855643b20ddc581260d06b62cf85b68353165c29641a787064bf207ac6070be2176407a8b0d14be120c22992f301ee3baa07ac6070bb2069c97e8b25034e11dc07a85f1020e182c30385d906ee06a46818b2083530e142418453085a32e47ab41a7821603d20b9c1bb256504bea25921f042a0bec097417186ee0edc9f9410b86320acc08384770ce10426108944a81eb182c07a8ad3021226949548a16821317c430580f515a62aac084859915ae49bc55c41098c16430c18680f515a6072c3c38ad70b12))) (q (ReplayFast.packedGroup 6 0x46408d832d00b2007c4fd8eaf03421e32010c1df235a4dd414680a7016e0a7405a801f033200843ae815f13f6086c6b149fb80b627ec08c8fa504023f624fdc05b00b23c441cec2011e31077e8d69375051a029c05b829d009e0164009801f03be22440e78db11e2204647d24021814e4dd405b829d00b2004c00f839d004227ec10d85af9ac63a1408c822e80430e741969375014e02dc14e8777017201640108013003e0bdc9c9914f0b2a024c1e6821b0b5e225c62a8d62854b007c00982a500b6029c05b829d03b632fa6abd14109020ba2152c32d054a068617b8777016a029c0d08f6303310a9602d80b7014e0a946ab8cbe9f37165c8794f918b2e44227bec7510da651941f04e33855638ca7b2c30d011a166412f4f63861a165c8a74f5d88c23cc2196d38723fe02dc05a832d235a029c15283171eb93d8630386289ebf016c74a4f5d852e40720d6c58103593d4e1028dd09e4b012499245db8bca176c2f085e70ab24cf4a444f1385660ab450b4f0f83ce0b3a151c595070a0a8a38ad397089a1c52783c505036a14a2679ccf326d9258e4b684bf12c53b4e03a8ed29ca34c0c7288a688d9f1b3c53b4ef598a200e2735c06b00e239aa3e5c5a10f953bce4ba84bf12d515de2d085769dd301bc03580711d053b8e86584569d7b117c22e9036888f015c20891ea888b111c222802e9d6b18dc8e5825a8f7f1efc7a94eb3987e02fc7274e9182fa13d2744c6110f02468447782250af13a0602181e09cef11dc87b4215835609ac10a480580ee2012729c0a9017a10ca728c4bf14bd206640c860e990345a464081ba800f52340034e4f81aa10ca726d2f308e22e62725c06f00d63a0241dc83b0419237e9798b8708f62f6203fc07f11be114a724d0e51412161c6014e478512207a721c1c90f3d38fe1868e3f12be24cc1848941052e162c2de87790e0a0c6a71fc30d1c7e390c4be4e458aa61572721c30d122624cc18489411c83440436986fd206538fe1868933061225044898e3f03921e7c36b89510d760a5c9ad4e3f861a0e144b583090c7e230c43089810a064f8417b914d12a138f67ed85e310c138ee0929254959b17b456642a18c7e0a82181d23d24ba0c0c2e890da9c7303ec91d8e37a68a38d623d92849c6717e46b44e2f929212bc5c44e25802a50e2707c3151a9137f607d89249b8318f427a84b71ec936366bd81191d65352619a9257039535162c0838e8047008c0814d398b42160464b4d118b024542344c5890d11343e0bc8cf89a03074432e4cf9a87e0662663c0fb268d32ae58184b3124d321e156811183a22442063c0c70221217e42f861498ff0c2417b4c419c4a0952616c30d0c723b6ca1a4465887212fc2324a838632455253fc58d263d14e62fd853887930f24a3a4a7b8b024d3253bc5872795200e2568802903b00a440e400182da0002537c423082529960bc9218807f46d401f4a5980e633e224ac15f0929292e035941a82ff05fc8cb4a3b8baa17742d58559084a18bc89a911d007128a60679460943b0c249f549998b063bca488c5831fb922b62c1935290bb17bc63f48218c0e3c0240ec0171dd11fee2c3934a8edb163499543e389620f8a3a6c2b525191d1e1b1949e8e832df425e8b8888031be41cf84008e5f17ac2f78a708e2b011c8ac46e38206012440d43f1808a0d941f8838c86870604655433986720d0c32046518ca236341d683a91c0d19468509085075e383a323c4810ca613d2207c5d70bca177420744dd820203fc3b64469850a07ea1c7c38f14c90ece25884de871f22b453b83b3150611bc2fb84690c620e3c99c8a3a88d30ecc541860f0f121d2445684df14ed0ece4568a771d6a0ecc31888ad14ee0e3c51d846909ba30b43a343b38766191c2c58c6314b20e3c51d88ad14ee194453f85ab0b46299425e8d01198e4302328c63b2571191e53283b30c7611a44568a77097a340432386510cfe135c3a183850e4e198e2168d488ca322b453b84bd1a0229fc2d585a3265235648bb4647915a29dc25e8469204a29ea26dc4bd10b90ece45683b3085a292c53b8a590b1612c423484db0c8e35149704647915a29dc25886231a1e4b8226dc8ad076610b45258a7714b2162c2588d4d25c10ece1d988ad14ee136c2558a6f0c5e522c4cc838f1476191c9a444db8c8e292c45684db14f617b49708a768c8f318c26dc3b3115a29dc5148595071e28ec323899921e618bc53784db0cfa1d32323c8ad14ee165432384ab14de0e1421f945102c2115a323c8ad14ee0e3c51d846909be1d1c33690c88767191c48888ad14ee11a425984df0e8a1c545328a4b0b2a11a41c2867f14fe0e4c03383b28c8f244453d88ad14ee12cc2348eb5204911a66208a64878f0a5c958438f915a29dc532847114ca22b453b84bd071e2a0c68683c7190e28721e3ca4b071e2a0c4568a7714ca12f46888a590ca2168c53f85fd1a7218bc680881d10421b8c2598911087e32c49c28cb507921db49d5438f94ca22b453b84bd1a020f1c1c78a1d05da10b4837438f94ca22b453b84bd078e296425884d70e8243549948a7f0bfa48c42ce87450e5e1d0c3a88107228e11a42e6838f200a1fea1e3ca65078e29bc21c864705da370450e464794ca0f1c53788ad14ee198c2548a4b0abe29ec63185ed0c8d198e53288ad14ee) (q (ReplayFast.packedGroup 6 0x47f412d42e78bca0b9a3f6c38b112d175e1c287ed1fb50b9e2eb82e705ca3c1c83c46718c2a1e2c3828781247a0c5433890990635405e18a91d0a02716141dd9220a01f48e45f35007995a107c7fd500399ce508c6564ffb887e51727eec62f087e17a27e7c0a3007d3f16791802e9f4f1ddc44d4f5f8bc613742294f2584ae3a0412d4f23a89a114a77fc3b719613b8e20b85529d7312fc88742398b2608e245dc79f11760c6a75bc58b1a153ab60f893d69d5332d407f802e98e7162c6394ea7926a12d45994dfd896629126b4cea91d4e251a6afc28b143135265bc84b5129d33c65cb84b116f132a6043838c9093168466e47419f0a252a181c31927d212ec09483030f4516963a084bb097e2dfa097c10705660c642d2869481bb03745ce8ab3149a2bfc0978b9104d61b44880426b8632435490d826b22a91e6608388488b4b1b7c75b923d04d712dc6af412f95fe0acc18c812f170d06ae25d904a825f041c25f8eb681bb04bc0d5826b0b4a0c648e184b703961e0491e9421024a32b436982b30bd6162406e8ec9063e052415e8a428b4b06ac5078917059b03ec86c426b955a291c18c8799238604943568ee283572a1451085f9055637f46b4412f828a09ac6548cf11dfe037618c82b30bf2072c75691c30f021dfc2d284b7247a435436e944b243e0b34165812502de03740d5812e99e32ab4523831903961e648e18789024a12dc3a48cad032a2e2c75c8cf1172532a657c8a2109131624a2d431395ee12c4578426b828a3b7c18981cb0f021dfc91e90d50dba32a46a485f90566508418082cd05960494135816b01ba06ac8e184b7025f32b48e194210bf216240a88ec90912290c954812e99533b7c5428ca915bd32f665e808d1afd3c860a490d89e3316247644effa682283a77cc5a103bd3b8e8ec8b8a9a932acc6a48a949dbf4e7c54a939f06322b7a723ce47262d3b4e0e1821e86eb11c41ba4ecf8e9e1d849a74ec78956251a760c77708a53ae65ce847d17253abea2386e29d5312bc25a8b709d4f12b44a14e8f926a12cc59c4e85922e12cc5554e7d924a12cc57b4e4d922e12bc5544e45924a12bc57a4949929212d42598b729293252425889429c0f16242c08b9a9b9f02b405e81989aff457422984431a4135de0e681cf148d34a677c8e0687b33a4c83483d920a934869e68166997b45742298459088611049e68cbc9a232ddc2568b8c9a1b12ac5b84d0788ee2dba0ddc2110b3e06ec8a28a7e99ff4e741c64cbd9e4a0e32659d267196132be4ea84ab13a5328652284b1147d086e186821a86272be45ce8b3b06262ab215cc2b90aa531262f185e71c891c561558d10812b033404a401380261c52622c0131dc52016009880493f7004c76944458026111226ec01309b90d0e0098342877b004c1de4277802609da46fc0131dfd2276009935e9137004c9d54897802632ca448c0132839223e00994089117004c44e488780263a3a441c013277121c600993a29083004c8fb482d80264e9a40bc0131979203600988169013004c43847ff802634823eec013195d1eee0098c448183004c060402f802600ba3bbc01321951d8e00990d08d9f1be42ae46138b2634a22e6c1c923250ece36e8c32868f004c05e8ca086670ccc107828b0fe90c4e1898ca8865b16648de40b7816e464a10dc599011a09720efc66d0b123fec2dc40b78d9e1d5a02ec77114fd016e72688de80b305dc0aa8198809f034475c40218c1e33fc66e401f81aa335a00ed3af0219004e0108809003a004c0ef804f110e0d1c10d804f0042016c176801f065a02dc416401f84363c8c00f804f0042016c1768e7c803f3c8c027802100b60bb400f805927261ffc416889100ba041c0e88d8884370d1c10d8808868f2024240805a803f008402d8655003d0cb60108059069a098205cc2ab014f03dc6b4405b9136013c196882d068e223c30987810da6016c9ba92b30ffd016e027832d105a0d1c447847d0bf202e4053805b08660ecc4418385222a17321d9c6130f121d2423e83b28b9b1eec0f487fe80b7013c44883470ec60084184832d105a223c309877f0e5a17e42b5858900b6072487385cd110e4ffc8a3405b80421ddc02d9493189232fa3b1c88f08fa013c196882d0bf2341c2cb8897112215ac40681c91d4d0d1e0108657065a1ddc02d82f3003e3d7ca49918d06950cb6404804f110e434c3c0923d0da611dc010877700b6016432b888b05c21ffc196830b10824ecc9a089fb0fb90cb600f87ff009e00843bb801d00261eec08180fb05821d8c19681cd11220d1c7cb87dc9117013c1888d0d108212dc25f888b195a0494a0187fe9ac7160497f49fb9f2e2242435cfc71c4e0804801465b9b9e35fc6de44a583d6196a05bc107016d007e009801f094a076a196c05b065a21ac6b981ff1aed21ae10082051d9d129601083090eee004c00f9016865b016c7628d7104063b1a152cecf1aee0804763429d8bf2286205bc059016e366a10dc02100260164130801d03bf06540814021865a0a949388020834312dc8b540b5894a362a02ec11b02320804754402190123b0402791ad00ba016401080b5052e363c7e28de2816b008480991ac804300841968777003a007c05a80b7022a21ac4fd8edf253e1e347b182f6816f016c02c8f211e6102d601091ad052e) (ReplayFast.packedGroup 6 0x16342c589ac89e713cc690804324c1373603b8073014a02c4a3f49cd891e37340ff8de28d930a5c4e6423384661b2498542318d9208c2947c58d251d3b3e767919289e713cc9884cd999b22c924e6c29113994a8e9518975095a257a951c4b5095e2eda915c0f7019d3366960922b2685033e66c80cea37f46fc69f84b111e54a3e14888eea50b02f409d527b852e452a82dcd2124f64c9a6ecc5811bb104d6832813520b54a064c084b51789207e40f9419030543a694084f481af473402080d7011e0ff405690e887734a141dc841924dd4a3647b92fea50b20ac05e8cf8a5030ee49374ff98b8e3fe2032c065026549ee0229260953b524454e527388f22782938cba116f60eec5c841fd817e07f2937ce910331499e1c9847520c14776470941f1959400e8ee8402903f4a84a099003103d49866908093015245ca7a1c5710825103620683191e862b8a85bd0b721260ea4852525ba8d6095a92cc58b0b122f0292bc6530c51484e257912189662eba7fcc5ed22413fce5ff84bd17c93fbe98284a29fb325dc40892509f7715ac1474e4f8366393a20cc419085d38762468e1c89d713ac9f14f8f9ae207fc6b94dbba16e424c1d78e22900b071c402855c81bb454c06e405b9b76016a7b0c45111461dda7a9c32d0ad5372e32a8f609b774bcc90948c99fd2046478d488d9b9a0ea46e54885910a3fbc6df82031f4922167ec8f531f1d210e7e39041040a389a3efd4451b761c8a3dec899110a210c3ef87bd1192223270dcdd11fe60eac7fc4dc3815602ec0cd436f86de44942a94dbb8a920dba6d7cdbb1b8615cc6d74cf399e6464a705cddb1c5615cc70d403f807e0d52275c4eb1c1531c623583af075a31c41028fbaa28b33148a28848a4ab168438e5153a0be454c6fa521388f611d45ec5067885a1942197c46120cd062605f921281bf062406f80bf065d49260f88184a09b132468a5045a256422a814c62f1f2d40468089045209a15cc2a3904e9e8b0e2c0808ce69d4f228c1c28f4492a72e8c2578952819f033c0d74c1ba052256a49ecea7183612d449b8f1d1279463e25884ad096a25b260dcb4316663c745a440cf91460e142ca93c7239a010c6229469011e02b406784cf228514de7488c1a89ff13fc2d3923f08b614da8c6d18f096a463247bd249096a12b447b524991e612bc4ef5243a48612d42568928a4872c042578926a47310fc918ca9106ca129a910c4af095a255a842c6310fee421491f4f659eca1fd488a809b036e237c9c291a6a43f162c55d50cba1962464256891ca433247c2578ac8a4231e7c54551f9a3f24fd2906d2ef257d480e2568972a3ff0c6476a4ef180ee01cc77851fd835e0e14a3491f983b231128f5c4b10f61228662b88a0a34b18342b44dd38b0a374a8c7c905095a2422872c56927a137f66fe8902992b43941ff45d3992a174a776c4fb2349326e2c08726990716548c7944895430c643394a91887e4ed465649cb939611fc23b8b8513962a4423b847f154d2a4664d89cb08fe11dc59a49cba3d6272c550885f1521272e77685f90c1e1e0436991eb1906272c959838e990747ac2fc860f0f0e1c5c3c086d323f20e3c7b3922501ee07249fa837719062cfa8fcc5f90c1e1e043698b65071e47de0e89224a3db03ec8f682c0a3e3166477c51ed840a048a8f5c61523d31e1c33691d98b0237a28ebc1c901ee06ba8e8c5232229270614889c0809f3d94027821aa3930e1488a51c789064572385c70b0f153cfe08a8f3ea387040407f8896a3834454443809aa37f12cc97f51b783a2073c4c44135875637ea076c10f244603b409a50ff8b0a23ca4aad0ff12a946b61b68450a33f17bca3b44658bfa119262ec5fb18b9351e2378d46a32f160417c4817a0aa205a8b8c58922e13ad631c8eb4903b00ac40e50558a064152735c06d1cd51cc622087308e1b18e431b825f0e1a09728b2c5ef22c93c0e329939495b3160478144918bd64ad20f4c5f903d10d3e256849084db163c1a741b184da06c2300c589281514363008f1c89fb16242c08ad886f30de427e850ca31b12bc528517f8bb231228bbc6f907f945ae00d808b0092473284dd09b215e0eac7185139a51e4a02803d13912b90c167fd83cd017a0c14803516983963be43c35159883610ba801c0bd2005455622685e8a29b228497f4089811201328a3c5a10ee21e8c9fb85b8a27744e44b984ad12b944e625784b5176925de9518977096a2eea88ec3191445444e9cc8150a21b0c640a851018c7618f412b50c1821e32e42218452892710e425f849292b3256425a90c08baf16542eb50ff8956255a87ac0e50dc5403e8e0900e9e8b178c984889684d309a425d8f44a1db116469b8d7ea1c3438425984b51571439600d808ea1c32464258891e92ef4a8c4bb4f079e0e095a86dc2f30141435e065825aa1a744bc6bc8cc4a1a33fec8ae49d3939e12b44e950cb896a12bc55b495992de12b44ac50c1895e2ec2850c5810b1a276a80cc38310e1147628e9018a0ab0e04a3c4e5d8a0239741b192c4877b03fc08083bc90a70e0c82a457b84220c1c429857aa13316342c589e4a11f195c8775085896e509283cc0ab18ed4156280838b1f4d412e0f985b0a06f31a49685029895e12d45d94fcf9f9e00e2812ca27062a28d280cc4490bd12a5e0c08a969e0f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb642a5820085b3003430685690cae14a41828c57087e4f1c22b851b071620b47ee82d9197d14a629485dd0c81080647b87b1243a08049f892608a9717cc3d89213231912469df803888fb15a49f743398ad246a49e8907885cf0b9c29442e386720c941714187830e32b2183c1cd271907a623f84771289025623f8d06801b272c183860d012a1f140f4847d012a183400689cb061607a418387c50b2e217445489ad247212440e581250f021b4c91e923b191203dc107915d04ae11ac2a547c58b2e436c41a4307812a07a43e2830708fb483486192fe860f02543e2847d087e07a430690c325fa185497f92390f02049491e8307150e12c4546430792ae12c455d8307133d255e56b83071349217650885f323d6285a38cc4b119dd12465438a8d150a12c4248461389623b2223eca11130a285c3098a12853b16044ab40f593c212c425589de81d73b6c80c40b995be2b8c1d88aea812b17e4006885d13960c2c3e280b901d603d42cb86110f021c64803829d08de11e404a8b6e853b17e4308877f21aa0a74581910d17750a7630887870cda1ec4424929081eb4a742fc85eb0c221e0492586d3256611f44f040eb81721f1400689cb061621742fc860f0f021e1c3bf87190cda435407a859701d6025414e8a190f622a84948429d8bf218c42c089e7053a2ed2075c00d10ba1f1405c80f51836165c4e5830b0c1a095c8e580ea935b06a48e193f481eb17e4307924b1dce17ac94e89e123d6277c25587b0817321742fc80f508d602e48ae40f598ae00347a2881d112e10fc31787c513960c2c42e85f90c1a183c3c087870efe1c6433689ad0b2e3e6c0d493ef070615a401780f5012a34bc1358a189a5f17e4318826b13cd02562c584b1012903d607a8d2f04ae306e1458c1b16062a845dd4c1b8b1635f24d6c5f90c1e1e1c3368ee7183626e442489ac983717e4307826b0efd27864fb8d0b13c12ae62cb8505112e021c50e4a199bd22c1a4f3c7b126c6255e2c58b06923f279c75b89fc91f31e1c479c66d1bd121762fc838f23d218423e2c00d032a272a1f3d47b13190a7618c93e8840343fc47e41e98b02487a089c5810b162572075c2f31d2901ee6b1838e801b07a400690c3001a11ac08981e90bd617e4308878100f6401c075847912921c9a075c5f90c221e0436985eb12ae3d9c07b915d11e501ee2fc86110f021b4c006846b022607a42c5807b0f890256306829c80f7491c8c7400d812a165c4e583090c1a46a41c5925b282e0ddc0f4842d0c2a1e1c38b807b001a2a9407585811575003603d86150f0e1c5c04a859713960c2430691a90716496ca0b837703d210b4089800d07ce03ae1da8d7d040a080c7c6400d801a16045bc400d8c2a1e0436992250f0e1c5c306859723520ddc21683b5001a08141008fe7064a3f5a03dc6150f021c6404a859713960c240f480eb21c201ea075c58b022607a407583e7929247ba075c60d012a044c2cb91a90c2a1e042c587870e2e1b4c1bb85f9244a03ac50c41139396025418481e9248a044c5088a17141e433c23c87810e32165c03dc60d0b1601ec6be411383d24c04089407b851601ea089c1e9022617e430887890e92491426f429d9abe01ee12f825700f6505c1f3932f197d044e2fc861103d2491404a89cb0612294c3c087190b2e183460d8d7d0516097c12b807b282e0f9c65f83771cad02560f4811310ba0a2c2f5809508f2252414e938315490a7623c894924e61f1204ac1e9085a044c42e809505160a7447c89a51572247c0e6807d1ce523e62fc86110f021b4c959930f11f10a7660d829d142d3b9e2fc90eb256521760f4929d1dce217479f88f991f211e44a487c5133923e647c89a513c212d43e24f3f8c1a0a440e682f31f39217630a87810da621747da8f3f25fd3ed647c89a513c212d48f74ee78bd649147738cef0522262c23c89929e7f43842fc91be90bb073495990e110b93b9e90e924525fd306e2c58a528e373ec46fb8205204507a630682f31396195c0f4830901423e5a0f4c1e908d61c6c4a3c30522b91c6e94e8947183507a64e581130612165c41a92b5277e177401c81a9231631dc14a871b04bd044e08981e90a970a2c6be41138c1a0bcc4e58fb5022641dc97c91911bf6113c13a8369037f3cfc773411383d218543c09203139618341798fb50a020284369811325fe48a421f8305278e339c548838b1d2a152c0df8fdd01e200ba914c8f724274ecc9214fb58c1a15a47da5203871e480c1458810a407183417992031f6b3ed481382051bf5480e0f492032426140430682f3087e48a422b830585120c12914c43f014248e474a854b00063f7405d948ea427463497f52038c1a0bcc2b4838f0b564dca803c5810b162de423c8bba9837254c3e28c1b08e62a9260dc7c51569251e60d9007096a12b44a350078bd6168464b4c1ba00e1f1455884731835401e25a920298371f14563495392a611cc6b44947928e11cc4b048f3a4261c9a010c60f249634fc6b48021200e306c9148952804317ac25a8eb7004225c42cf897283d3162c2c6898d11e607a44cf52738b16163493989cea597523c7f752bf881a3b7c1c98a8ea0f3287483c8220813b2b844d6809d14fd2d165a292cb16854ae62b4852aa56b195ca2852ab8b024b72953c471255532ae9a88caaa4c3) (ReplayFast.packedGroup 6 0x179c0d140078042003400b929d0a0218543c0924b0da6089c97f809d000e14b431b803728f602e20d1c60b0a02239c0c2844303e64e4493b82e4817317ac1c780b90ce22c1c2568b1c806f1e04369924b0c1a0bdc2f588f7123e00dc2f382a908ae03dc15e8200806f068c305850111ce0614220844303e60f449c882492022043411e8346800f0084006860d002e0bdc113829f05b201dc03980a5015e02c4059842f006e0cac2d884d3208e4124227823d1aca1f441178115000d08f63eb83150fb5089e01086150f021b4c006860b0a0218bc62b843f1fba1d34154885308ae03dc15e838f040308043c3866d109107a63178c57087e206c3a68852837f18bc62b843f1135050e14881cd1f3903d61c1838b18ae20b440e88971fb902762f592ff27824a1c9d980f48043027401080170c1a19640a1809d0c1a120c14d41438b2e0c342b4852881732d2c6858b60813b027405c80170c1a00846e689ad07160e0c0a1846b21ca21c20a1c5f30c221dfc86a87870cda00841868597002e050c40885a10516095c1078c8119ba2d1414c8ba8828718443bf872d0f0e19b492585eb047a162c0a187b08173005c3068021013a37344d6838b103a225c23e409d802e4a742f986110f0e1dfc3af866d21aa07a405c809d0be61ec4308877f0e5a1e1c336924b0bd637a40a1409d8be64a743d886110efe43543c3866d0f02468421f8ce701ee0274424838f21b22bb486489b882872e3c1138cdd1d6e050a05cc0170be618443c3875f0cda1dfc86a81e906ee02e400b860d0536113c2248021103a1024086856905ee06fc6fd429b802e17cc30887870ebe19b43bf90d5053607a62f9847f26fa07a46308a7e8537183400b829a856b50a4748420187ce0e3a04ec09d040242149c58b4a817317cc308877f21aa1e1c3368717249602e42f5885f056a08042d18b44856b3adc59b8b4f07622d7a05cd2610b7a4c5405c8293136d07a60f48b35167e13fc59e429b8ad20bdc83b402180420a6c2f9846b056a1ec44a38952856b17cc30887870cda21247648d49096a11cc4b4429b8b1616045d5847316f1008615a85f3002e18543c091a10efe43543c3875f05be4bfc01082e1127a0a6ca068d790fed0b865a58bc30b460a5c47742df856a005c30a878b0e0a16045a5903305390ad630a87870cda162c97f84b5262a16dc2d0897e85371e2c382903316090a665828eb9176508f65bc822797862ed48af8baa83d311cc0f4420193ca2c1452b8671169107a65aa92c70b162d0a066c0bf22d9026624789cd1b71017e0f882ea807f178c8e18456802f005c066809900be0a6c3068597235231dc184803f0019069e2c087328133026400b80cd832a4bca04cc00d0c1a017c2cb830904ae097c10091910a02089c72b409385b2114202fc01726fa02542c9831d03d1009e21f92cb1fb9005e02f830b004e00343068099002e165c8d4838b070600fc039823d012600a41714093957200bc9f782b50ad100fe2cb829904ba0b842b481c4802f183402f8099004e0034216830b1a8606cc01f83cf002e033469b809300320b7a00bd2bd1a860d340d391730052005c01582e3890621c20d3d2bd0366350c8ce830b02ce06441a080a3020203fc66b8897254a0b8c97e403f8366062c01f843f034d0b8e17382b510a502660ca805f804e003402f850101320a6c0d48c7705c3165c184825d00ee14040d4860b1db60e0c41691cb1fba4efc05182e28133003402f8501004e467415a834d1a864a7497f80a10c2a214c3c0804d0da648a48c6405f804e183402f859706120a6c14c91a90ad231dc9e8822104b9017e94e80270516183402f8fd925fd017e00680990be64a74013860d1a8606cc1a080d1031e335c02f82e1257231b491c802081330d34013403f89a20f346584027801a0264280860b004e0c2c01f859704ae097c0d48ebf010e0e0c8e5882d1fba4a8419c80a103090ce61a8833f00723e6a01fc027001a02640ca860d0616140401f82d9235218dc0d182b503220b7e24190ed0202223a01fd29d007d0b661c583830c1614044168fdd25424f0c42981a30569009e00680990a02009c2cb830904ae097c0d4822798ee0e0c8e5860b015a31a4780403f98ae4532013c2d9001a0264280860b0c1a009c8d4863703460ad401f404d860a339a01fc60d235218dc94e804c804f026401386570fde089c31c803e844f1fbc006850103460ad44298c57016202cc2d8929d25fe23dc7cf87cb044d009e04c929d001a140416f86370346009c15a860b009b013407b830525fe463487b9242809b150c94e8ce708ae116402685e708861ddc277836f0f7a379497f829111ed009e0068501056a18dc3f7851f10a6009c62b928c85bf0d2432b8641256a4efc9e142b5856a32ea0d1c60b0cbe08740d18ed3017e312204cc60d01320c2c16f859704ae097c0438077135a0e0c2cb830b0ad24f4429488710cae120a16fc0990c1a0654216929d0bd618542b487810e4e228416f82e78ad216ac1c18483074642fc2738c6085bf4ae42f183bd08ad026630680990403165c184833904ad026694e85f3040218342b4828f004200341828c57087e0dcc9e38ce718da0e2c173882d04ea026416f94428403080416cc6150f0e19b494e92ff1bd225da100c3490be6183c3c086d3253a)) (q (ReplayFast.packedGroup 6 0x271a3a5c5ed236e14543a58291137d278e23a9368937f26fc68589c28f8736c47d083ad1f491ab680592070dfa1bfc3a886b913c617b428a86e50e4e12b43e186ac93c70a5c62189e314aa07349ad4adba40e31a44eb8b3b16ea2e2c523843d095a17bc56d4c698bda1ef428a87570e961c148058b331d6e2cda2d8c5d9228215c422085e70bc6177c962855319ca155211ec077088610fc2ec855f228202c4224819d0cfe18fc69040b1888217642f1855f258a110c2f385df0c4a116431d800b24c501de2f385df0bb202cc03b8553290101de05980b1015e029400a8077004a10fc2ef85d90a664bd432980e3090213d422c862905ba49b41fa85b10c8245fc8d5819903c20c342d7823d12d104b609690f909e9318e2c287f698bf4f745164c4983b2075c0174c1b85de182417b4bbb897a2c6a5dcc48f2069237e708845d1b2d03c62f481b901e2237a5c7d1b7146e07344e34b4983fe377a5a2c55f27dd2b5e8ae845308b2110c82d4ab989ba115a098d20b02612a866f98df9091a369228dc51b1ed12a1e14b88ba83bf167c0ef4a7f895a404a3f4c08d0fd210fc8fe94691d51287632b868685730ae48944a19a6864ec47b34a118a8a34724f3c1c913cb218400349e19186001a4e6d041091f3af4799845b1e590e761ce848f13c207fc4e6845f1b1527866dc845f1b11123e247820504063c324efc57109363c7c2d9495382363f5408c8eaa873b254c22f8f11073a363a4e0c4e51b3a128a1b7c44306dd26de99b845293533b646ed81151e5108ce14b89c084530a3411941c7805a14240e382291041269605f928a933f0c9c01c83b703ca4afc38449779b9e0e924b4ce011b1a046c08b8d9291ef23dc0b3470f89821c3a4acd4171b4e09524abc571211525566e782dc92a727347d0493d8c12495a49dc67107450226080808880430084496c3852891249e0d78020830b17640c249218abe189a48fc7bb04bd089e25d8226902f4f4401781d9102d24362cb801903b2022c50e49058b2e07641c591a88a0b165c28281d70a5924062f18edb0eed237614488dc91fb435c783446f88de10d247cc62f065923de0bb870e91df0e144d6432388e20c8a46cd1771bc90db661388d907460db425048c191b251148be83fc8f9718243e548a98b1a266a0d6c60f0f0e19b40d648a18bfa48fca028f1c8087010c919485f887e217a447c3851905217e3179241257520e62c685a3107121762c688399a824cc240fc4bd0fd91fbe207917d0a4d1fb626b88391ed11f6e3f6803e8faf145c01f439987321aba3e8cd3106a91f3602d8fc88f97194c3e647bd83a2073c4c541718e7205c456c473383a24782398c4c90de51c5e0e8838e8dcb07440e789908d8b400c21646ad83a22632338c2890e8d199607d88fe8cbf04a4538465985121cc2309c8c107a116b66098fee8b272ff42588bc48af72cd49718b3e830b178c2f38184830f304c0c383408a974dc44388387020211622a1c7530ee606b2200c6f90802100a28dd20122e113fe5d6839317890b9e8c782e6868310fc7f74089870e0222173c34105ce448226dc5a1071d13463a492a6887307c462f44098b1237a21f3d1c522e50e6666183c285c717543204215805a3cba04ec09d139505263628214813b072c0a482e306121e1c8f8809c8293072c3c086d30a160e3c1cc814923ee2b5c27e83bd89663b220a4c38f07320b8c184809d0b32072c3c086d30cae162476484af077a3d9c0a486e521b90ef6a288ace873324841c781cb0f021b4c8fb42e38732142c94c81cb0efe43543c085f31d9212bc17183bd09f6340c1bb83e7221a45944c243e783961e043a88fd3130d0ef64dc89fd04d626a2171c1cb0f021d44954838f09f6464c2f985a105c50e660e587810ea2142c2d69193071e4aa447e4373a43212cc255891c844f12f44b0409d813a07cc0e49462813b162404e8a110bf207cc0e490e709f60e3a04ec58f03e6072404e84b503e607242c781cb0f021d4428a837b252e240a0f6c1ed000e0dcc66f84b5044e072a1b9c1a3000e07b41cc893a844f1dfc86a8781247a24344b2892d278a3ae488781250d5a25ba100c4bf044d07b61b981a3000e35ac76481cb0f161c143c0877f0be6080425783bd20662c1c0f68b00840325744828201124d0ef651782cd15c10ec607d8e7686e70dcc1d884b51c1e490c49881ed860a07b21d8c58f1d910dce0d1858f28b6240425a87b10bee28c21a7c4f90cc90d1e2298f23285e11421a0d18f12a90ce61c28f6085cf12ac91042e58b0e15ea171c5871d110b862c592ea85bf107c72342d9861a32f214dc5891a010a662fe84da84733abc8ae420189f60804681422f852208e2113c439069d08061bb91648347068c00381cb0f021d441008d6b045e0a6430982268533072c3c0875126823f4c592422f9ad6072c3c3866d045e184c6f48bbe845f072c3c3866d177221245fc4201832a07ce0d180071ad607cca2d8200844f4d040e89193160d08064ac8ec883e710fc182881f009906a647c81ca8347072c3c3866d000e0e3c6318de8817321241c7409d9ff21ec2049c5a319b900361859450800f183400680170042001c28081a91b9a3b6c1c1882d0c16140417b80a12492214a01bc30d2051001e0108017053e003430682f7000e11ac9ec80930bbe) (q (ReplayFast.packedGroup 6 0x13e027809b005a00ac00d838123824fcc277837108a1026e027808d061a165c8e48429221246e49dd404f838a15c404d804f20aa076204dc09b01a619320eccd530cfa07142b881d9099d013e0e2908b23a2013a33ec1c51892013a0ecc1c50ae20f149c241c5838a076429193f3222a10540ca908a888b425c8ba41d983b223ba0e2c1d9038a23ba0ecc079014a02cc0ca864c838b165c0e287f5051e0d2a0e2c18b0322415440b819503b24f442cb81c5017e1934267844502723fba326c43301350a9e1538b2e8b270eec2bb43338b2603dc91d86d10da6486c37e83331841164e046830d1c76059a04fc09f2806072491e82570dfa4582172d23b23ae1e7a153c2a716d619f41538b6b062a1eac3f982e489730c5404690330dfa1b4c91e923b220e500a172d36f0c9906ae2ff8319035504262ff8108854f12e444388410b26282c5fe8b2f150248ec368921b21aa1b5c3b382ad22a212ac5fa8c050fe6084417284b7054d164e4208bfd110e12e45978805150248ec36b8755055a23a48a884ab0b262fd43f48c011fa63012443c581180912e607b8a810bde21045fe888717ea2f8c23884b9115e222497d48af897212ac48a488985c22f141c285891801221e07b91c710830654402c805178a162c5978a81055a4a044208980900b2cbc60288051416155c540480593022a0459782ad180a0c242cc8581100a210607d9150900b12cc2578bfd256a2fd2114c31504511f0e2f787268f3717f42d092c28deb16049bf400987d243e4004842d181e50644578cf6865f41ec1978f408b6b14b431b85e889bf16042c58b7888df3ff481d82031c3d0e761ce8884872f12f4237435f8586041c1cb862306be111e1d194450056043c7ab439786be0e8ca22802b021e3d6a1afc6771ea2188c7a643578966137a17fc01918750a1e24284c8842f04043bb416d82da4b340e8899a82db4b34504405781420bfc00d802b005a015c0b685ab1476130c2a280390d9a221c35f812707520154378416d80ae0bfc3e1862f0bba175400d802b005a0edc89a88870e12157435f83a9051e1e6c3784057803618bc015802d2396213c64f81f500c20f0c1af81e5007202ec05f8287242e0edc4439175079e0df438481270d7e085c1ea8057082250cc0b691870d2d0bfe3178357005600b41478397239607e42da884f193e07d42a680610dea14c41be83c31dea02ec366806f242e45d40938447042e43f417f4397805600b4358880509864adc94d81e500c245d410b82fd021e0e5c5424805814217742ea837d18c215741b587c3a33200e237fc5eb0dfd1dd630392de8dff18cc91a87b08ba721840e4938c8a2712fc00b43358d2a1b8437f8334857f13ec0e985ed057e144c2e986d08e97181c49046ad8f32005a352c5010abe181c96287f1017e0a1c89490048d0b318417d4669a80e19a200bc017148116c60e481a285b303ec352423d852207aca2f92b2845f0c642654017802e27442d88b84802f08bc11e8b35032a08f459a86850caa0b645c0822f006e2df400b8b830b462dfc2d284c90d5a2dbc9728b848d5b1954a4585ab1ab51a1600b86ad170508be4a280171706168c99082d9170217bc34289d1251e073442e822f170e12cc2578b6f16fe2df4347c3850d1d1a1600b8b83047a2cd434286550d5b2e1c8cb8b848d0b08f459a830905b22e042cb8945002e2e0c2d1945116fa1a140a08af30b5645ba342c2d91702165c11e912d16690b6616c8af2802f2bcc520801717020b660e882ad12222e1202ec59100b9005e00b85811709005e16c855f170e42ac00b859d0b6d16c657985578522071a16cc5010aae27442cb93d10a4e0b64444828f10a5155e16c8a41002e167414881cd25922e1c41e8b3511762bca16cc0170b3a2a9c16c89d10b1a0a4452092b30eea1b5a16ccaa705b2157c5c392c10f021b4c2ab81c9244a29022abc2d90abe27845c342d98b2e2a9c280801727de149c9e881c9148234f45c3860726263972084c1090632380a165c2971839005e11e8b35170a2904165829113a20b6455380171f122e0200bcaa70aae2e1c520920f1186005a2abc5970a02181c802855f168a19fc2ab87f1017e304216ccb350b0229042d082d9170220f45c388b903950b660e88fd30eae1b6c3cf8af2859708f459a8b850b02290416585a1034e16e45c38771107a1d447e98b8085972e142c08a41059616840d385b9170e1dc430387511fa62e04280926a85972a9c52081e705562e14165831915e50b2e2ff9113059508f65c285a1052e16042dc87790e0a0c6c57941c7839a29dc34293b2836f0a5c4df41938bda17bc52340779f7e3f0a02fc077087e17640c9819d0a9e373c32984810c5211640db82dd21fa21041c38d0f02f61ddc17785e70bb2017a0dbc4810ca610fc87441938b621d2c221843f0326116424092770c4615c44ab911922a616947724193847a11240c982d9053d064e224874b047a01dc22085e70d5a1ddc1c681b70326255c0c68841085207bc0e34193847a110c21f81930ae21f0a0dbc1b70fea07723e1c2a11a41064e3a585e70bc6177c2ec8653031a064c323862929160bbc0ee81f110091d2e22085e70bbe176477191290846191c2b846ad847a1124025838706ee10fc16c8adb0d5a1d2c5c787c28e97481c3a589bf8522) (ReplayFast.packedGroup 6 0x16343cb427d90364a4c673427189de255a0c3c9a51861037e14881cd10764b4a060c58903a250ea002c271000a2c9c06081c9000e120c71e40c181be0014593818701822c8c2fa860f0f021b4c13e8271009e2c0c0028b27030e030459185f50c1e1e1c336809284fb289c956892a81bf00145938af7030e030459189b3052217d430787870d764d6a060c005164e061c30a87810da6289c0028b27030e18540028b2704e214044f281c90182182c2f588552496037c15d82c1055203dc7ee8b1728e23adc6048b0323fa26ca06fd24b000a2c9c138850113ca0724060860b030e0aec1548fdd162e17ac75b8b03009e1db44d940c1800a2c9c0c38271151a17e430787810da6030406f8b2281830304002c27d15ce2bdc138806706be2c5c1428a2715ee019c5868b23000a0e4c1768df1184e12fc6fc435f84fa2b9c5138af700ce2c341af8b2306da00141c982ed1be10d7e57b806704e20a16280855f28ae10b4711427d84fa2bdc0338297050a0cbe6ee86231bd50a16198870e84fb09c457b818700ce09f42af8e2884fb2bdc0338b0d052e0cc459183931bce26941d28e10830f061c57b4271826e2c9c5908489144d04de09b8a2716422bdc138827d1366074c2c886b726b909f651381d111f22c5c13e874f21aa2c943cd8b0c84fb464c5924271944e2c8457b8ae704c7019c0e88297041a3df435b418788ea2c3209bcaf716422c0c1bd858f144e074428a87510ee2212459240fd86f6163c0e8908923ed037e28080df13c903065938cd9151900165918a8d161a00141c9847506bd001600280c081bf07249128a26818303041b080c1151a2c34083941f1e6a2a740c585511e7103065868a8d020e030432a8ae7153a19ac79a80ed125503065868a8d020e030431485d901be32e422940df9e7611d457b40c1961a2a34083846b018210ec49540c1961a030458b84bf01da3cf2060c187195a32c479a8f3d0df22a74324832f061610841aa827d04e100169c78a8d161a041c42a831106d21a5436f86d31f0a24ac06f8f3d2316062425f8b17087e32b409b8155068603044528eb11e4e0a14795815701fa00141318e588c8b32e47a445e1887e129c1f792388b8f33dc24090f48b6b2de457889cf0aae28fa2d6d2e919cd15ce58a8107152515be36988288acf1cdc99141ed87aa07b2296c30b15ad136621f84a319ce49048dd44cb903e18c496d434f8b12168c1a7931d0b6d105614b8e62882324047ed409b8abe026a205c04700a1009601280151d7e076a203cbe1179a0eec5d443ed87260d7a1e0c513172108a60238c3c84230844114409596f628fc57880950bee20621dfc5030a59051e7498f79028e3b821c0d07f1f650dc6497938d121d0d76291835b85ee454a19dc3850acd0ca691f94050a710c069b88fc482e316840b8427f85661f4c2e080c884f732e499b845681db32e499b80ec84cf168c136424d88e208be25e84d8843b515c1c288a3007d076610882411a69073e50984bf1429056e2d08c1880830104072815b02050716615864682e7217c430416f861a02340ec821a82d317bc0b9411b862a16842fe92d481df0a7c0ee816902360a44077411b823605bc2c4816903ba0a7c17b8f9d052e4a5c4c44169971e0a5c0b441b7839e263a0b7c1b702d30a7c17b856b204d046e14f81dd0d9205b4077c2f71f3903a63e1838e81c316042c68a0281b71dc499f40c98b0e0844159822e818b410c71882051f95020680090bb0a6a4292018c48521f100166e3827f04f63f9c27780051ca6066a002cfe709de001473c8dc70062031413d8ccb028a255c219842d017e101c20b841508360f547f18fe501020d7433a870707823fb43d6821d038a3d4a028c10301d21142002cdc71fce05a41f68fe507f20f54070805102ae3db40af8ed101b60514665811502363c6c7f48a6502de03bc19d834b1fd63f7c7e8840b091a099c064800482d303842168fe681c301440af8ed11fce13bc7f4811b1b8d01467f3827b1b8e01440cd84ef1fd2232408d83011da101466e380511fce28a47f08ccb02d205dc0be817b02f23db47f58fdf1e3601b408a8ed1049a12547e883d507da03241338fe506b6102c07083be81df05e4077416f82f205bc7f580efa4fa03bc2d684c88603010489942a1a39e15bc24a427f9fd2232408d92751da109ee0698fe682e313ec0b84271832227ea120c5a10c620c0426586ef0b8e090205bc291039e02da120c7ab02a108ee3188de883cb16ac83e41d982ce083c8b34149862a1c7206ac6232069031e27d86311332172c26540a38ef21c1421e409b8c0e1892030cdcf054100ee86a879a80670a3c317804f07aa088c01991cb00c2075c11d852304820a0495b8c6b1a120edc89a870923ce1afca1683c30d2e0df4208803b04e2031a030c6390bc217742ea85df0b2e16d4030825f01460fa4093406187ee049a019c5dd1dba18e4317804f0b2e018412e88e50c8a00cc05140618c7218bc2ee85d5009e165c29193e50136052412d8c6b080a493489a841501aa0df436680c1003e50b4030827b0d6215740f2853505fa47ca0a4c5230c5e013c1ea822323f6049c88d90fd00721afca168061052a1bcc90a8c5106b60efc19486b10e4215cc0a4409b813618bc0bd803904fe049a04dc0bb0c72165c12d91110141)))) (q (q (ReplayFast.packedGroup 6 0x5de23882e081d31354074814506c103a601383d509aa12f433140278606009c0bb83971bb20b9c3d192e3180603a45fb4303804e05dc25984bd0bfa0c0c2c085a125c633843d185ed0bde497439a8a6a8607009c0bb84b3097a0c8c2c48bef02521cd4181935724ba13f418a874316ca3e2c26b4323897a0e3c2f7832281d317b424940278966009c5668743254d009e0bb8397004e300c3cd92e2804f05dc01384b3097a068c236822f09ae0a643a1831516ca23e494c80e885cf0e5c259925d159a1cd45f84177804e12cc25e817708da08bc26b87430da605141c7922b24750b9607b841c82ef05dc18a8319072e12f42fe82e50f46192c9718b3f15622e8441e8c6085cb009c36982e509660936126838e82ef1e6c91b402782ee19a40134177896605dc51f8689034505de25984bd08da135c3a18acd1c722952013c797096605140138b3308da08bc5a5402789861404303855f09aa20f40f282e70a5648e40bb80268f2f0e5c259824d178d0e5e25983968987130c3cb8b7726521e6e26887a88f2f130c25984cb08da08bc5e144c392b6132c4a142e7897a135426482e70f2e246418c8a830f46044c4ae87270b4235642618d268f2f1e5c26a82e702520c0c67d85a115751e5e25e84d505ce2adc5808a830f521d245b8846d09ad132e23684ca84a3464c1c7416584a2059494a47958bf64b6c31887ec88170e14067840b1c791d0627c91f703a23e5239bc05108b11c862cc91bd11f2177414786af0aca085438e872100724eec89a80bf08421fc48ed4721898606248c488208e3b0bb4050435983ca498a12bc5ef06b21ecc319828b03921bbc80682568423161c10841bb8a0206ea387ce3d000d1c262c081a88e0f0a5c0d346df86324c32288c75103a2144235fc88501320eb46e48b491b691ab671e85648d4b15742cd8697a39607d43f894948d2b0124144810324be145c9cb412d8902194c2ef862f08a22a6409684951f9d1a3e67b8481103610fc0aa92308cfb157c8a044cb8bfa12f4265466b9cce1e7a2c1c5ed0b05111631784448c9b36544ac43dd895a0f7220cc0d3083114262848eac883b228c8fe41818302323a1b5c36b083a30543ca45f58b02451a2c1c5831dd917462ef917e87bb16141ee458f8b1a327228ac58124a9141628291f888cf03ec259814e8877174423343b181da3cd2136c62f00ae4f4a0f2c55f0d4a45ec2cb93de82870c2c3e34037834607941368aa5006e2acc00381cb0f021b4c1d840378b1617bc2af8aaf006e2aac2588d32806f10ec48b85ef0ca614542568aa9090200dc40d8195133a148c14f82ef02851456329855f155e168c42e899d1f3606544cf443b8b1617bc25a8ec91566157c6998aae84db068c28a826d0abe2abc2d1858f133a10ec54a939f1e15163e2f7885d1d0a1a3c726443b8caa15d40d1426d8a2a2acc2b481cb0a021e0492586d313ce20bc2f782c101ee0e148fe827d133a393460441e583ca2acc2f986110f021b4c1368007076307243cf8a8484db087448b80fb05820724a2c802083cb09b41d881e50876145448b80fb0aea163c4ce4575806615d22c7c5ef181207347a54515809e267428a8a8488772a1421d804f133a14562ab8ab088773a1424085d683cb09b41d882ef0e962abc2d181e4876317bc32a8653152a402c37e83690e4e087474243698b022ac2136c5ef154a162c13686550ca62a5455584b1078d09b6552858b04da245c07d84b522a20ab4542426d954a09b44ce81cd06d2450434f819518350da62c58aab09621ecc542426d851e3e6a0d1c43b0c5e0da459d8a47002e17f41368b9d0c221e043bf86d321aa14545c9865715f20ab49c681c90762068c4a592d32916275a28ad2e3173509b600b843b04da2ab41b48b3b148e064c645915b15f22e4c23584bd05c22dd447c89d70aae2e6a21dc26d155a0da459d8b8b087614542648c8b173910ee21d8b9d0a2b17cc308877f21aa005c9bc8b9a887709b455683691676064c64582ed22b62e4c23584bb05c234545ba832d03ba275c6bb8fb284db10ec1368af90a2704bc00b44cd9866005a21dc43b099a1b4486a931b173513363a08a4688770da459d843b032a2e4a21dcaf90632291c15586ac86d32be45cd835f802e046e14b811a856f2eec00b426d8a262e2a05cc38f0b0223cc2d080b914e613ec15b826d14a50ade15b80c906be29e405c8a730bda160447c817125061dea1afc0b914e6032415b83090c1a0d7c2cc9168817310ec15b8369107a29e405c80c886d303242cb843b056e29d42cf836914f20bb42d58d1b237910ee50b8a5f0c0a1604002831924a90c7e4678802856f0e3c2d08581146a0c7c81282b6863f0a5c51a41df83be1dea0ddc6070abe397429540c988760c7c53c81bb146a136c4c9838f000a02dc539883d142e3c4c06483190b82076221dc4db13260e3c53a8005099a036e8d080da8377264c1c7843b14ea06ec002443b871e264c26d936514e60c7c53c855f06620a7c1489459085a40fa18fc38f28f6264a18ec31903b102e600281cb0f161c146a280b9206628d205cc1cb0f0214042f588150172242c18e831f14a629a4486862f079251a47d340b983961e1c336804f0172294a1b4ca75232e0e3a1afca7914be17dc529838f0b42162c45c861084db09b452242858bde) (ReplayFast.packedGroup 6 0x7448d786af065a27c2109ca6308b21a641bb8385065a2f6c87d89f0816b02d444240c18b422f82048c0910caa456c00b80c10c4a181c5318ac505ce0aac033818381be27c2060c01722b603040ca81830b3216540ee8067042611ec6df833b036e298219dc1d10e69084e05c8ac117ae3e245e941838caa0c2c00690f10f8e1bc426486f31fb61144728900f06ee11ec2c481d10cba0012060c1950122060c2af842d002e456c0768067042602e45e98ba506f6387c6cc811701822b020c1c42d002e2f540338212812314c400b809105ce060c2b242e78caa18942ea948b04420654216422189ce45f46dd4183812219540278597030643ba048c1950442177c18586550a62176431285650d0e005c8ad809100ce10b4173821313d90b9e0e682e703d6465495942e78bde2ad4560829109624e0a110c453002e456c048806701ee073c4d082ab03d651f40e889ef1fb6065400b89ed085a084e23d8e1e839f073416086d70d764d820c1c08b22b60cfc1364091a2b60b9c509408b830602448ad808b1426283c0e788a1071d073e0c1915b1426024450783931b96073c1b691dd00ce237a045d15b1b96022c04881830442084c173d11d0949084e08382128443129418c8a2084270e4c23a84471e9a32e47774183842619540c182ab0122022c31485f11ece1b4436e83a6842719540c180910b46084c36b86d10cda43542db85bb1daa47fc2c6828b06220d5418489ae8427060c0458f66830708841bb80910426372c110917d0122456c01b818324ce2b0a0c1d15b0caa18a41108dcb0306065431685d50bb2147c291838b1532040c01481f906963a520c1c1830a16195411080910c5217648ad833b006e132c5698fdb05cd0cee32a8377012218b48ad8017158211ec3ca8213096e12ec5618abf0a3e003411c42e987ea10b2170c49b22b109268bc87270fd5088632a8e1283fb386c44683af075a3fc20f1c1e3211a0eb470641e387520ebc70b416987460e9401681fc8123195431485d9012211420a3c58d02d1030615580c08123078c0a380910caa18b46e5915b22fa1594291822115aa2e541708a00844319543168dcb0aca1acc28586551b9645f40f180910bde022c31485d50bb2456c12489d9006e1634155829122a21c6411042498caa18b429181e3012217bc31485d50bb2372c8ad8249158a27c4170c2ab039a037c7d683ad1f61092623684bd05c208848f28fdb2131088625990ef1fb6256a0f1c655061218a42ea8f97030719543168dcb0ac9051e32a86290baa17640ca814706124374a418346828f195431485d908a218b454c81950092040c01481e30baa372c8ad81f91d2a032e359834a812b0f340c14091812a372c32a86290bb22a648ad8a1b0122191452440958172024425e86550c5217c437a838e8123372c531408b8caa18a407b82e880e7366c71384611c2101863389128801718f431f863921e60c246e7819d00e6002c2728061087e49044e08cad196200a407285ad03c10186184863d0c7e18e4879819d0016120403984ef1512373c0308c75011644a463f809520e20c240e4852306ba024204ac309033a13bc63f856b20e102461ec8095002d022e31f80730c7a18e48798289278e0852005c0730c7a18fc31c90f306120674045809108b2114c2ec85e7088643a4184819d0c7a18e42748cf9015e05e40bd800b05d60bbc130409180e618f431f863921e60c240ce809109d233e43c2840b2851024631e86390c7e43cc1848dcf0116067427a8e9109a5022e039863d0c7e18e4879894722ba206c1c2878480e718f431f863921e60c242a78dcf033a1e6c0398c57195a131c3ff84e50f7609548ae822100521b8a039c63d0c7e18e487983091b9e153c3cd819d00e6022c065806103e609242408e3f01220d6c0a3801b0675051e0688199015e06742408dcf028e3114144833a828f00a408182f7028d0d6e0ce84811b9e153c12a8221005a0cee894835a8493032c04580730c7a18fc31c90f30612153c0ce926f0e6e034400c94368197022c039863d0c7e18e487983090a9e067427784e90e6e33e400c82210491022e039863d0c7e18e487983090a9e067404584ef09d233e40bc817b0c7a18fc31c90f30612032c8e5824989820952065cc3f04aa088400c80290206114c06585d90fc233d206ecc1b2281032e17b826081170c2431e863f0c7243cc0398dcf0a9e1e6c0ce8c7500c207cc608808b019631fa048ca4d15fe0b645c8408b8c7e18f431c90f3061201840658e3f0122022a065c48121d102464588481089e051c71f408ba4e22bfc7bb8b9080e718f431f863921e60c242a78dcf033a01cc06587bb07a605ec0be87a918fe024432c808b099e1eb451484f5089203749ed889b067641c206ec9cb2736411a048c0cb00e6118c63b809108b2115c282801b09de092489480dc8f5b0c2431e863f0c7243cc1fe82710e6d1ea6184863d0c7e18e4879819d0902191c51484590e6e45ac24a479b93f630340688c408f2f015c9dd4735839a27ba261c5811d9111de23f8477002d0a9691d800481af196406b40b5854a254c26181170169198e79881151bcd0a961528f8f040a080c76244fd8f7e046469444c392a63e8a191c2051f590c0e14890c485cf10b4555806718ca2b02074c79f0009009e25e802701d2)) (q (ReplayFast.packedGroup 6 0x2212047c03d0116000405c847100ee456c047937108b20d348959129070a39444e681dd1c4e08147e3408f821e488c0148c79017639440fa886a80ef00f40008077017211c447c832d1ca213246aa40778b320c2401e915b229e19dc03b4001807a456c33b8001065a01de0e781a500ae308a000c1fd03f200040db915b011600f433b820b01ce02fc0568429069a0e74a0b81f500320bfc04785af00ee07444d38f49034501de426807701f623c2073c20b03f200040db915b011600f433b8213039e3f341a683490d020fd41ce81e7282e116407b818305821b5c35d820901ce16bc19040e798e2039a109c20b03fa00048ad808b007a19dc6688349032e073c88185331036171c2f0420b83fa000437c820b19a2108c611819718223252105c1fd000210a403041fd832a00020fcc0011c7a06de01e865522b6077463c809b0b2a043c46081b7039f1bc434e845f0d9906de04583491439069637986f108ba1a72073cdbf00ee3f041fa83ab1f79000600080e705fe069419c80471c79069600080e705fe456c65c93710f0a052a0c1c1cd134e3d24190414b807a022c8ad834d1b8644ac0fa9129073904b637c872307fd039e8ae800108a611641c285df065a077401e915b266e039c0a589a71d9a3c5408a8dbe81cf3d240ee81a30b4a1ef408383611e2d000632a830b0002114c22c8d7f07f643c2000d15b007a0c2c076865501ce03dc0c186050556000423a81a3020e11c434e8b97065a0afc0ee83208003060c8ad8655007a0c2c07680e7025a3d240ee81a30f7a00020c1c6550616039c01e915b029604b40ee89a70001052e23a847115550006045915b028a0cfc1a6815f02aa3ee44428fa51cea3daca0b80011f3104b637890dc822f077475d8ecd020e269a081c30b0caa1bc434340e78d0e177c7ed40e588f60d5a048c291131500f600b806701ca040c073803d0caa181c312855f22b602440ee81d11b7e35c44db81171b110246072810303a200f432a86070c4a157c390915b012203940818017029613ec7c4812d0dcd052e56380fd1755040e07380e5007a19543038625002e157c048915b12ca2b0c03380fb1f0a0aac36b80df0e5227bc32a86070c4a157c34c8bdd065a2e9c8ae845917960ddc1ee40e781ca00f432a86070c4a005c2af809122b60a240a5925f00ce039c4b28ac30556037c4f788f9065a2f2ca168129161d039e8ad808b007a195430386250abe039407b814b06ee005c048828924be0124081806701ce11343c28cb903a2455c8d786af1b121adc19693970a7e0cfc1a682091342150416386be8297024401e86550c0e18942af87850512005c0c180670295060e048881b007a1954303862522b603942f7855f06760744184896515862f2c7c284af08a21b6c2ef90c70c65052e6df8db7075236e43918dbc81cb00f432a86070c4a005c2af809101162984033818305121e14072814b036e263c148834d1b61052e40d8a5d08a2177c1c7832d149e0f4470240e5812200f432a86070c4a157c0c18785051229842c4801700ce241c1bb804924be040c072814b11f20cb452e942d0252288a0a5c907036e473c6b08da10296448a0c1c183007a19543038625002e022c033855f14c2456c50989b708b20ddc6b7833f12d2114c16482c5086e160c1c7418381ee456c4db80f70116456c509833f223a25a209dc1d10f2502d61a680b481b30c64252407d930a0c644c340518a42159201ec01700a202448ad806700fa04b40f580f7002e022c8ad833f03061bdc0fc8d9503f6369c0b48029005a069405580bb017e04ec08793bb12d251541a487c7039e38446cd8663135236fc6d4839101b201bc112803d0cce1e0a0e7c0f7022e35d47d18d871b1208946cc82fd045626ba0c1cdd1022e19dc6c5412d942603ec48d407d802e019c02880910116456c03e812d05120e8c17f81f9030607ac5098ac108f638d4348834d0da63b2c442418385fe005c0fe8dd51ba21ac430c918508f61a546d680b91c7a46ca096c0671b0611ec56081eb1ae6025e6e181fa80fb022c8ad807d1426005c033833f012e44746bd40978116005c033915b00a2284c0f5833f01220a241d18097131e0a4410586b50eb24d0c1c7409781160a2432a915b0612025c096832d24be1594275412d8bbe00e4358845107e20d3475a40979f2e102c136407d802e019c028809122b601f448d81eb055651f40e481d1039a259409688f480fb005c033915b00fa025c0e789a0812f02448ad8ac703060b0436b875523262b0c20580968307456c0e481d1158604b671e8097825a520a03ed15b0116005c033805103d60aac7c2833f28fa1b5c0e481d10d761d7c105828b069201f404b85df0c6e1774136803908a2097c43083f0812f19547cb934317b901f6155801700ce07aca3e81cd143227ca028c0170116298c048896722b62b141098ba901fa2f6c32a806701f6014422984591b061a6496b847b0a3e2f546c0834922110146531809122b62b145d480fd17b60aac033865505120144024810300fa0c242cb8f9728a2101c1e8829480fb2ea45318967012e27c463c81cd00fa3582028c067117a298c0288451003224040c142138122456c562801714c6259c7c286d70eaa03ec49d821305ce014427580470d590b9e531896701f60ddc1c28bdb0f0a) (q (ReplayFast.packedGroup 6 0x4148a780c7048a04640ab8f7082330c34082914f048a194ca45806d00de06f41e783d1017a00ac0ab810d1e1201b40378da3023212047b941bd820a0c348a7818d049e33da063c653020a522c7b1807100d601bc0de8a4b1dd2478c7258225093a3a1c6098e5508c221cc45b884b117e0c542bb85a1018d08961158ee8837b1204112807100d60c34082914f048639c411f8e8d0ca608d475084f5031a222c75281ff1cf606f414086491d3108d60358071044a13a474f4225861a04148a78243047e01b403582251cca397c8e581ff1cc108ae999932d0c8d08960fe849f18ce2a620fed097234e45ca082c07100d601bc3178105044a31340fe8c58844b48b40824213834a084a10cce690c9239ba109c06d00d601bc10987fd0f9e1fe42c786c72436338a109c219042620fc11286830e0210f2112c06b00de163a10cc06d00e21f8c3ea881303f21bb407b873b19ee12643f3421380da01bc0e0c1cd038106960d281b70417120400041fda34e11120fac6eb0ece01bc0388cc511d507864098822834b06940f081f511aa01b40388ca3097623ac03888ce83eb07d40fe84ab046e01c40368ca300da1cf435586ef08ce204c42580710ace209c32a87b504131c7487741fd800211ac038857d101507e6664881283eb203c32a806d00de214440981c10dd21bac37681c922921ca43b386a92476119c07b87c103ea06bc4688ce9119507d6038806b113e31ec132823706ee336c87741e1834a231c459806d00e202e400288130dda1cec24c41a5836e0694002884b0bfa12f437a8862834b19540d281e100da01c4037881303821ba437591490e521d9c91d8c8501ee33140e488a7035e1c5c47141a580e201bc05c81a511b5078611a880b001a009c3d741b780e201bc41188eb10ce069640981838d961baa011c07100d601bc1f18cc11989005600a802282970a9405c412995fe2dec5c88951174204a410c411786c6497a081c65f1455031693c825e816b0b046a24097a3460782048c2bb0171023e97a802e811718cc8a886db055a0b040e689ba810f37649f6804f255d01de332899a80a306d4740403d83a21802000c65500020144216803d1036022c04784c908b2456c24a834d00ee11442ef90ef0122166c12a9417022e040a03bc051012200f4047865508a2177c7cd80010116110406285b508b20c84148842d10360f448ad80ed069a125427e903a807b023c8ad803d01da195403b80870136147c8be81cf21dd021e8ad80b50caa000404b94170122023c7128c0f193e09b4877859b04aa021c0af8ec0816b022c048808f22b600f407680010caa052c04d834d073a0d8c92f80b4829701dc047915b007a03b432a917d039e1acc8774077a2b6000402880910caa1894303842d0b56088463080768123023c18586550122052c22885250a460b8c312414b8122023c32a85d90bbe189429090ee8123023c32a81dd0122114422c85df28a643bc12580011036014421681170992040a08bc00100a210b401e85a508ea11ba081ce211ffe080c81e40e79c123fd4101903081230854000804b0719023e0488001011e012c0738523183d039e048808f0caa189496b85d508a60bfc3c2875d0a4a46f2047c6551b8a0244047803d0116456c30c80e70a32040c65c929f034a4e5a081c0e70caa0004028915b11ba031404d808f0472115499b8dc3225616cc63085a5048d039e048878508b1031604d83a320cd0246048845905fe0a248ad8cb900a2052a048d15b0caa00040488097018a26dc07340c5a2b600040458091067a09b40628655012e0144144925f064a147c17485ab04421a12073c0b5011503168ad8655011600040488097067a181c31290c104da1a5405a40979b4e213c04d8c0e81230144000865522b6024404b809b181e370c0fa4097a2b6014404b409180a200f48ad8677225630441ce408f80a2023c21f84c8811f01fc000845124721324028c195011600f48ad90c1000219540478cd1034a50fc7e6834d069201441a385d90bc6179c3128ee30aca10bc05f841b0d490146860809b1f22511421780bf03f60142047c195011600f48ad90c10002195419f834d069209b43e3808f01363e5c61382df012201461ce8c79253e01446ab409183f602fc8688532811f456c000808b067e09b41a487c7011e065432a83470bb2178c220843f0c4a308c2cd8197069a159434584d30aba02fc34b408f8002195415a407d80ce11d46c1407785f6369c0624001a2b61954045803d0cee0d24000809b0b2a1a1c46081ce8003022c000915b007a01f433b834d00ee06dc047809113c6283a048c1071e920244788408f934e3d246bb898a80fb00f4045915b011e507c00080b908e201dc37880e7067e0d341a489690f8e0e3c2ca81dd022e02d4331941713520f1403e8427083e089462a8dae81cf00f400080b908e2039c081840a81cf000405c915b011e507c0fc408f807a000405c847122b6023c8ee80e70206060c0fcc077000200f48ad81f9130e34b44c241f980ee077401e847100ee022c8ad834d239e2214a0b85ae8307022c03b8001007a456c08b833f069a198c4b4829100f9039e11c808f80ee00f400080b908e2023c08181dd007a022c05c8471069a3944421408f807a022c00080b908e201dc8ad808f05fe1d741a68dc303ea) (ReplayFast.packedGroup 6 0x27940eb801b03961e0436981c90f3e182c3c3866d053a0094480807b005e0c342cb8501010a46d412d8eb500720e6c3674085809e0a3c29184950a0901ee280860b10a601ec2f4402f83961e1c336940e804b503c012402381ce228c00d81cb0f021b4c28089e50392182c30680e7070a45ec42f8c7900f60e24017880103e20e142ca860b10be45ec8e680850a02515c22b85df0262450c3ef927f083610cc847802281cf11dc00d81cb0f021b4c28089e50392182c07a80e72036172c93d40f59fba03d403d40e783961e04369801b0a0227940e4879f24c2492c073880118f213ca073c5eb06162b846858ae480f7179c154843108ad010692186fe803714044f2860b03961dfc39687870cda1aec00d81e90082091414f83850b2a07242f9807b1312263c4c5824f08e60a5c17884bf08ca083446c81e718de0eac27080e6848b228c2808edb03ae013c019841d05123e9a03dc58d00870a442de4041803601041228a31145a11cc3b64041871e010c00d850113ca182c0e5877f21aa1e1c3368781234244bc0d384b7051601ec0eb824b0c5e315c21f90d30946214c282820f008230b412d4043803614044f281cb0efe43543c3866d0a42165c23b838f048e010c03dc8491319010e8978811096e0a4c6589376803707a432b80430b2e0c24a41857508ee0e3c95a86730622065400d80388087010c23b807a808714044f2917b04aa07a40218595032a4632021c195231a010c1c291cc84ab182c42f41e98a02279430581cb0f121d2405c930104aa07a442f9303250e135a0f4c0b904aa4c0428089e503961e243a4860d03ae07a497884d7100e4a1c480862f10a64bf20f4c0b90c1a4c0c24181e884ab14044f2860b04aa013c20e8033272e4a7a12ad301017214044f2860b0eda263c6a3824f90be2642125d3770e0e0e3a011d015070a033c17b8389110500460118010848f478c603842122f60f32122c293034e0e3a121c60b27ae412c2aa423f8bba513c902803884730e1c3bb4237819a00e211ac58b0bde12c464b42318b4245e2115c59700661242112cffb19cd0866343856481ab035481c42139c22188c70a41fd80ce0ed4288871283f3489490841f58c221e0436982c1245618443c086d30f3e24a458e919f1601078607d8d4e838b0a4414b89c283830cbc6f341bd866e00d43818631210d06de00383891d4e27920d2d1df0799060e192829e8303375470a85351c61024605c938f012102568bd8c79012905fe2ff8e1882cb16844c1413f86ee4eda00dc3d1005a00ac00d8441101904a607b816e82334db46bc864a80e30cfc0ce406f80e201ba063c3c1025101c617f80470512146417b82f303b615a40df948300660f447e7819708c501be17f8047051e0bdca4181da80db118400b406b89da112c2708595085610a405088d302ca16541c2840300d601b426c91cc80db05746b6406b8cb23e6c8bd40698b0e4c1a011c02300d218442f9802280d301a40358069071d01ae3c0923d1026218a034c02300e201bc74e81ca804701a4035876b0dde0694036806f004621dc6718850804701a4011806b0ed21cec063876100da01c425784970b8616043c8406b80d201c4037806b198a031e036807111a2126445f406b8e7a1bbc0d2806d00de0f940de4023804601c4037806a818b3fec20e4069804601c40378069018a01ae3e4818300d50316036807100de12cc0628c7d0d4e1a843b3921b198a338c43140c5834a01b4037883f10fe1604109406980d20312035c023034a01b403787b519c61ee2034c07100de33143b586ef004601b40358ce300d21ed2035c1a5045501a6038806f198a1dac37786ab00da01ac67180690ff103160d281b700da01bc431887f11b6338c18a86ef117e1eac2fe864f096e12040e2406981f60532011c02310ce008c0fa81e080470694063806900da01bc66980230faa01ac03787f9051a0734118843c80d3008c3ec883f00da01bc0e087fc8047031408c81811cd601ac038806f1d06008c74c8c170685008e038818100d604640118ea503f201a2011c11900d601c40c08e6b152e3a64062802302fe396c0fc8ea1046a118474d81fd00d601c4037813f1d0507f603580710a8a3a8a062c023023206040fc806b00e202fc735817f1cb63a848cd8e99018a109411b8e9a818b01c403580c48303008c10c80bf017a108419581fd030108660fc8023023208640c08a4b044a01ac0378a971cfe08e493687f4847301bc0358a4b02fe3954743910b1c9608de2308234844b02ec1f341818232292c035806f189a008c11286c1064e06043fa86090c250896035811900de3a2c0fc8e870c9239fa10cc023213a089465b81fd83fa07e408c806d00d6086473642258046425a0fcc0230991031675280698c923a82011c119061a01a4011804f0b3251bc21f8225196a04e401780c5051623dc07b81f9107e215c2c4803483f307e405c87fd1776202a11ac873062a212a112ccad02fa0d02011c023044908ae41f88130ff9084e64987fc823301b4038806f04260234011c02302310896036807100de084e43d88db198a1dac3778ce30009008e036807100d601bc1f187252436008c0dec86319c621fa08cc06d00e201bc43788a7198a1dac3778ce31089041622b8ce708820f42063c1a500da01c40378213061a))))) (q (q (q (ReplayFast.packedGroup 6 0x26f459f87fb055a2b7a02ec03d00ba276c2d081928363501c9c5405d80ba074c14988bb0b422bf20c9c7bd26b104464ea8cf116720844189403d8b32044401e81ba82eb041c0f24111801e044459f8e4115f904460c982c3044604442e585a103a23b3c9ac88ad259e05d40d841938b32003c0c98aa516f22ccca2091268327031c240819283cb449c9cc8cce8327031c31b850b0326168427d8599002e08040f28aa922ba32cc40d8049096e0ddc67f851b0c0e2aba0f2c2ab002e003c11e81e5166d08f618b833483cb005c007812f1dbe0cd456f4193801e2ac459f82ab062e0cd400b400f818e0004240800f0b2e068c0c98599071e06ee6788688801f064c00782490532068c55889db047a0aac9598b9f0da21b74063801703ca041c3028f0f03750a6612481930afe276c146c59105221dc42de4249871e064e2d08249001e0a3405b8c871316283c2cc8192851b092400780370dbe0c643d286e1099909265108249034618fc31d86371f2e003c01b828d0da64acc4d5428d8b4215fc7fb4249801e092401e8a0e8493064c2d085990f7a464c3a88771267e3e244c541938bfe15fc7c48249032612dc9bf424989f6168456c4193947e0edc1dd8cb11485003e124800f0b2e064c0d180c70b320004235828d05322de46398b968533031c000846b0532321c05c822f002d0a6601e8a20851b082c0634249801e165c0d180c70b3200042408cf10626321c650400f818e122c176863f0c7615fc146874b0b2a147c63085ab0b6a346482e800f10ba09242fd89d8801f0f6c1eb8e9720d6003c839428d818e0bb4000863f0c76068c0ee87bd002e0a341aa81b301a2104c61a83811f6d0a3618885fd259e276c1488c471f3906a606384811291031e06385eb035233b4063828d03523c6414e84c30346137c01181cb0f161c148058b3e8353031c318829903520e3a14cc0c7053251cc0d14299818e0a642858631056a0be45cf80a705490ad60e587870cda08ea152c01b006d0a66384838e851b0a340d18299054a0ad46fe804f19410ad614681a3054a0a6406382b5009e001c00b8477039217dc40c8312856b0a340d18299054a25244518294854b0a340d18299018e072c3c0924b0da60a9415a89490502033c07b81cd05810ad631885eb057e228c1c282b5007e30dc4308e4300090afe0038e4306250ad64518385007e21840e4879f04fa2bd2152c299051a068c05c8ca109560e149db8a428533031c14c829d8bd642846764299851a068c06385eb098622640e587810e4e137c14ad469120203ca146c0c703961e0456680c703961e1c336840928e60e3a140c6c313a909961c18c48818f005c0638b4115fe046c5d042558ad20872127c58b05ad031e57f80c713ba095452640c795fe2e84526824f05022e641329483004618bc0634281974209944a884b3149a17bc64d87a325c6005a132caff032a2e6452682651742093c0278b7b0b4208d2132c9dd04ab155c5d0424f855a04440d1424b9a8a1e7c14e4247a16642f42468f8281af165446189e5124e0e1406b4245a31a4334865422d85124f1a115c4831afd089e20d82dc83d3351486692aa812b10fc8bd8c79012a4a14548413185de1d2a07ac22712c503a607480b881bb11b414c4037806e283a017c1e917b608b401782a7000e072453181cb01ba1e02017c13116aa298c1168ba9005e07242c582970b7a1dc406ec6d301e9030606e869e805f03040f48bdb0b2e04c45aa88bd048e0e2c122824b12ce0c34017861f21e6514414b822b07860d4c093402f861a165c01793d10a521884438424b845a2ea425a813116aa298c2f79388848f07a45ed813116aa298c2f7822d1752030445e89ad12ce12d49c4424582622d5453180c1048a0c344b38cc71621091600b80c103d22f6c2cb813100ce091469d9268848b04c41168e95030e37d2116ca6302622d5458881e917b603040278cc712cd07a60988b5514c6098c00b40c193e2298c0e680170b1a04c45aa828d00ce083435e8779018216e2098ca6317c207a4123822d02621ccc5ed413186122f545f081310caa165ca288575179a4b945d4422d97c2091453185ef045a27c2123c20b026107a653181310002091c0e881e8848f09145318131000224440f4cbdb03d204c432a84b3096212ac4b38ba9179a0c2c3178686848b298c1568b108263298c0988bdb03a20a9c0988bdb03961e043a8824482630a9c531813113e20c241238bd50b2e4ad45e68023000e07245d4858b095a1bfa123c24717b60a9c12585f303961e1c33688bd049e2ea41c29469009e24044b38451096611ac9b18be0849f21245f0424b93e204c45314247854e298c0e587810ea20744122d19317c107a62408bd4804300843eb89e4814f0aac2fc8d3d0392001c05381ae8263072c3c086d3039a03d63cf8b1081cf187c3108e28810b188c715407b8abe181c78140418b1a07343d9402f87060efa012c85b1032498497f40238066520a00dc01b0a02182c0e587810da627940e48023004a0aec16082a901ee3f7406781cb0f021b4c0e4879f24c20102012c01b03961e04369850113ca07243cf8023004a228c43288470f6e11dc6e940258a0227940eb80230392006c0e587810da6240403d862f0066072c3c086d30f3e490c14e86fe8047008c186804f0a02) (ReplayFast.packedGroup 6 0x294469e8ab6813b00f401b809d231a029c865409d883a008c07b92831c660dca048c90901720e5c52e403d807a0032036c0a7123900f601e8a1513462afc54582ad22c500f601b80a714ba042c5124037813a2b2c535896f01f638ca00bc0010902005c0068a5d157e2f244b08f8501f638da00bc00d000211ac01b80171212285495381070e8a1a4c0338120802f00dc00b80fb123a34b44944017801a0004235803d123a041c00b8f66807b0dd495387430da648ec5454037801a000423580b912da2b2407d8f85020e005e36c866f00ce047a009c1f30b9a44ea007c0d118a50036063800d0416005c56f800f0026031c00686530902026c06c4017801e005c00980b1150d005e00780c70c0e00348a0800f0026031c2af81a3190e2cfa007c037167a004c01b800f002e2bec18a803d13b20c34199806d09be095a036c037018e003c0068afb0ca643cc199862f1a2100f618a902d0025005e063800d0902004c01b894d002e12bc25a8b8d16ee33dc21f881b01ee3f6c1bb81a3173e07449294017802600dc2f78297026e4ac2009c013018e00dc5248607001a194c240800119e9004e01b8a49018e003432984810136068c2c48c8b185e28b2006c03d0026003451680170cd22882006c00d002600f400780c70caa288400b80270412240a009c00d006e031c0488013167a0bb4036862f04d24132036c0370026031c0488b3d15f60ab400b8655007a003c877894d01f60af426886d880270034063806d0e3a004a036c06d0027024401e8013034602c47be87a30af501b601e80c70122004c0d1800f0caa43bc34484b31cfa321c4a74013818e0034304800f107a498c2af85010cfe21b4025945927be20b421681271136004c0364091822200dc0488afa826f16045cf4111807a17bc006800f018e0364931855f0a0219fc025945927be0a5c0df8111066e1bf439384b11a190446063855f28b2137a06cc0b103463df441440b1801e031c0e4926301b1024601e8297056d00f6063800d017200dc5ca800f007a068c33f92630a020e141c5838303922dcc0df858b171212b43d9800480db1474058403d817200146438b96801b031c01e800f001a0d640d1400d818e01b408881d10a16195400780170122003487785a50e61024606381431556024409b86d106320eca0a1c143122e2a1433592a682870dd40838cfd1249044605c8a0f002e34b4510406d80da2ce40888143034624d42598017097a17b454a85ff0b1233842d08b3e8287003c0638359007904460368b39007a031c0078a2d0326068c931855f022208740e48b330962050a0c9c06d145a17bc54a8b3915be144c59b8589035504462c6858b137a013c59940d983a2068a036c0d900da0c5c14b924f199a1c0206ccaab002e19a4542406d86d200f470380c7001e498c0e4858105960e3a01ec037172a2abc00b8d2d15f500de00780d9007a064c18481a900da00dc0c981bb018d00de0d485a70326031c0008531038e00dc2d584810221071e0d48193007a0c2406c800f00db01b40d1403781b200f42fd819303520c2406386550a16326c3ad85f5268600da0d4c0d9071e17bc0d484df1a6506a606381a90346064c0ddc03d0caa15d20d4c0d90d120e3a0d2cc9b071d064e0c98b3f03622bf20c9c581032617bc06c8c9b0ee21d6c2988c610a7216e47aa81ff02871ecc56f4111885a3542036c5810bda077a01bc2ed006d00f601e806d05260cc406c85310b56318442e829f1a0901b63c7803d807a04444c580c70002120405c80170b4601b49944111807a031c0008017090211ac06c85310222207c4ea41118bde318442e403d945a00f44de40d981b2050c088800f018e262c50781a50e3a46f20d2c143032728b462f8f0a81b3036451081438286036408889ab0286003c0638193124a391473e84b50c5e194ca288af1106a0f24240843f15be370486891f50349064e1618631001e031c3a084a503460c4476f804f04da46f20a1c1110a62031c0c989ab133a071c4de80010caa050c0d481e50501050e00780c70376050a0e3c11103261e3a0ddc62f195e06c40ca89bc8327168c298800f032606ec18686410b560df20ddc00f0376071c5428e4d036218bc41a8a94838f14c40e381eb0352251a0f5c0c70a620796240840b1065071e0638d69090220cca3488a3082106ee0dd8e2f09663b1a0ddce7d1292031c47c81ba8327031c3298655032639f40ddc1b11d1d064e06386550c7a064c06386550ca60c4c0d88b3909622cca0c9c04f034605c459f84b915f90446088803d807a064c2d180c707be4cfc14881cd006e1dc43b9876f0da61ae486a93b30576081c76a8adf0552079c188922e8327168c051933e8223168c01e85fb018e283c510805d145a005c0369329191602e2036c7a70cda4cfa02ec29327cd00f62fd81eb0b464cfc3b9876f0dc21d4c86a86030a763da42e7806d059d003e01e800f145a28841af838e807b00f40d1800f00ba2cfc31f863b0c6e3e5c4de8303038e2b7a02ec63f018e18dc01e81a30b2a18ec7cb805d032612c425a811113aa23c434789d2822318fc0638637007a068c149805d032612c42ca863b1f2e003c0e6829f02221204060809b0a4216ac6308fa8832718fc31d8637007a068c7cb85950b6901762f7857f078d00f601e800f00ba)) (q (ReplayFast.packedGroup 6 0x4c5a783930122188c109800d00ce511471140919c2201f61d1917d235901b600b800d00ce011c5af801309022d3c23a83931c22309ca22864680cb005c00980650f962d6a032c017001a019c26a92d9099237e2029c00d09962d3a023c0170026011c5ae800d0abe1824a2c9141085a019c7114047802e28cc0e8860116c1005e009801700ca29ac02380b90ca6003452e847500a6285408384812182026c79d83ed14d9011e00b8053142a13540234053801a005c0368053017101b600b807d00ca29ac009860900da19f4536406d8b020a5c2cf85b90ef21c1400b806c81070e0c1c5882c80fb005c1c74065802e0a5c2c48065112a1de4382806d86362892032c01709b5018e4c8838f144a0acc18e4047862e005c52e8e510f3211c421d4017801a098c00b403786ee146a00bc331002e00dc02381c5053e004c006806709024e046f340478026011c01b865300223d8c2ef84811532114404d9275074216ac0e7837d0b422f3a023cbcb17de046c58c4037802e00dc0238011009e018c5d782971885018e0068053852e029a023c00d13ee0cc40e280a6806f2f9c01b80470b022fba023c5ef0f2243545f792e3179500de5f3863117962fbc2d0913d25c5005e05190c88027005c00981cb0f161c1401b900b16c100de00b8013006e1c1c57240378026005c0e587870cda383c8ec8b60802f004c00b8011008e00dc0e587810ea2464c0b885b0806f00dc1c7404783961e043a8850b0dca464c06c8250806f4d0458e4017802e011c0098011006e4e340e481b6806f0e3c2d0801303961e1c3368037267e2642023c017006e004c58e947b136100de00881950026072c3c3866d0022013c01b91d9176900de00981cb0f0e19b401b884917d500de00981cb0f0e19b425888490c8611dc21a40178022065458c8a6b0026005c18389f8802f004c00881cb21b24e343c080f7039248f40b7913904de1f0a009c013176e162c58f801100262fdc00b8bbd17a2046c0ca8b62802f2c7c5fb8a710e5e00440098bb7082a2d8c2d08235032a2fb2009cb1f0022004c5f8804f13fe2fdc2ab8a70802700440098b1f13fe29c415687fb17ed004e0b88bf6802300340088017008e004c5f8803701f62fdc27d86e6802700dc00b801300222d8c02380fb00a607242b782c080a7005c0088037008e03ec44792a3176e162c6a78b1e802300dc02380fb0be611fc00880532296183c3c087890da619bc8f640538be6004c5ae91d5039207cc4618b5f035a2d82008c47f0be600dc02380fb03963bac3c087890ea21a8c369859122ae19bc07c82af039207540f6805302460474031806d00220de43188153029e020c0b580650ce901b633c869b0efa05340b58132808f005c538847f0be6004c93d8a32806f011c00b89750be611fc3078781121200dc00d80d712dd011e00b801312e224ec4b083930ad24f2201bc90900da00da00bc047002e25c400980c712c211d44bb839320c2019c10940178026011c49c80c70122005c329809b04c625ba023c0c7002e194c00980471532355c22c80c100fa153c6e7805f0f7628a474840c18a46039203ec047002e15946ab4047818e49d403e80130122011c3c280671b7e373c0e880610a6601cc5e5404785fe005c329801301ca0ee4023833880fb11d403e80c10121039600b8653002638f41dc40c1998e2c2a03ec01300fa030423a8b4e81830bfc0098879002e031c04880c100ce37dc60d80e508a21cdc0238dbf03a207345ae89011385039637882ff00261a548c283851b7e07445ae407d812203ec063801300fa2d3a063c481002d02460338a5d08ea004c519854f24da0a5c0e0403d8e1e474c0d74017802e00f40098ae51272009c5a7403d802e00f44848091144900f600b803d125219a44b040a788f606f201ec03d0b02331c58e403d8bde519c41440178172004c0028b5b198e25b2009c0a70026031c0538013002e00f40e587810da603944fc93b3163103960538013002e00f4372946281b327f49548bee814f0e3c00b803d002651ec4c84013814e005c01e81cb24961cbc009802301b2242416a8a5081b3005c01e80a7004607cc0e485f303e9004e0098017007a29ac58c82cd12dd004e0538017007a072c3c3866d0f021d4456680130b32102441a838f12e62c740a08f211815029e0538017007a072c3c086d324961cbc05c896d05aa2ebc0a580f7083a2f9c06bc1d11ef9031e00b803d0be607d40e480d703e5029e00b803d03961e0439780a728ce0e5c2c08bce814f005c01e81cb0efe43544b092e312e5005e10580170992003417680a701ea019c6fc40a7802e003405385ef041603ec06380050296019c15686db01be093c4fb8baf01a31c7419640c781f602c607287450d2638d2053c20b1212289405c8091804e297201ec091163e00f4184897514e21cbc07d923b0dae1b6c1278bb70b32008c5f88ef917ed02465f68b1f12ea009c5e8403d93fe29c458f855717ed005e01e801701222fc45688a711f122fda048c017007a29c456882ab012227fc006809d80ce037a048c017007a02445db858b25461cbc3bd866d10922fda048c2e5002e00f4011897915a229c438a8bf6807b027401e80370be6029c451841d070a008ca34890101ee11442358d3f0b0202447198ace814f07cc0e487b10b16) (q (ReplayFast.packedGroup 6 0x31c07080ef12f651ec47d40ef81c204c4077899528f60e3a077c5f303961e043698477026203ec9f882c1039a26d2070c1310e12031c4bd81cb249618342f580e1001a15ac16a8bbf0b32019c7dd88591bf50386098897b17f204c41cb8bdc818f0544077813101c20e3c0638b2881c30544077819503961dfc86a81310c1a056c06380e10009056e0e5877f21aa04c430680b901c34b8c07040c783961e0491e86d3271a031c2d8415183961e1c33687810da64a640ad815102620e3c9d98a0682b704c4594947b136903be30680ef02b604c41c78707146d056e0b581cb0f0248f436980c702b505ae0b581cb0f161c1414b831b02b505ae0e587870cda04c45b28849168d056e0988b290e0e2ba20a9c60d111e07ca010c1b7000e230c62b802082a308ec764414f8b2a18341c2800d003623042b482f70269053625b8eff0021052e00980d18c1a034201ec79f039200f4003414799ce00420a1cab90bd104de582879f14ad04c62448130826724c4819893e8263072c1c787870cda1022094c5df0309048e2508010824332b4008411f86f6003208ec17b0fba247a088c00d14de10648a9410b8366062413a41078096307a07ed03f0406400207cd23919cd039e00080e58c46028204ec0e501ce29f4595897d01f648ec8a48dd901ca2d9c07c82ad0bde0b543308bc1095e0044006862f0b52027450440f9965629f407c80e501cf039c5b340f9820e25f2073c0f901ce06545958a7d055a2fec07e82bd0da243545ef92e31805039e0ca8bfb178212c45ef847101cd041e15680fb057a1b643a486a917f60b642338011024a2fec5ef8471034232b207ec08d061a03dc11540f9941229f460185571655039e601822f17bd03961988a9f01ca0cc454f924e81cb300c37d90d502a217f45ef40e18e122f7a06fc46d095608ba06ed05920a612347ba40d98ca20032060c36724bd026e220850705b502160428b5314622b8c6438b56810b02145a18a310bde2d5c06080d916a2194c240809b005e34e453f84b500221a3c49b40d9896234e2042c0c116ae16842ca83850cfe16ac460800d0182019c84d87e503c60212068c01b04a903060608b58818f1e7c91d81c90251030606080c716a503064e581cb0f021b4c51880c110ea006c01081c90f3e2b8a063c60d16ae2d640e587810ea2464c0e88a30818324dc51880fb21b22b8a053c2d11b09028e22b927f188901ee53380fb12d5019604484dd1f4d018e3ce810d0886115a01fc00d0a4e41c409a85030a02312a016c00d20e204d420b80608027018c01f802d00264a740e4809508ee17cc1228d3e8027183417980a11396018c01f802d0026003448281d70f8a10b403285230ad2454c03d80a30bce120c22a40a38a920dbc29f407b83ae005439f89010a7d0196216907080c700fc01680130c1a272c067840b05fe1d74011848280a701ac8a940478802105c976403f807e004c30689cb008e1f1423b842d05e6120c8364047807e4a740068047071e11fc0ad4047807e00b44e581c90c1a3d1c07b852d032a120a01fc0130b2a00b40e4860d001a272c01f90db211d00fe4518385007e013c02380c90ba60012023c047070a11e430a92ff0f0e12ac336801104fa08ec1c7404783d211e4070402d8026001c46191a51259005e8d18bf2802718342b5800d0c1a0bcc1694011808e005c0088b5f00ca014c5ad4011801a005c023806516b611ec00980630022026c3ba806701cd004603180130abe011c00b8065005a2a6c0088b4f020e0874216807b0c4203b479c407b808e018c009802d02610196009848100ca004c3298017008e018c0168a9b001a13d404d8b5f169e309c051406580f6011c00b806516be00b454d800d169e5114051c67726a901ee240801280cb004c0238063005a01ea031c047002e2d740318377008e005c39c8b6080c700b400b804715362d3c083827b001a019c1778d90808f0044016806301da011c1ea84c90146285405c8a5d2606041c03240a3805a018c023800d01462b2405380fd17cd029e0318bc9005a2b2408382ab00220c2c00980ed008e0f5432a800d085a32347cb809d13ed028e02384b10146029c0238013001a12c406e83110bde0f5432a802d002209b4877857f0f41029e008801300c6011c1ea8655061600b455f8bcb085a051c0938f9713d5028e023800d00260004235837b03f901962168f5880c7082c009404780260004240804680af454c0064047808e004c008802d00ae0004031832d0142188c1474063805a019437280a303f217b4031406580ca2f9a031c0631429028e01686d70da21d5486a9193159e2c743218a8280cb00b458c8acb1a5a2f2a02bc65506161a1c2ca83850bbe115c02b815f2399011e0168ab716022ebc6968ba2805b00340098011008e0c2c32a848b05da1c74051853100ca1a1c0ca842d21de3e6c28f852122a60e8c1d2802d017e06cc0fb8e948147004400980470e3a122c32a800108d60c2c03286870abe2ecc53685ef18e606545f440658022004c023871d000211ac006806514d62c642f782ad032a2f9c0338c7301be2ec419689f880cb004c023806501a2004c02382ed0022065421680919bea01b6033800c80cb07743728013008e0bb400680671b65011e006801700da2d6c23d8065008e005c006806716be) (ReplayFast.packedGroup 6 0xdc3a68135007a001c429804c807b01040198145023e0a6a013c041004e031c01981b70c5e00f436980d72566001ca418136804f009c0ba80208067008401f80b50066001c6438040807f003401b803d095e004421f946d079244a401f8007070a230c0678fdb00de014a01fc4af0022008431880930bfa00fa049c17b027205ba01fc5a1007e1dbc6f4403fa1aa1d8408c4037812600cc00681c5000e00dc01080c506da06ac2d5803f072602540b78c5d03a612dc77f8cf2818b004425781c71142009a049c1c50c6206dc2fd85a3018a024c89f8771096e468465883b718c60082062c1c5036e168c2d5800d03760db42b490ae806f00dc09a81b70c5e00f40629483022504d607484b50169044e0e28631022612d40d8814a822707142fd80c70b460522062c00d038a001c27c8267001a07141a7814e806f00dc00884af038a00cc00381c718b900de00681c5006e05ec0898020807f15848574037804200f42cc862f106a00340e28631006e0edc3fb8d2b0eca0c543a9850d010900de65880c5044a12dc01b8006806700cc01f406b801a0e142ca852f054601bc09a403f807a0e142ca8c830ad20a8c037803e806701ac30588c3001a08b409f88c30a02228c0198c49272e107209fc1c910be00442578027038e04dc2fe829100ce083435a90d502ca192a035c0cf070a230ca2c800d007a102c179873f089601ac050853f22a500f609f81a1007a064a09fc1a1000e008409f87388273321c01041138a86143207ed0b7001903e6110800c81df0f541db83bb00223fec07c409d82720042010c1d50042044c04e84b7195a03bc0929105071d0276010809d01f90756008802101fa12fc04ec113052e2c6c0774007800e027203dc00700f5073e0038f8680ef001c03b4165800e0592045c0070115040e00381028397001c2b941c7800e3bca0e2c007054d05b6003816c837f001c9d641bd800e22a20ddc00709fd06de00392a28367001c92c41af800e39220d6c0070d9106ae00387f28353001c9cd41a7800e235a0d2c007290d068e00392888343001c4bc4193800e49420c4c0071155061600388248307001c4624181800e22020bdc007162905de0038bd882df001c533416b800e2bba0adc0071579054e00389e882a3001c52d414f800e2eb20a5c00716990516003895e826f001c47f4133800e28f2098c007145504be0038a1e8227001c5b640fd800e2f9207ac007154503ce0038a0481df001c59840e9800e2c22070c007137503460038868818f001c4a040b5800e24ca04ac00713e90236003899a8083001c4894027800e25aa012c007124500860038b31071e17bc0128011004201044c1802717fe021c2498be4810f001c02180231bb1009e00380411306009c5984041800e0e3c2f7800d004a00440ca808717fe12ac0204043800e4fb2020c7a117c900960038b31004a06545ff838f17ca3fcc2f7804102ee2f1a020c007004206547f98be517fe10fc31788ed011a32d4a37848300b621c4097879515ba1d341534025800e2cc44c1802517fe009e0138be4804b001c4c18021166218bca4185a91bb22f1c25a81e1071d0086003838f141a008404e8e4905190086012819500410096012800717fe12ac2588011178e00f621f80f2804b001c1c78a0d00822cc2010c00713062cc41c782ad0bde03ec15e86db049e2f1c067838505fe1d74641401b887e0042009c291052e2722003c0c70026006c0038145004a004406380070042072401e860d04aa072c3c086d301d2492c2f5824b186d001e05a81cb0f021b4c01e80c70bd6001c0708153008611dc2f981c901d2034440c9467195603f2003c0b5007a031c04a80ef000d025601e80c701de025205ac0f503961e04369803d018e054c0e480e9077a010c91580b481eb072c3bf90d5007a03d476b912f12fd03f62f581130e4d03460e587870cda1e04369838f1092465c09b4043800e0724125403d81fa18c40e587870cda010c06380d10262072c3c086d3007a0ad407e4131871e465ca3d89970036004a07ec1cb0f0217ac0d280c701a2072c3c086d30bd63b2464d858d007b00f44dc40d1818e03f401180070392165c18492b501a2072c3c086d3049604c41c7913b0dfd04c606380d10b2e03f401180070392072c3c086d304960c2495a8011034e0a2c47e820f090e3b2207ec0d1018e272c0e5878b0e0a492c2f580fd026204cc16a814f160d04c6383919700362baa07ec9cb018e072c3c086d301fa1c1c8cb803d003628e207ec1cb0f021b4c063803d071d034606380d1032a03f400381c903961e1c3368707109228bc9c68ae081fb001c0e4838f271a2bb438581ca81a3052c0634025818e10fc0128cd500260384068822902a503be21f88931fb503861c2862f0c1a4edc0099483029d009631780c70c1a009407080132906006c17b800d0ad20b4a070c0c7000e00940e4860d0026006c070842d0b5615a41b885a32175038662b843f103a099497e4025818e001c92081c90c5e072c3c086d30be6217c8bd81db036a038407785250a46004c6a5842d0c1603a483885ab08ee060c01284b101fa060409b40ef887e183497e40e181de031c003917b152249040ed81b50c1a10fc31780e102aa115a070c5250a46423c07040ef818e025400340e1853e0bdc9d240c78262)))) (q (q (ReplayFast.packedGroup 6 0x16c0368e1e80ab01dc1c2813300a901ee6fb9057001a418202ac3850906016c7ed80d90036394c2a881a300aa42540068e2680ef15ac03b816d03ba120c3e640778ad60c247dd90dd0906016c1a8907680d7009403b406580ca01ec0678597038a15a43f7806b01bd01ee032856900f616ac0d58fcb0112103c8be852a811307142b490af00ce05bc0e6809480f707142b4917b07460224033807b02dd02260368e1480f745ec1d180650ad201ac03d801d039202240e280950b46019c85782e12149022614882c10dae1aec036820c80f707142b4842d1a9a42940338095029e05dc258883880d708742eb806b090501de344800680cb01dc0e280650046071400384f907c2031462e875727f6073a032c00709f205b40d7807b0a1e1d3c3ab90d50db61e7c0e78f6880c702ec36a403d8042155c01e405583460a1c85440178416005c0048001085a0cb432a86230c0e157c0ee8e4f085a394c82280552116034c7b790ef011202cc20b835507ea042c04d80a3119a019200bc0010c46082c00b80a50222015c37c80610316018c13980a988960554064812280c344ac03040a58002188c004801700ae1be42a68a11065a0ff41ff82a108ae1744094810a802f005c00086230416113c052819b02f209ca052c0010616113c2af820b0c46112405280db02cd02961f8815700a60a1c06440178002188c05280ab015a005c227805701d6018200bc0010c0e002432a820b0c46157c09380e7089202a418480170c7e0d2c6fa810f1f5d02a605680a90156029407587d0824f02a42af80010c46049c0868272824f37d41058d9f1f5e09cc418810f840a4082073c0ad2942015a004c0e70142177c311845100121be411b8c10801317742af8607024e002401c9181242a1572014c37f070e0cb42cc86070c82453c778861d021e114c0148871033900a601481c30372202410d88b4821f1664320861d0c3e0cb42cc8ef10472113422185e70c0e10e40878260826b3c940da910082671be402383fc82630fdc29b4047808e10b2097c4bf005d040e08180528257497c228411f9f0242e424690b08233417c0498df48227069c0c4402786fe0c04416880903e24f0c1cc836b004d04260a981510aae03a2081d317002103ee019802081df01e4029404d803604840298451009a4b9a075c18b113900de480803681bf06ac2d5842d0a6215a485d40c9819241a2067c569019d035e77b8f05091a3b0a067c0770b2e06ac2d58d5d106901de03b8563019e16a40d585ab1ab9033e0e28007003a033c0e88710819f001c0e2807b87be023203bc007036601dc0e2801d0276008a03bc1c50b46007400381c5036605b443e87510ee21c4499f808c803b03dc03b818f003a116403184ef04e5007600e820b01ee01dc0ca807b00d2033c22984ef20de035c09080db982609ca067c01b0892035c83a401d81ee01dc0ca820b00f601a40cb818f0ada114c68985d90bc60074130407781ee065c0ca818f00ee033c2b684271df5033e32b80f7069201dc06d859d0416065406740db8036036c22b40cf80f617f401280d70de6033c3258641223e1e8a06dc1230082108469292e681af12fc03d40cf80da30e205ace2d1c3a36aa03bc349016a082c0ca865701f6033c03b8020819f065410580f700f6195c0b280cf028a0df486e40cf8416008401980410036520c22b800706ee1ce203bc0fb0bde16842c080f700f617f40128077050a338439584b7097e010400d845702460ddc1db8d25106e051205ac20b01690326837848d1ef1031600381d1004605b205bc01b08a502d601180b1811a00f626d803c812f006c091400d87560032049c3ad0019022e1d7800c80df0ea4006406988ea0032033c3930019017624283d08023128c0084053894e0042026c4c5002101063178010804f175411f4023804e008c01091b11a71009e012800d0042008c003802702e20542019c3bb097e0c7a011c02302a200cc05c84b1049a05ba019c0330c5e04c42cb883502660c540b785fd0a2a0082019c1310046004401980b9009a05442cb8195106a01040a08021020603bc6538ca5045a0f2a026c02302a212b409983150b260082011c4db009a008c099816f0bfa0ac4098404d809e010405c841d001a03dc058403d837e00840988109025e01a40108131016e001c280860b00a604cc0df804d00ba18bc21f81731da605440b7800d007a019c612405d804204c40df81bd00ba01bc2e78195004a01043c88103192101be06d8a7a80bb04c42e085c51ef6040c0ca8040809b008409880b7000e0a440df81bd0192013400884ab0b924b941db81511186450c0e48e4f206e3414871404d809a0082029c05d062a16fc2e581d8809b06fc06484db02620134097805300de01a60e280db00d101be1ca8007087e18bc280874d0c16087c0b9842d19d62172029c587096205442db8771234214f40348579000e071427b860b02e501361598319048209fa01fc5ef011500f62fe812b0dea05348a2403781d61142019c021001a037c0b7402786f61ce40104025806606dc317843f006e009c3a68025096a054462b803d19ce214c00680fb000e025c913403d80660c140db40278066009425a8151036e056c09a826b0da23e12012c033028a00f401280270ee22124010403d806606dc21f8c570c5e) (q (ReplayFast.packedGroup 6 0x1dd400340cf80023aca065c93d000d03260008ef0818f000420640c58002373a02cc00100b102fe7b18006817b000467c40bb8002343a058c647000d02b6071800681572a6400340a98002153a052c001151d028e8a08006813f00042b8409d80024bd204dd1db000d02564198006811b44c40034089a22e001a043c001061d021631280068107187c00340818ca6001a03cc619000d01de304800680eb181c003407180022da2035c00103310196000819c80c7157c003406180020a7a02dc623000d015e315800680ab18a4003404f8c42001a026c00105dd003e000800e808700047a1403f8002021201cc63f0809008e00080228067006c09580b6805b0fec0b1402b8902001a00bc0070902194c25b84bf09ea477c04b40038002373c0be8c5a8003001c016802b0002005c311861b05da1124019820b00e244ac6e180610f2e000c2ad402d800e00b418480010056005c311861b05da112432a828f21ba0d147cb8107197e0d3400b402d805a4af400380010056112400b861b005a02bc31182ed017607ec1478038805b001c00b82ed000200ac311861b0892094c1478345005a00e665f8c7903722242016c007002e00cc105819e802f001c01c8007000200ac22480a120e2185c00b85650a2e0e0c1c585e9005a20b403a807900aa5214064402d800e00ac0009071002e15942918617014211241a28e95000e00ac0509071002e032a015c0070086051c01680170002188c019820b050e00fc02b86f9074a0e8c05e802b027a0322021c0070066082c000802d002e0a241d18623208a015a016c007000200cc021861b0059010e003820b006644ac003848b009a00fe00380398066082c8224033800e000410580330086122c01f861b007202f4729804d851e0ae401dd093214a00347114039800e00fc021848b04a60644000861b0066082c0268287007600e42ed804f051e050c2f185591e9e0a0c9ea811e809f176c02784570286057c31b86c4809f001c2f187630ab23d3c0f792088073001c105804d050e00fc19f80010c36010c24586f90072013c08f868d0e45013e019815527aa115a01dc00704160134143804300761be4a2283a30e8e055408f403b800e082c02680330616195401d804f08ae177c877842d07f24f540b3404f800e057c000844b032200fc1a680430066082c216908b0d8a087405f86370b320774a1e8cbe809b001c019820b00c6051a01dc007007e0cfc021848b00020134136820b00660a1c01d812f0c36013c22583450b560202027c03308ae4f5400380330086122c0768105009d0136003820b000200cc185803f050e0d3430d8043091603b432a821d1eca0774026845721e24f540b383f3009f02d406b81151eb50136225815f080a18dc1a28cbe807f001c02680330086195431385d908ae00041058063050e00fa026c007008612a4a2280330caa189c2ec845706160b8c105842d1ca60fac2a8809702aa0374550800d20c9010e003830b0002082c32a8623002e028402182190859010e00380010c46005c0198057184e0e8c3a3803f80ae1be4054403b9c42424400690a28067001c185800100661f1c0728007061600cc14787c6806f01b47114033800e082c1748007000200cc24580ed089e00dc7ad81151df900de7118033800e005c35940259bda3eac102901c804705540ce402180ce42a200ed0a3216a024c710400b8016001c329820b0902007422880d921be255200ec0070902082c329801d0b2e102c7cb838305c6010402e91410072148c2a78dcf0239007600384810416194c00e80210bbe2a641a382ff02621e343864021800e4504329820b0902437434a80b71b9e0b744158e9118b500760038653090217642ea90dd068d001e01f80230bde007400380210066013c20e802501ee326c2c085a11a9e1dc42dc829702d500ce01f8023003a010c01d816b006600940f080c68067001c02d801d00760214010814b0066006c020803f00d616840b5804d024a02740bf87db00ca03d401b93d10e9a15a201dc021007e008c003859700ee0094186803b062a0ab41208083041e053c04f84ad024a0132041c11b0041013602d8007007e165c020804d0242138c879403b807e0084003805b00d605ec07480330082006c032845308a23c8c01d80ff0706020c44b8c4911ce11f203bc03f0086008c2f783c680d700fc01185ef003a001c45181810306044c06881a5004217f418a823080b70074003805b00f2228c0c081850306044c0c48dd701a217bc01080970b0a405a02dc05b007e0a540034065800e00fc02084f11f3500fe00e81ad053e007417b803e80ab01d4077403f80da377201ec00b21b900ee00e81a9064e007417a81cb0761007601d80b10042015401d801d007a0654012403d8b0200fa01dc03b008201540118195290601aa01dc05500ee00ec0118195010e17bc01080250bfa12fc98c403b807a015403b808d003a038491d86d10076008201ec065007a008405880890392230c0b6408980aa01dc00e82c100761b4201ec089007a03a2044c0fb00ef01dc04a803d02f501de0b78055003a065404380251a9e05ea031c01b02aa0644090805300c609da02ac055000e165c0588595004201dc2f78d3880ef042425880b9000a155c0794007800e0314300802080ab015402dc42d0906) (ReplayFast.packedGroup 6 0x2dc020800d0242025c8dd815d06ca005c32083ef0065000e0018005001e005405b40058082009403b800d014602140708043004d000e01280770046000c05182872171000e0018025000e003c00a807d08a60044221817d021a316c0668427083e03cc3f08d3b000a007403680691c150076596831500e1001603385a3214d000e01180250006001c006802f000a00ac27a8e91002a01f40568c5b08a6033407987e103ce00fc18a83291625001600e8005003e02e2011c003003a12dc0588005017212fc00fc5ef007e0c5481689ed06662e945eb84ad0b0a105200ec4d5000e027c1e283a5003e008c01484bb003900a626a80de803f003c26a809f078a007c25e80df2171009e0078065000e03a403b801b0242025c0138c1302aa05640ab82eb028e039c2f280f1197d007e26a8007001e00bc2d1806d01b638c200ac00700fa002400f400d802a0204006800701be03e2000c0d50001009ea1e8000802b020c000400f80b60002006c04f00010026004838507061254006804100ba3f3a006c049001a00241c2801502c20e0c22680070206005c07c84190062003a00bc001010644da00ac001000e031416e800301f2010403c8694801b05548dd4009800e00340044011897e0072001c065000602c2006c00d089a001c06983e90e3e01640088052801b11340039265068e0554029800d083200462b2800f848e02d40498010801b001c004c56501f1001e0008075006e016c0318007001a00240078e25020e005434a80c1022e137402682d10136326404c4015800200dc031800d001e303c712805b08a60114760400f800200dc02d800708a203642208001000e00dc041805b184644a427a809e801b000400380370106016c0049371004a003401691cf001e00540aa80ff0202005c09680d8802f000400480830c82018c0ee806100b64dc403a83ef089a1d340298027224a023c0578c5b0161005600080370012020c007864100b6001c03a80650162000c014807f00360fbc029400f800200dc02d8009010600340168007004a018c8e781dd00c218fc01c8401089a50c404c400d800200dc00480830079001e000804d000200dc02d800726e21c8c004871f0106037c01d845924ea003ca458d2301aa03b4034801700e642a40069094801f000401b80df00b600ec22c927508a2179c00393710e46034c38f807501de003c00a82eb01aa002c2a380ed00d2005c0398f93001a42a201dc001006e037c003800901a6020c03a83f707ea0e1c01d80f50c8249d4a18816101de4fe4a1a4007800200dc004805b01a61c7c0418d17085a0b7411394290166013405e88cd1ebe026ca18821700be11640038d36808f2ee44e6848f1eb900de02380e5006d011e000804d00ea0214040809f00ca011c03a80850c7a18ec0648f5f0c6a0144229804b08a1014603a85e70aa6090a023c0470049008e05b80230241011e03b80850102019404e809f008e152c9b880f6808f01dc0428081013e0f14032809d1ebe037c31e8635008e008c090804b01fa1be408f404b800201dc8aa8c11014d011e22c8453264e055c02f402d88b2114c1c3805f005a48ca022c04500bd00ee02f80aa800f0c3403180ab08b2110400480071952017a012c04d0001007e00080d900b600ea008d09f215a12347bf4001812203940008011008d0006000806080230244274800100c2007c00880250096019c009404b800203b2012c08b20450046000809100c2007ca22801101da407a008c091003e51148319061010201542ec802508ba12fc79b88e10021009606580cf008d000600f80250122012c2b2808100aa17640008fdb01c5000600f8091288a01bc01285650a46000474a4025811a012a00fc07500aa020406780a08003000400f941700ae009403a80d100aa014488040258002007c02b84691b2a05a4a089415020a03ec03d80250b46029203dd04f01123d0200fc001003e015e06b80dd14b1007e0658046800301ec03b80cb00aa015c000863b0c7a03240618d3b0a9a011c06b80dd003e0462061c0c904ba096c06b80dd04f2007c33d811880f7505c326807501a2015431d863d018604d2037c06f00f5028603a80550102011a045c0931bb9022622f80c6808f011c025c09100025114216806f070a159483280931bf5011e03a80550c76012c0238090809701d402a863d0c76022406880a1000201bc02580911ca6154421683f704be022c082cdf10646407a045c0931bf2377422d80ec80970854025838d000e0772000cd13011601d404480550c7618f406790230122394c21680470aa201ec83a8007000103ee6b38d950e35022e04590751a3e41b2045c08b019f033c048408b8b5612dc6b3871b23064122000c0ed097a0002037c06f1be2022c828406f80de024c6f740f39bfe4204049908281ab03ec08280f3001a0352082c06f0116378a07dcde12056024c81740f7a252142207ac44d00bd026623780990126196a014c0d908a2108c2f38552800300044e240078052001a004c009000d004e000801281e7070400340cd80020332077c00104b103b6000823281d7000462740d581aa001a074c001279d023e000808e81cf000447b40e5800209c2071c001030d017e003800100bd0386000900881bf00044ab40dd8002269206dc00113bd035e00084c081a3))) (q (ReplayFast.packedGroup 2 0x21c39b86b301d500062ef80250022001c007800d000202fc04a40018bbe009403b80030bce3b8c008818d015a00146148007001e01840008047002612fc03480208003003c003800d004a025400180610bbe01dc2f38ee3007e03b40008385253a00d2008c0df0005001600180050e3e006c0078f2308a2) (q (ReplayFast.packedGroup 1 0x6001800f00021144229839f001100060078005004a000c03b800d0bbe179c77180071852034c008800101de01ac05480bb0fc202bc0fb800b0032) (ReplayFast.packedGroup 0 0x4a01dc00080a30021)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35735 : (runProg 6 (evenMask 217) (s35735,get4 s35735 0) p35735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [57] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h30 h40 h52 h56 h63 h64 h68 h76 h80 h84 h90 h93 h100 h106 h107 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u16 := (R u80 Z758 80)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35735 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4267 u90 90) u100 100),(R (R Z7625 u40 40) u52 52),(R u1 Z5 1)⟩,⟨(R u20 Z973 20),Z5293,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1974 u110 110),Z5855,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3032 57),(R Z6852 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z269,Z4464,(R Z7777 u40 40),Z269⟩,⟨(R u71 Z1169 71),(R Z5410 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u106 Z2280 106),Z6188,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3384,Z6975,Z3384,Z3384⟩⟩,⟨⟨(R u106 Z484 106),(R Z4939 u90 90),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5534 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z6524,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3617,(R Z7168 u52 52),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z745 71),Z5049,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,(R (R Z5674 u100 100) u107 107),Z1744,Z1744⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z6743 u40 40) u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3859,(R (R Z7390 u40 40) u52 52),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4300 u90 90) u117 117),(R (R Z7692 u28 28) u40 40),(R u65 Z27 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5328 u90 90) u93 93) u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),(R Z5976 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3116,(R (R Z6875 u40 40) u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z310 7),Z4524,(R Z7823 u40 40),(R u7 Z310 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5439 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2342 u110 110),Z6264,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3451,Z7024,Z3451,Z3451⟩⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),(R Z4962 u117 117),(R (R (R u12 Z571 12) u16 16) u28 28),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨Z1584,(R Z5566 u93 93),Z1584,Z1584⟩,⟨Z2599,Z6580,Z2599,Z2599⟩,⟨Z3668,Z7223,Z3668,Z3668⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z5213 u107 107),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R Z1814 u100 100),(R (R Z5703 u100 100) u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6765 u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3881,Z7515,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4374 u93 93) u100 100),Z7727,(R u65 Z66 65)⟩,⟨Z1108,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1108,Z1108⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6029,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6892,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4608 u107 107) u117 117),(R Z7852 u52 52),(R u71 Z333 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5474 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u63 Z2415 63),(R Z6384 u40 40),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3521,Z7055,Z3521,Z3521⟩⟩,⟨⟨(R Z650 u93 93),Z4989,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u80 Z1640 80),(R Z5596 u100 100),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2643,Z6664,Z2643,Z2643⟩,⟨Z3758,(R Z7256 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z853 65),(R Z5238 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z5741,Z1894,Z1894⟩,⟨(R u57 Z2935 57),(R (R Z6804 u52 52) u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4091,Z7548,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z4406 u93 93) u117 117),(R Z7750 u28 28),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1129,(R (R Z5384 u90 90) u107 107),Z1129,Z1129⟩,⟨Z2207,Z6104,Z2207,Z2207⟩,⟨Z3321,Z6919,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z405 1),Z4675,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1388,(R Z5510 u93 93),Z1388,Z1388⟩,⟨Z2485,(R Z6456 u28 28),Z2485,Z2485⟩,⟨Z3575,(R (R Z7132 u28 28) u40 40),Z3575,Z3575⟩⟩,⟨⟨(R u80 Z690 80),(R Z5021 u107 107),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u1 Z1678 1),(R Z5628 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6717 u68 68),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3801,(R Z7290 u52 52),Z3801,Z3801⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5261,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1947 u40 40),(R (R Z5807 u107 107) u117 117),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u121 Z2960 121),(R Z6831 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4218 u107 107),(R Z7589 u28 28),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4278 u90 90) u107 107),(R Z7633 u28 28),(R u1 Z13 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5301,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u7 Z1990 7),Z5878,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),(R Z6860 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z291,(R (R Z4480 u100 100) u107 107),Z7800,Z291⟩,⟨(R u71 Z1175 71),(R (R Z5422 u93 93) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2299,Z6208,Z2299,Z2299⟩,⟨Z3390,(R Z6980 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z519,(R Z4944 u90 90),Z519,Z519⟩,⟨(R u126 Z1541 126),(R Z5540 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2548 121),(R Z6536 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,Z7176,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z751 71),(R Z5195 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,(R Z5680 u100 100),Z1757,Z1757⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6750 u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3863,Z7492,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4316 u93 93),(R Z7696 u28 28),(R u65 Z31 65)⟩,⟨Z1080,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1080,Z1080⟩,⟨Z2058,(R Z5988 u68 68),Z2058,Z2058⟩,⟨(R Z3120 u122 122),(R (R Z6879 u52 52) u68 68),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4540 u117 117),Z7827,(R u71 Z320 71)⟩,⟨Z1235,(R Z5446 u100 100),Z1235,Z1235⟩,⟨Z2347,Z6280,Z2347,Z2347⟩,⟨Z3456,Z7039,Z3456,Z3456⟩⟩,⟨⟨Z609,(R Z4971 u93 93),Z609,Z609⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5573 u93 93) u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2608 u122 122),Z6592,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3675,Z7234,Z3675,Z3675⟩⟩,⟨⟨(R u1 Z817 1),(R Z5218 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1820,(R Z5720 u107 107),Z1820,Z1820⟩,⟨(R u63 Z2839 63),(R Z6775 u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3885,Z7521,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4386 u93 93) u107 107),(R Z7737 u28 28),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z5358 u90 90) u100 100),Z1114,Z1114⟩,⟨(R u106 Z2164 106),Z6048,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u63 Z3231 63),(R Z6896 u40 40),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4624,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1360,Z5481,Z1360,Z1360⟩,⟨(R (R Z2448 u107 107) u127 127),Z6408,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3528,Z7088,Z3528,Z3528⟩⟩,⟨⟨Z659,(R Z4995 u100 100),Z659,Z659⟩,⟨(R u80 Z1644 80),Z5603,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2647,(R Z6677 u40 40),Z2647,Z2647⟩,⟨Z3762,Z7268,Z3762,Z3762⟩⟩,⟨⟨Z864,Z5242,Z864,Z864⟩,⟨Z1902,(R Z5789 u107 107),Z1902,Z1902⟩,⟨(R u57 Z2940 57),(R Z6809 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4107 u117 117),(R Z7562 u52 52),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨Z194,(R Z4416 u93 93),(R (R Z7754 u28 28) u40 40),Z194⟩,⟨(R u7 Z1139 7),(R Z5390 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2214,Z6124,Z2214,Z2214⟩,⟨Z3326,Z6923,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),Z4704,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,(R Z5515 u93 93),Z1392,Z1392⟩,⟨(R u80 Z2489 80),Z6472,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3593,Z7141,Z3593,Z3593⟩⟩,⟨⟨Z705,(R (R Z5025 u107 107) u117 117),Z705,Z705⟩,⟨(R u65 Z1695 65),(R Z5643 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6724 u68 68),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3808,(R Z7310 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R u20 Z921 20),Z5266,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1951,Z5818,Z1951,Z1951⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6836 u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨Z4224,(R Z7593 u28 28),Z4224,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4284 u90 90),(R Z7643 u28 28),(R u1 Z18 1)⟩,⟨Z1032,(R Z5316 u90 90),Z1032,Z1032⟩,⟨(R u7 Z1996 7),Z5918,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6865 u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z295,(R Z4490 u100 100),(R Z7809 u40 40),Z295⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5427 u93 93) u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2316 u61 61),Z6232,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3433,(R Z6990 u52 52),Z3433,Z3433⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4948 u90 90) u117 117),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1553,(R (R Z5554 u93 93) u107 107),Z1553,Z1553⟩,⟨(R Z2584 u52 52),(R (R Z6552 u28 28) u40 40),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3651,Z7204,Z3651,Z3651⟩⟩,⟨⟨(R u80 Z798 80),(R Z5200 u90 90),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1768,(R Z5685 u100 100),Z1768,Z1768⟩,⟨(R u62 Z2790 62),(R (R Z6754 u28 28) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3873,(R Z7499 u52 52),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4334 u107 107),Z7709,(R u1 Z36 1)⟩,⟨(R Z1097 u30 30),(R (R Z5343 u90 90) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2080 u120 120),(R Z6004 u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 Z3191 62),(R (R Z6883 u52 52) u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4594 u107 107),(R (R Z7835 u40 40) u52 52),(R u71 Z325 71)⟩,⟨(R u57 Z1245 57),(R (R Z5450 u100 100) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2362 62),Z6352,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3503,(R Z7043 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z623,(R (R Z4975 u93 93) u117 117),Z623,Z623⟩,⟨Z1606,(R (R Z5582 u93 93) u117 117),Z1606,Z1606⟩,⟨Z2613,Z6616,Z2613,Z2613⟩,⟨Z3722,Z7244,Z3722,Z3722⟩⟩,⟨⟨(R u1 Z828 1),(R Z5227 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5726,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6795 u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R Z4060 u90 90),(R Z7527 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4391 u93 93),(R Z7741 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1119,(R Z5365 u90 90),Z1119,Z1119⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6064 u28 28),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6900,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4635 u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1369,Z5486,Z1369,Z1369⟩,⟨(R (R Z2452 u107 107) u127 127),Z6424,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3563,(R Z7097 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z5000 u100 100),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u80 Z1651 80),(R Z5618 u107 107),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2656,(R Z6685 u40 40),Z2656,Z2656⟩,⟨Z3776,(R Z7276 u52 52),Z3776,Z3776⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z5249 u100 100) u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1922 u117 117),(R Z5794 u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2947 57),(R Z6814 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4192 u90 90),(R Z7578 u28 28),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4434 u107 107),(R (R (R Z7761 u28 28) u40 40) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5395 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u12 Z2249 12),Z6144,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3339,Z6953,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z430 65),(R Z4925 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5521 u93 93) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u80 Z2499 80),(R Z6488 u52 52),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3608,Z7155,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z722 7),Z5031,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z5655 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2731,(R Z6734 u68 68),Z2731,Z2731⟩,⟨Z3827,Z7337,Z3827,Z3827⟩⟩,⟨⟨Z958,(R Z5280 u107 107),Z958,Z958⟩,⟨Z1957,Z5826,Z1957,Z1957⟩,⟨Z3018,(R (R Z6841 u28 28) u68 68),Z3018,Z3018⟩,⟨(R Z4239 u117 117),Z7605,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4292 u90 90),(R Z7651 u28 28),(R u65 Z22 65)⟩,⟨Z1049,(R Z5321 u90 90),Z1049,Z1049⟩,⟨(R u71 Z2012 71),(R Z5956 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3106,(R (R Z6869 u40 40) u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4500 u100 100) u117 117),Z7814,(R u7 Z304 7)⟩,⟨Z1210,(R Z5434 u107 107),Z1210,Z1210⟩,⟨(R Z2321 u61 61),Z6248,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3443,Z7003,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z555 12),Z4955,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u63 Z1566 63),(R Z5560 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2590,(R Z6565 u28 28),Z2590,Z2590⟩,⟨Z3661,Z7216,Z3661,Z3661⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5204 u90 90) u117 117),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1788,(R Z5691 u100 100),Z1788,Z1788⟩,⟨(R u126 Z2818 126),(R (R Z6759 u40 40) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3877,Z7508,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4351,(R Z7716 u52 52),(R u1 Z40 1)⟩,⟨(R Z1102 u30 30),(R Z5347 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2095 57),(R Z6017 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3199 126),Z6888,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4602 u107 107),(R (R Z7846 u40 40) u52 52),(R u71 Z329 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5457,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2402,Z6368,Z2402,Z2402⟩,⟨Z3510,(R Z7048 u40 40),Z3510,Z3510⟩⟩,⟨⟨Z632,Z4983,Z632,Z632⟩,⟨Z1634,(R Z5591 u100 100),Z1634,Z1634⟩,⟨(R Z2635 u52 52),(R Z6636 u40 40),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3738,(R (R Z7252 u28 28) u40 40),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5231 u93 93) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1876,Z5732,Z1876,Z1876⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z6799 u68 68),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,⟨Z4071,Z7535,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4400 u93 93),(R Z7745 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1125,(R (R Z5369 u90 90) u117 117),Z1125,Z1125⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6080,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6907 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4655,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,(R Z5495 u117 117),Z1376,Z1376⟩,⟨(R (R Z2477 u16 16) u64 64),Z6440,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3569,Z7114,Z3569,Z3569⟩⟩,⟨⟨(R u80 Z681 80),Z5006,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u1 Z1663 1),(R Z5623 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,Z6705,Z2663,Z2663⟩,⟨Z3784,(R Z7284 u40 40),Z3784,Z3784⟩⟩,⟨⟨Z909,(R Z5253 u100 100),Z909,Z909⟩,⟨Z1931,(R Z5800 u107 107),Z1931,Z1931⟩,⟨(R u121 Z2956 121),(R (R Z6824 u40 40) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4203,Z7584,Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4440,(R Z7765 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5401 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2259,Z6168,Z2259,Z2259⟩,⟨Z3375,(R Z6961 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z446,Z4930,Z446,Z446⟩,⟨Z1458,(R (R Z5526 u93 93) u100 100),Z1458,Z1458⟩,⟨(R u57 Z2509 57),Z6504,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R Z7163 u40 40),Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5040,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1715,(R (R Z5659 u100 100) u117 117),Z1715,Z1715⟩,⟨(R Z2741 u61 61),(R (R Z6738 u28 28) u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3832,(R (R Z7357 u28 28) u40 40),Z3832,Z3832⟩⟩,⟨⟨(R Z967 u84 84),Z5286,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1966,(R Z5839 u117 117),Z1966,Z1966⟩,⟨(R u57 Z3022 57),(R (R Z6845 u28 28) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4259 u90 90) u93 93),Z7614,(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4268 u90 90) u100 100),Z7627,(R u1 Z6 1)⟩,⟨(R u20 Z976 20),(R Z5294 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1975 u110 110),(R Z5858 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3033 57),(R Z6853 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z270,(R Z4470 u100 100),(R Z7787 u40 40),Z270⟩,⟨(R u71 Z1171 71),(R (R Z5413 u90 90) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6192,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3385,Z6976,Z3385,Z3385⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4940 u90 90) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5535 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R Z6528 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3618,Z7169,Z3618,Z3618⟩⟩,⟨⟨(R u71 Z746 71),(R Z5052 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u106 Z1746 106),(R (R Z5675 u100 100) u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u62 Z2777 62),(R Z6744 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3860,(R Z7393 u52 52),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4307 u90 90),(R Z7693 u28 28),(R u65 Z28 65)⟩,⟨Z1076,(R (R (R Z5331 u90 90) u93 93) u107 107),Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R Z5980 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3117,(R (R (R Z6876 u40 40) u52 52) u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z317 7),Z4528,(R Z7824 u40 40),(R u7 Z317 7)⟩,⟨(R Z1232 u120 120),Z5441,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2344 u110 110),Z6268,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3452,(R Z7025 u52 52),Z3452,Z3452⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),Z4964,(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨Z1585,(R Z5567 u93 93),Z1585,Z1585⟩,⟨Z2602,(R Z6584 u40 40),Z2602,Z2602⟩,⟨Z3670,Z7224,Z3670,Z3670⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z5214,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5717 u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6767 u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3882,(R Z7517 u40 40),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4376 u93 93) u100 100),(R Z7732 u52 52),(R u65 Z67 65)⟩,⟨Z1109,(R (R Z5355 u90 90) u100 100),Z1109,Z1109⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6032,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u63 Z3228 63),Z6893,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z334,(R Z4614 u107 107),Z334,Z334⟩,⟨Z1341,(R Z5475 u107 107),Z1341,Z1341⟩,⟨(R u63 Z2417 63),Z6392,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3522,(R Z7066 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R Z651 u93 93),(R Z4991 u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1641,(R Z5599 u107 107),Z1641,Z1641⟩,⟨Z2644,Z6672,Z2644,Z2644⟩,⟨Z3759,Z7261,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z854 65),Z5239,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,(R Z5743 u117 117),Z1895,Z1895⟩,⟨(R u57 Z2936 57),(R Z6805 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4092,(R Z7557 u40 40),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4407 u93 93) u117 117),(R Z7751 u28 28),(R u12 Z159 12)⟩,⟨(R u7 Z1132 7),(R (R Z5385 u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2209,Z6108,Z2209,Z2209⟩,⟨Z3322,Z6920,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z415 65),(R Z4679 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,(R (R Z5512 u93 93) u107 107),Z1389,Z1389⟩,⟨Z2486,Z6460,Z2486,Z2486⟩,⟨Z3579,(R Z7133 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u80 Z692 80),(R Z5022 u107 107),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u65 Z1689 65),Z5630,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6719 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3803,Z7291,Z3803,Z3803⟩⟩,⟨⟨(R Z915 u90 90),Z5262,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1948 u40 40),(R Z5809 u107 107),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u121 Z2961 121),(R Z6832 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4219 u107 107),(R Z7590 u28 28),(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4279 u90 90) u107 107),(R Z7638 u40 40),(R u1 Z15 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5305,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u7 Z1992 7),Z5890,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),(R (R Z6861 u52 52) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z292,(R Z4482 u100 100),(R Z7801 u52 52),Z292⟩,⟨Z1182,(R Z5423 u93 93),Z1182,Z1182⟩,⟨Z2304,Z6212,Z2304,Z2304⟩,⟨Z3425,Z6981,Z3425,Z3425⟩⟩,⟨⟨(R Z540 u76 76),(R Z4945 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1542 126),(R (R Z5551 u93 93) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2560,(R Z6544 u28 28),Z2560,Z2560⟩,⟨Z3644,(R Z7178 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5196 u90 90) u100 100),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u106 Z1758 106),(R Z5681 u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6751 u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3864,Z7494,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4319,Z7705,(R u65 Z32 65)⟩,⟨Z1082,(R (R Z5338 u90 90) u93 93),Z1082,Z1082⟩,⟨Z2071,(R (R Z5992 u28 28) u68 68),Z2071,Z2071⟩,⟨(R Z3121 u122 122),(R Z6880 u68 68),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z4548,(R Z7828 u52 52),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),(R Z5447 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2351 62),Z6284,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3458,Z7040,Z3458,Z3458⟩⟩,⟨⟨Z615,(R Z4972 u93 93),Z615,Z615⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5575 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2610 u122 122),(R Z6596 u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3677,(R Z7238 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5223 u93 93) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,(R (R Z5721 u107 107) u117 117),Z1822,Z1822⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6777 u52 52) u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3886,(R Z7522 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4387 u93 93) u107 107),(R Z7738 u28 28),(R u65 Z71 65)⟩,⟨Z1115,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1115,Z1115⟩,⟨(R u106 Z2166 106),Z6052,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6897,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4627,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1363 u28 28),Z5482,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2449 u107 107),(R Z6412 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3530,(R Z7090 u40 40),Z3530,Z3530⟩⟩,⟨⟨Z661,(R Z4996 u100 100),Z661,Z661⟩,⟨(R u80 Z1646 80),(R Z5604 u117 117),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2648,(R Z6680 u40 40),Z2648,Z2648⟩,⟨Z3763,(R Z7273 u40 40),Z3763,Z3763⟩⟩,⟨⟨(R u20 Z866 20),(R Z5243 u117 117),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1919,(R Z5790 u107 107),Z1919,Z1919⟩,⟨(R u57 Z2941 57),(R Z6810 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4108 u117 117),(R Z7566 u52 52),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4422 u100 100),(R Z7758 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5391 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2242,Z6128,Z2242,Z2242⟩,⟨Z3333,Z6926,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z424 65),(R Z4715 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,(R Z5516 u93 93),Z1393,Z1393⟩,⟨(R u80 Z2490 80),(R Z6473 u40 40),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3594,(R Z7147 u40 40),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z716 7),(R Z5027 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z5645,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z6726 u40 40) u68 68),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3809,Z7316,Z3809,Z3809⟩⟩,⟨⟨(R u20 Z926 20),(R Z5277 u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1953,(R Z5819 u117 117),Z1953,Z1953⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6837 u52 52) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4228,(R Z7594 u28 28),Z4228,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4287 u90 90),(R Z7646 u28 28),(R u65 Z19 65)⟩,⟨Z1044,(R (R Z5318 u90 90) u107 107),Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R Z5934 u40 40),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6866 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z296,(R Z4494 u100 100),(R (R Z7810 u40 40) u52 52),Z296⟩,⟨(R u56 Z1197 56),(R Z5429 u93 93),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2318 u61 61),Z6240,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3434,(R (R Z6996 u28 28) u40 40),Z3434,Z3434⟩⟩,⟨⟨(R Z545 u107 107),(R Z4950 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1554,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1554,Z1554⟩,⟨Z2585,(R Z6556 u28 28),Z2585,Z2585⟩,⟨Z3653,(R Z7210 u40 40),Z3653,Z3653⟩⟩,⟨⟨(R u80 Z799 80),(R Z5201 u90 90),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1773,(R Z5687 u100 100),Z1773,Z1773⟩,⟨(R u62 Z2792 62),(R Z6755 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3874,(R Z7502 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4336 u107 107),(R Z7713 u40 40),(R u1 Z37 1)⟩,⟨(R Z1098 u30 30),(R Z5344 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6008 u68 68),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6884,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4595 u107 107),(R Z7838 u52 52),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z5452 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2364 62),Z6356,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3505,Z7044,Z3505,Z3505⟩⟩,⟨⟨Z625,(R Z4977 u93 93),Z625,Z625⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5587 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2629,Z6620,Z2629,Z2629⟩,⟨Z3733,Z7245,Z3733,Z3733⟩⟩,⟨⟨(R u1 Z830 1),(R Z5228 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5727,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6796 u28 28) u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4064,(R Z7528 u28 28),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4392 u93 93),(R Z7742 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R Z5366 u90 90),Z1121,Z1121⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6068,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u126 Z3302 126),Z6903,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4636 u117 117),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1372,Z5488,Z1372,Z1372⟩,⟨(R (R Z2453 u107 107) u127 127),Z6428,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3564,Z7100,Z3564,Z3564⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z5003 u107 107),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u80 Z1652 80),(R Z5619 u107 107),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2658,(R Z6688 u40 40),Z2658,Z2658⟩,⟨Z3778,(R Z7278 u40 40),Z3778,Z3778⟩⟩,⟨⟨Z882,(R Z5250 u100 100),Z882,Z882⟩,⟨(R Z1923 u117 117),(R Z5796 u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6815 u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z4196,Z7581,Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4435 u107 107),(R (R Z7762 u28 28) u40 40),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5397 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2250,Z6148,Z2250,Z2250⟩,⟨Z3341,(R Z6954 u40 40),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z431 65),Z4926,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5523 u93 93) u100 100) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u80 Z2500 80),Z6492,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3609,(R Z7156 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z723 7),(R Z5032 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R Z5656 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R Z6735 u68 68),Z2735,Z2735⟩,⟨Z3828,Z7339,Z3828,Z3828⟩⟩,⟨⟨Z961,(R (R Z5281 u107 107) u117 117),Z961,Z961⟩,⟨Z1960,(R Z5828 u117 117),Z1960,Z1960⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6842 u28 28) u68 68),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R Z4240 u117 117),Z7608,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4295 u90 90),Z7669,(R u65 Z23 65)⟩,⟨(R Z1072 u117 117),(R Z5322 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2013 71),(R Z5960 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3107,(R Z6870 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z305 7),(R Z4506 u100 100),(R Z7817 u52 52),(R u7 Z305 7)⟩,⟨Z1222,Z5435,Z1222,Z1222⟩,⟨Z2334,Z6252,Z2334,Z2334⟩,⟨Z3445,Z7016,Z3445,Z3445⟩⟩,⟨⟨(R u12 Z561 12),(R Z4957 u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u63 Z1568 63),(R Z5561 u93 93),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2592,(R Z6568 u28 28),Z2592,Z2592⟩,⟨Z3663,(R Z7217 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5206 u90 90),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1790,(R (R Z5694 u100 100) u117 117),Z1790,Z1790⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6760 u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3878,(R Z7510 u52 52),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4354 u117 117),(R Z7723 u40 40),(R u1 Z42 1)⟩,⟨Z1103,(R (R Z5348 u90 90) u117 117),Z1103,Z1103⟩,⟨(R u57 Z2100 57),(R Z6020 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3201 126),Z6889,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4603 u107 107),(R (R Z7848 u40 40) u52 52),(R u71 Z330 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5460 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u63 Z2404 63),Z6372,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3512,Z7049,Z3512,Z3512⟩⟩,⟨⟨(R Z646 u93 93),Z4985,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u80 Z1635 80),(R Z5592 u100 100),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2638 u52 52),Z6644,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3739,(R Z7253 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z847 65),(R Z5233 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R Z5734 u117 117),Z1879,Z1879⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R Z6800 u68 68),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩,⟨(R Z4074 u100 100),Z7539,(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4402 u93 93),(R (R Z7746 u28 28) u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1126,(R Z5371 u90 90),Z1126,Z1126⟩,⟨Z2194,(R Z6084 u40 40),Z2194,Z2194⟩,⟨Z3318,Z6911,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z392 1),(R Z4659 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,(R Z5499 u117 117),Z1378,Z1378⟩,⟨(R (R (R Z2478 u16 16) u40 40) u64 64),(R Z6444 u52 52),(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R (R Z2478 u16 16) u40 40) u64 64)⟩,⟨Z3570,Z7121,Z3570,Z3570⟩⟩,⟨⟨Z683,Z5007,Z683,Z683⟩,⟨(R u1 Z1666 1),Z5625,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2664,Z6708,Z2664,Z2664⟩,⟨Z3786,(R (R Z7285 u40 40) u52 52),Z3786,Z3786⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5254 u100 100) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1942,(R Z5802 u107 107),Z1942,Z1942⟩,⟨(R u121 Z2957 121),(R Z6825 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4204,(R Z7586 u52 52),Z4204,Z4204⟩⟩⟩,⟨⟨⟨Z247,Z4443,(R Z7767 u28 28),Z247⟩,⟨(R u71 Z1163 71),(R (R Z5404 u90 90) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u12 Z2260 12),Z6172,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3376,Z6965,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z452 12),Z4931,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1459,(R (R Z5527 u93 93) u100 100),Z1459,Z1459⟩,⟨(R u57 Z2512 57),Z6508,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3614,(R Z7164 u40 40),Z3614,Z3614⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5043 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1724,(R Z5661 u100 100),Z1724,Z1724⟩,⟨(R Z2743 u61 61),(R Z6739 u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3833,(R Z7358 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R Z968 u84 84),Z5287,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1969,Z5841,Z1969,Z1969⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R (R Z4260 u90 90) u93 93),(R Z7616 u52 52),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4271 u90 90),(R Z7628 u52 52),(R u1 Z11 1)⟩,⟨(R u20 Z982 20),Z5296,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1976 u110 110),(R Z5864 u117 117),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3034 57),(R Z6857 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z288,(R Z4472 u100 100),(R Z7798 u40 40),Z288⟩,⟨(R u71 Z1172 71),(R (R Z5419 u93 93) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2295,(R Z6196 u28 28),Z2295,Z2295⟩,⟨Z3386,Z6978,Z3386,Z3386⟩⟩,⟨⟨Z493,(R Z4941 u90 90),Z493,Z493⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5537 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6529,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,(R Z7170 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z748 71),(R Z5193 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 Z1755 106),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u62 Z2780 62),(R Z6745 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3861,Z7489,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4308 u90 90),(R Z7694 u28 28),(R u65 Z29 65)⟩,⟨Z1077,(R (R Z5332 u90 90) u93 93),Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R Z5981 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3118 u122 122),(R (R Z6877 u40 40) u68 68),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z4535,(R (R Z7825 u40 40) u52 52),(R u71 Z318 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5443 u100 100),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2345 u110 110),Z6272,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3454,Z7026,Z3454,Z3454⟩⟩,⟨⟨Z599,(R (R Z4967 u93 93) u100 100),Z599,Z599⟩,⟨(R Z1600 u93 93),(R (R Z5568 u93 93) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2605,Z6588,Z2605,Z2605⟩,⟨Z3671,Z7227,Z3671,Z3671⟩⟩,⟨⟨Z811,Z5215,Z811,Z811⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5718 u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z6769 u28 28) u68 68),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z3883,Z7518,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4379 u93 93),(R Z7735 u28 28),(R u65 Z68 65)⟩,⟨Z1112,(R (R Z5356 u90 90) u100 100),Z1112,Z1112⟩,⟨(R u121 Z2126 121),Z6036,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 Z3229 63),Z6894,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4616 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1353,(R Z5476 u107 107),Z1353,Z1353⟩,⟨Z2429,Z6400,Z2429,Z2429⟩,⟨Z3524,Z7082,Z3524,Z3524⟩⟩,⟨⟨Z652,(R (R Z4993 u100 100) u107 107),Z652,Z652⟩,⟨(R u80 Z1642 80),Z5600,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2645,(R Z6673 u40 40),Z2645,Z2645⟩,⟨Z3760,Z7265,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z856 65),Z5240,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z5745,Z1897,Z1897⟩,⟨(R u57 Z2937 57),(R Z6807 u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z4096,(R (R Z7559 u40 40) u52 52),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4408 u93 93) u117 117),(R (R Z7752 u28 28) u52 52),(R u20 Z160 20)⟩,⟨(R u7 Z1135 7),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2210,Z6116,Z2210,Z2210⟩,⟨Z3324,Z6921,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z418 65),(R Z4695 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R Z5513 u93 93),Z1390,Z1390⟩,⟨(R u80 Z2487 80),Z6464,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3589,(R Z7134 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z695,(R Z5023 u107 107),Z695,Z695⟩,⟨(R u65 Z1692 65),(R Z5639 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6720 u68 68),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3805,Z7308,Z3805,Z3805⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5263,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1949,(R (R Z5812 u107 107) u117 117),Z1949,Z1949⟩,⟨(R u121 Z2962 121),(R (R Z6834 u40 40) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4220 u107 107),(R Z7591 u28 28),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4280 u90 90) u107 107),Z7639,(R u1 Z16 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5308 u117 117),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u7 Z1993 7),Z5898,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z6862 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z293,(R Z4484 u100 100),Z7802,Z293⟩,⟨(R u20 Z1193 20),(R Z5424 u93 93),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2310,(R Z6216 u40 40),Z2310,Z2310⟩,⟨Z3427,Z6986,Z3427,Z3427⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4946 u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1546 126),(R (R Z5552 u93 93) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2581 u52 52),(R Z6548 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3645,Z7202,Z3645,Z3645⟩⟩,⟨⟨(R u80 Z788 80),(R Z5197 u90 90),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1761 u100 100),(R Z5682 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6752 u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3866,(R Z7496 u40 40),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4322 u100 100),(R Z7707 u40 40),(R u65 Z33 65)⟩,⟨Z1086,(R (R Z5340 u90 90) u100 100),Z1086,Z1086⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5996 u68 68),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R Z3123 u122 122),(R (R Z6881 u52 52) u68 68),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4590 u107 107),(R Z7830 u52 52),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R Z5448 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2356 62),(R Z6288 u52 52),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3500,Z7041,Z3500,Z3500⟩⟩,⟨⟨Z620,(R Z4973 u93 93),Z620,Z620⟩,⟨(R Z1604 u127 127),(R (R Z5577 u93 93) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2611 u122 122),Z6600,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3716,Z7241,Z3716,Z3716⟩⟩,⟨⟨(R u1 Z825 1),(R Z5224 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1827,(R Z5723 u107 107),Z1827,Z1827⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6793 u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z4056,(R Z7524 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4388 u93 93) u107 107),(R (R Z7739 u28 28) u52 52),(R Z87 u68 68)⟩,⟨Z1116,(R (R Z5361 u90 90) u100 100),Z1116,Z1116⟩,⟨(R u106 Z2171 106),Z6056,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6898,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4628,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),Z5483,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6416,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3531,Z7091,Z3531,Z3531⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4997 u100 100),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u80 Z1649 80),Z5606,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2649,(R (R Z6681 u40 40) u52 52),Z2649,Z2649⟩,⟨Z3764,Z7274,Z3764,Z3764⟩⟩,⟨⟨(R u20 Z875 20),Z5245,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1920 u117 117),(R Z5791 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2945 57),(R Z6811 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4116,Z7567,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4424 u100 100),(R (R Z7759 u28 28) u40 40),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5392 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2247,(R Z6132 u28 28),Z2247,Z2247⟩,⟨Z3335,Z6929,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z427 65),(R Z4716 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1427,(R (R Z5517 u93 93) u117 117),Z1427,Z1427⟩,⟨Z2497,(R Z6476 u40 40),Z2497,Z2497⟩,⟨Z3595,(R Z7153 u40 40),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z719 7),Z5029,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R Z5648 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2722,(R Z6727 u68 68),Z2722,Z2722⟩,⟨Z3823,(R Z7322 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z943,(R Z5278 u107 107),Z943,Z943⟩,⟨Z1954,Z5821,Z1954,Z1954⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6839 u28 28) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z4235,(R (R Z7595 u28 28) u52 52),Z4235,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4288 u90 90),(R Z7648 u28 28),(R u65 Z20 65)⟩,⟨Z1046,(R Z5319 u90 90),Z1046,Z1046⟩,⟨(R u71 Z2007 71),Z5942,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6867 u52 52) u68 68),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z297,(R Z4495 u100 100),Z7812,Z297⟩,⟨(R u20 Z1199 20),(R Z5431 u100 100),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2319 u61 61),Z6244,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3437,(R Z6998 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u12 Z548 12),Z4953,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u63 Z1557 63),(R (R Z5557 u93 93) u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2586 u52 52),(R Z6560 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3654,Z7211,Z3654,Z3654⟩⟩,⟨⟨(R u80 Z800 80),(R Z5202 u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1779,(R Z5688 u100 100),Z1779,Z1779⟩,⟨(R u126 Z2815 126),(R Z6756 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3875,Z7503,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4340,Z7714,(R u1 Z38 1)⟩,⟨(R Z1100 u30 30),(R Z5345 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z6012 u40 40) u68 68),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u126 Z3195 126),Z6885,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4596 u107 107),(R Z7843 u40 40),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R Z5455 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2368 62),Z6360,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3508,Z7046,Z3508,Z3508⟩⟩,⟨⟨Z626,(R Z4979 u100 100),Z626,Z626⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5589 u100 100) u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2632,Z6628,Z2632,Z2632⟩,⟨Z3735,(R Z7248 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z840 65),(R Z5229 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5728 u117 117),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6797 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4067 u93 93),(R (R Z7529 u28 28) u52 52),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4396 u93 93),(R (R Z7743 u28 28) u40 40),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1123,(R Z5367 u90 90),Z1123,Z1123⟩,⟨(R (R u106 Z2186 106) u122 122),Z6072,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u126 Z3303 126),Z6905,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4643,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,Z5489,Z1373,Z1373⟩,⟨Z2454,(R Z6432 u40 40),Z2454,Z2454⟩,⟨Z3566,(R Z7102 u40 40),Z3566,Z3566⟩⟩,⟨⟨(R u80 Z679 80),Z5004,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1654,(R Z5620 u107 107),Z1654,Z1654⟩,⟨Z2660,Z6692,Z2660,Z2660⟩,⟨Z3780,Z7279,Z3780,Z3780⟩⟩,⟨⟨Z884,(R Z5251 u100 100),Z884,Z884⟩,⟨Z1924,(R Z5797 u107 107),Z1924,Z1924⟩,⟨(R u121 Z2954 121),(R (R Z6816 u52 52) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4199 u93 93),Z7582,(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4436 u107 107),(R Z7763 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5398 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u12 Z2251 12),(R Z6152 u40 40),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3372,Z6955,Z3372,Z3372⟩⟩,⟨⟨Z436,(R Z4928 u107 107),Z436,Z436⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5524 u93 93) u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2501 u110 110),(R Z6496 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3610,Z7159,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z725 7),Z5034,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,(R Z5657 u100 100),Z1706,Z1706⟩,⟨Z2738,(R Z6736 u68 68),Z2738,Z2738⟩,⟨Z3829,(R Z7354 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R Z964 u84 84),(R Z5283 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1962,Z5830,Z1962,Z1962⟩,⟨(R u57 Z3020 57),(R (R (R Z6843 u28 28) u40 40) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4248,Z7609,Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4298 u90 90) u117 117),(R Z7688 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5323 u90 90) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2016 71),(R Z5964 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3114,(R (R Z6872 u52 52) u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z306 7),(R Z4518 u107 107),Z7819,(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),Z5436,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2336,(R Z6256 u28 28),Z2336,Z2336⟩,⟨Z3446,Z7018,Z3446,Z3446⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),Z4958,(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨(R u63 Z1569 63),(R (R Z5562 u93 93) u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2596,Z6572,Z2596,Z2596⟩,⟨Z3665,Z7220,Z3665,Z3665⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5210 u100 100),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1791,(R Z5696 u100 100),Z1791,Z1791⟩,⟨Z2825,(R Z6761 u68 68),Z2825,Z2825⟩,⟨Z3879,(R Z7512 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4356 u117 117),(R Z7724 u40 40),(R u1 Z43 1)⟩,⟨Z1105,(R Z5350 u90 90),Z1105,Z1105⟩,⟨(R u57 Z2102 57),(R (R Z6024 u52 52) u68 68),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3203 126),Z6890,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4604 u107 107),(R Z7849 u52 52),(R u71 Z331 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5462,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u63 Z2407 63),Z6376,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3515,Z7050,Z3515,Z3515⟩⟩,⟨⟨Z647,Z4986,Z647,Z647⟩,⟨Z1637,(R Z5593 u100 100),Z1637,Z1637⟩,⟨Z2640,Z6652,Z2640,Z2640⟩,⟨Z3741,(R Z7254 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z849 65),(R Z5235 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,Z5736,Z1888,Z1888⟩,⟨(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R (R Z6801 u40 40) u68 68),(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64)⟩,⟨(R Z4076 u100 100),Z7542,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4403 u93 93),(R Z7747 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1127,(R (R Z5382 u90 90) u107 107),Z1127,Z1127⟩,⟨Z2196,Z6092,Z2196,Z2196⟩,⟨Z3319,(R Z6912 u40 40),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),(R Z4660 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,(R Z5504 u117 117),Z1384,Z1384⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),Z6448,(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,⟨Z3572,(R Z7123 u40 40),Z3572,Z3572⟩⟩,⟨⟨Z684,(R Z5008 u117 117),Z684,Z684⟩,⟨(R u1 Z1672 1),Z5626,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,(R Z6712 u52 52),Z2665,Z2665⟩,⟨Z3787,Z7287,Z3787,Z3787⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5256 u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1945 u40 40),(R (R Z5803 u107 107) u117 117),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z2958 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4206 u100 100),Z7587,(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩⟩,⟨⟨⟨Z267,Z4451,(R (R Z7768 u28 28) u52 52),Z267⟩,⟨(R u71 Z1165 71),(R Z5406 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u12 Z2261 12),Z6180,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3378,(R Z6972 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z454 12),(R Z4933 u117 117),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1461,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1461,Z1461⟩,⟨(R u57 Z2515 57),Z6512,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3615,(R (R Z7165 u40 40) u52 52),Z3615,Z3615⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5045,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1735,(R (R Z5672 u100 100) u107 107),Z1735,Z1735⟩,⟨(R Z2744 u61 61),(R Z6740 u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3854,(R Z7359 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z969,(R Z5288 u117 117),Z969,Z969⟩,⟨(R Z1971 u110 110),Z5845,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z6847 u28 28) u68 68),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R Z4263 u90 90),(R Z7623 u40 40),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4272 u90 90),(R Z7632 u52 52),(R u1 Z12 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5299 u117 117),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1977,(R Z5874 u68 68),Z1977,Z1977⟩,⟨(R u121 Z3046 121),(R (R Z6858 u40 40) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z290,(R (R Z4478 u100 100) u107 107),Z7799,Z290⟩,⟨(R u71 Z1174 71),(R Z5420 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2297,Z6200,Z2297,Z2297⟩,⟨Z3388,Z6979,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4943 u90 90) u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5538 u93 93) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z6532,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,Z7171,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5194 u90 90) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u106 Z1756 106),(R (R Z5678 u100 100) u107 107),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u62 Z2781 62),(R Z6748 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3862,(R Z7491 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4315 u93 93),(R (R Z7695 u28 28) u52 52),(R u65 Z30 65)⟩,⟨Z1079,(R (R Z5333 u90 90) u93 93),Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R Z5984 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3119 u122 122),(R Z6878 u68 68),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4539 u117 117),(R Z7826 u40 40),(R u71 Z319 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5445 u100 100) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2346 u110 110),(R Z6276 u40 40),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3455,Z7037,Z3455,Z3455⟩⟩,⟨⟨Z606,(R Z4968 u93 93),Z606,Z606⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5570 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2607 u122 122),Z6589,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3672,(R Z7228 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u1 Z814 1),Z5216,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),(R Z5719 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2836 63),(R (R Z6774 u40 40) u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3884,(R Z7520 u52 52),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4380 u93 93),(R (R Z7736 u28 28) u40 40),(R u65 Z69 65)⟩,⟨Z1113,(R (R Z5357 u90 90) u100 100),Z1113,Z1113⟩,⟨(R u121 Z2128 121),Z6040,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z3230 63),Z6895,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z337 7),Z4623,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R (R Z5477 u107 107) u117 117),Z1358,Z1358⟩,⟨Z2431,Z6404,Z2431,Z2431⟩,⟨Z3527,Z7084,Z3527,Z3527⟩⟩,⟨⟨Z657,(R Z4994 u100 100),Z657,Z657⟩,⟨Z1643,Z5602,Z1643,Z1643⟩,⟨Z2646,(R Z6676 u40 40),Z2646,Z2646⟩,⟨Z3761,(R Z7267 u40 40),Z3761,Z3761⟩⟩,⟨⟨Z859,Z5241,Z859,Z859⟩,⟨Z1899,(R Z5748 u117 117),Z1899,Z1899⟩,⟨(R u57 Z2939 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4103,Z7561,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4415 u93 93),(R Z7753 u28 28),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u7 Z1137 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2212,Z6120,Z2212,Z2212⟩,⟨Z3325,(R Z6922 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z421 65),Z4703,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,(R Z5514 u93 93),Z1391,Z1391⟩,⟨Z2488,Z6468,Z2488,Z2488⟩,⟨Z3591,(R (R Z7135 u28 28) u52 52),Z3591,Z3591⟩⟩,⟨⟨(R Z703 u110 110),(R Z5024 u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1694 65),Z5641,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6723 u68 68),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3806,Z7309,Z3806,Z3806⟩⟩,⟨⟨Z917,(R Z5264 u117 117),Z917,Z917⟩,⟨(R Z1950 u40 40),Z5817,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u121 Z2963 121),(R Z6835 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4223,(R (R Z7592 u28 28) u40 40),Z4223,Z4223⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4283 u90 90),(R Z7641 u52 52),(R u1 Z17 1)⟩,⟨Z1023,(R (R Z5315 u90 90) u100 100),Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z5906,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6864 u40 40) u68 68),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z294,(R Z4486 u100 100),(R Z7808 u40 40),Z294⟩,⟨(R u20 Z1194 20),(R Z5426 u93 93),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2313,Z6224,Z2313,Z2313⟩,⟨Z3428,Z6988,Z3428,Z3428⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4947 u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5553 u93 93) u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2582 u52 52),(R (R Z6549 u28 28) u40 40),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3647,Z7203,Z3647,Z3647⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5199 u90 90) u107 107),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1765,(R (R Z5683 u100 100) u117 117),Z1765,Z1765⟩,⟨(R u62 Z2789 62),(R Z6753 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3868,Z7497,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4324 u100 100),Z7708,(R u65 Z34 65)⟩,⟨Z1088,(R Z5341 u90 90),Z1088,Z1088⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6000 u68 68),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6882 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4592 u107 107),(R Z7832 u52 52),(R u71 Z324 71)⟩,⟨(R u57 Z1244 57),(R Z5449 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 Z2358 62),Z6292,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3501,Z7042,Z3501,Z3501⟩⟩,⟨⟨Z621,(R Z4974 u93 93),Z621,Z621⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5579 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2612 u122 122),(R Z6612 u40 40),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3719,(R Z7243 u40 40),Z3719,Z3719⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5226 u93 93) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1833,Z5725,Z1833,Z1833⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6794 u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R Z4059 u90 90),(R (R Z7526 u28 28) u40 40),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨Z88,(R Z4390 u93 93),(R Z7740 u28 28),Z88⟩,⟨Z1118,(R (R Z5364 u90 90) u107 107),Z1118,Z1118⟩,⟨(R u106 Z2177 106),Z6060,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6899 u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4631,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),(R Z5484 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2451 u127 127),Z6420,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3534,Z7096,Z3534,Z3534⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4998 u100 100) u117 117),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1650,(R Z5617 u107 107),Z1650,Z1650⟩,⟨Z2651,(R (R Z6684 u40 40) u52 52),Z2651,Z2651⟩,⟨Z3775,Z7275,Z3775,Z3775⟩⟩,⟨⟨(R u20 Z877 20),(R Z5247 u100 100),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1921 u117 117),(R (R Z5792 u107 107) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2946 57),(R (R Z6813 u40 40) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4191 u90 90),(R Z7568 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4427,(R (R Z7760 u28 28) u40 40),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5393 u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2248,Z6136,Z2248,Z2248⟩,⟨Z3337,Z6931,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z428 65),(R Z4921 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5519 u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u80 Z2498 80),Z6484,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3596,Z7154,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z720 7),Z5030,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R (R Z5654 u100 100) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2729,(R Z6731 u68 68),Z2729,Z2729⟩,⟨Z3826,(R Z7333 u28 28),Z3826,Z3826⟩⟩,⟨⟨Z956,(R Z5279 u107 107),Z956,Z956⟩,⟨Z1956,(R Z5824 u117 117),Z1956,Z1956⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6840 u28 28) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z4236,(R Z7596 u28 28),Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4291 u90 90),(R Z7649 u28 28),(R u65 Z21 65)⟩,⟨Z1047,(R Z5320 u90 90),Z1047,Z1047⟩,⟨(R u71 Z2010 71),Z5950,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3105,(R Z6868 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z298,(R (R Z4498 u100 100) u117 117),(R Z7813 u52 52),Z298⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5432,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2320 u61 61),Z6245,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3441,(R Z7000 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u12 Z550 12),(R Z4954 u100 100),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u63 Z1560 63),(R Z5559 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2589,(R (R Z6564 u28 28) u52 52),Z2589,Z2589⟩,⟨Z3656,Z7212,Z3656,Z3656⟩⟩,⟨⟨(R u80 Z804 80),(R Z5203 u90 90),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1787,(R (R Z5689 u100 100) u117 117),Z1787,Z1787⟩,⟨(R u126 Z2816 126),(R Z6757 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3876,Z7506,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4344,Z7715,(R u1 Z39 1)⟩,⟨(R Z1101 u30 30),(R Z5346 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,(R Z6016 u68 68),Z2083,Z2083⟩,⟨(R u126 Z3197 126),Z6887,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4599 u107 107),(R (R Z7844 u40 40) u52 52),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),Z5456,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,(R Z6364 u28 28),Z2401,Z2401⟩,⟨Z3509,Z7047,Z3509,Z3509⟩⟩,⟨⟨Z629,(R Z4982 u107 107),Z629,Z629⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5590 u100 100),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z6632,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3737,(R Z7250 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z843 65),(R Z5230 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z5730,Z1871,Z1871⟩,⟨(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R Z6798 u68 68),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64)⟩,⟨(R Z4068 u93 93),(R Z7530 u28 28),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4399 u93 93),(R Z7744 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1124,(R Z5368 u90 90),Z1124,Z1124⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6076,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u126 Z3306 126),Z6906,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z387,Z4644,Z387,Z387⟩,⟨Z1375,(R Z5490 u117 117),Z1375,Z1375⟩,⟨(R (R Z2475 u40 40) u64 64),Z6436,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3568,Z7103,Z3568,Z3568⟩⟩,⟨⟨(R u80 Z680 80),Z5005,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1659,(R (R Z5621 u107 107) u117 117),Z1659,Z1659⟩,⟨Z2661,Z6700,Z2661,Z2661⟩,⟨Z3783,(R Z7283 u40 40),Z3783,Z3783⟩⟩,⟨⟨Z897,(R Z5252 u100 100),Z897,Z897⟩,⟨Z1929,(R (R Z5798 u107 107) u117 117),Z1929,Z1929⟩,⟨(R u121 Z2955 121),(R Z6818 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4200 u93 93),(R Z7583 u40 40),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4439,(R (R Z7764 u28 28) u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5399 u90 90) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u12 Z2252 12),Z6160,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3373,(R Z6957 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z440,Z4929,Z440,Z440⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5525 u93 93) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2507,Z6500,Z2507,Z2507⟩,⟨Z3611,(R Z7161 u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5038 u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1712,(R Z5658 u100 100),Z1712,Z1712⟩,⟨(R Z2740 u61 61),(R Z6737 u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3830,(R Z7356 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R Z966 u84 84),Z5285,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1963,(R Z5833 u117 117),Z1963,Z1963⟩,⟨(R u57 Z3021 57),(R (R Z6844 u28 28) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4256 u90 90),(R Z7613 u40 40),(R Z4256 u90 90),(R Z4256 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4299 u90 90) u117 117),(R Z7690 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5325 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),(R Z5968 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3115,(R (R Z6874 u40 40) u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z308 7),Z4523,(R Z7821 u52 52),(R u7 Z308 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5438,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2339,Z6260,Z2339,Z2339⟩,⟨Z3447,(R Z7022 u40 40),Z3447,Z3447⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4959,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1574,(R Z5564 u93 93),Z1574,Z1574⟩,⟨Z2598,Z6576,Z2598,Z2598⟩,⟨Z3666,(R Z7222 u40 40),Z3666,Z3666⟩⟩,⟨⟨(R u80 Z808 80),Z5211,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5698 u100 100) u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u56 Z2826 56),(R (R Z6762 u52 52) u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3880,Z7513,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4371 u93 93),(R (R Z7725 u40 40) u52 52),(R u1 Z44 1)⟩,⟨Z1106,(R (R Z5352 u90 90) u100 100),Z1106,Z1106⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6028 u68 68),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 Z3208 126),(R Z6891 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4607 u107 107) u117 117),(R Z7851 u52 52),(R u71 Z332 71)⟩,⟨(R Z1312 u28 28),(R Z5473 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u63 Z2413 63),Z6380,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3519,Z7052,Z3519,Z3519⟩⟩,⟨⟨(R Z649 u93 93),(R Z4987 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u80 Z1638 80),(R (R Z5594 u100 100) u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2642,(R Z6656 u40 40),Z2642,Z2642⟩,⟨Z3756,(R (R Z7255 u28 28) u52 52),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z851 65),Z5236,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R Z5739 u117 117),Z1893,Z1893⟩,⟨(R u57 Z2933 57),(R Z6802 u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R Z4088 u107 107),(R Z7547 u40 40),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z4404 u93 93),(R (R Z7749 u28 28) u40 40),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1128,(R (R Z5383 u90 90) u107 107),Z1128,Z1128⟩,⟨Z2198,Z6100,Z2198,Z2198⟩,⟨Z3320,Z6918,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z404 1),Z4666,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1385,(R (R Z5509 u93 93) u100 100),Z1385,Z1385⟩,⟨(R (R (R Z2480 u16 16) u40 40) u64 64),Z6452,(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R (R Z2480 u16 16) u40 40) u64 64)⟩,⟨Z3574,Z7124,Z3574,Z3574⟩⟩,⟨⟨(R u80 Z689 80),Z5010,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1677 1),Z5627,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2694,(R Z6713 u68 68),Z2694,Z2694⟩,⟨Z3789,Z7289,Z3789,Z3789⟩⟩,⟨⟨(R Z913 u84 84),Z5260,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1946 u40 40),(R Z5805 u107 107),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u121 Z2959 121),(R Z6830 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4208 u100 100),(R Z7588 u28 28),(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩⟩,⟨⟨⟨Z268,(R Z4455 u117 117),Z7772,Z268⟩,⟨(R u71 Z1167 71),(R (R Z5408 u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u12 Z2262 12),Z6184,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3382,Z6973,Z3382,Z3382⟩⟩,⟨⟨(R u106 Z473 106),Z4935,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1464,(R (R Z5530 u93 93) u100 100),Z1464,Z1464⟩,⟨(R u57 Z2518 57),(R Z6516 u40 40),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,Z7167,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z742 71),(R Z5047 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1743 106),(R (R Z5673 u100 100) u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2772,(R Z6741 u68 68),Z2772,Z2772⟩,⟨Z3858,(R Z7381 u52 52),Z3858,Z3858⟩⟩,⟨⟨(R u20 Z971 20),Z5290,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1972 u110 110),(R Z5848 u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6851 u40 40) u68 68),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R (R Z4266 u90 90) u100 100),(R Z7624 u40 40),(R (R Z4266 u90 90) u100 100),(R (R Z4266 u90 90) u100 100)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35735 ok35735)
