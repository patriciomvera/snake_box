import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s19228 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138002668585002) (lf 155653) (lf 155653)) (lf 11437512780695877238806) (lf 1859795) (lf 11543150636)) (node (node (lf 6346382602072256233604) (lf 891787497707847688) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 15302492354) (lf 3244301) (lf 864793388674187322)) (node (node (lf 87421711769747) (lf 130853695766550) (lf 87421711769747) (lf 87421711769747)) (lf 16040714439) (lf 3539285) (lf 14630600794)) (node (lf 100617059360931) (lf 9003074085041039229092) (lf 9060679776) (lf 16844668950))) (node (node (node (lf 1335443) (lf 138001998348358) (lf 1335443) (lf 1335443)) (lf 9224227824150620029082) (lf 206716307161204) (lf 11543593004)) (node (node (lf 1433735) (lf 891787497708011528) (lf 1433735) (lf 1433735)) (lf 58829174317131) (lf 3244315) (lf 125356808634426)) (node (node (lf 990895282651873428) (lf 108856349114400) (lf 990895282651873428) (lf 990895282651873428)) (lf 5704933443) (lf 3285391) (lf 134699301388296)) (node (lf 24741897609229) (lf 61030211084331) (lf 819740900531290140) (lf 138000521707546))) (node (node (node (lf 1155205) (lf 1130525565549002822) (lf 1155205) (lf 1155205)) (lf 1432179320012849198) (lf 2105565) (lf 8053751860)) (node (node (lf 14027202705) (lf 891809492638416908) (lf 14027202705) (lf 14027202705)) (lf 1495254455284244554) (lf 3424565) (lf 119853881704520)) (node (node (lf 2885984291) (lf 936849888569327652) (lf 2885984291) (lf 2885984291)) (lf 50033349713947) (lf 3375485) (lf 1130534357481406472)) (node (lf 12819243183) (lf 15906480301) (lf 119857237147676) (lf 138001997414432))) (node (node (node (lf 79174032212100) (lf 630578716099051528) (lf 79174032212100) (lf 79174032212100)) (lf 141300197744817) (lf 3285391) (lf 8043618185729653817398)) (node (node (lf 152835740327942) (lf 891809493175287828) (lf 152835740327942) (lf 152835740327942)) (lf 6376005711) (lf 3522881) (lf 119853881704532)) (node (node (lf 125905692565667) (lf 936857585956028486) (lf 125905692565667) (lf 125905692565667)) (lf 122610177917086) (lf 837769595577647158) (lf 1130534357749841932)) (node (lf 12282388643) (lf 974899) (lf 12482723880) (lf 137999849701414)))) (node (node (node (node (lf 286731) (lf 16845832368) (lf 286731) (lf 286731)) (lf 1107989974287311026) (lf 2007157) (lf 918828887621337132)) (node (node (lf 385041) (lf 7305604282303086018568) (lf 385041) (lf 385041)) (lf 15302492292) (lf 3211535) (lf 918836586618650682)) (node (node (lf 6862900449933387776138) (lf 127556636950550) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 53331750412361) (lf 3277151) (lf 126459138850916)) (node (lf 1035923583015338118) (lf 128108608643271) (lf 868363) (lf 134703462531094))) (node (node (node (lf 1089541) (lf 138003608961118) (lf 1089541) (lf 1089541)) (lf 12685107373) (lf 1007723) (lf 100061195714612)) (node (node (lf 1695919) (lf 936849886690279432) (lf 1695919) (lf 1695919)) (lf 58829979639883) (lf 3244321) (lf 12483231802)) (node (node (lf 12819095707) (lf 108863999754272) (lf 12819095707) (lf 12819095707)) (lf 14698569923) (lf 3359091) (lf 1130493675550572552)) (node (lf 1062952877965025444) (lf 893035) (lf 837755298235498524) (lf 1130512368456482842))) (node (node (node (lf 1105927) (lf 1130517869235929162) (lf 1105927) (lf 1105927)) (lf 7084410014100092207262) (lf 1941725) (lf 119853881704500)) (node (node (lf 1812127763) (lf 7674737324360576057356) (lf 1812127763) (lf 1812127763)) (lf 114912724082829) (lf 3359031) (lf 112157300260940)) (node (node (lf 6644129827) (lf 891809494383247398) (lf 6644129827) (lf 6644129827)) (lf 9224371956933029609626) (lf 3473789) (lf 137998104789004)) (node (lf 16040583343) (lf 61030076833871) (lf 1026906484061798428) (lf 138004682096672))) (node (node (node (lf 614411) (lf 792710509358055432) (lf 614411) (lf 614411)) (lf 1153027620231151792) (lf 3449251) (lf 864791189650931766)) (node (node (lf 1515669) (lf 7305766418486741418004) (lf 1515669) (lf 1515669)) (lf 7449731147) (lf 3227975) (lf 125351439925332)) (node (node (lf 125355399856260) (lf 936857586492899398) (lf 125355399856260) (lf 125355399856260)) (lf 193520556703776) (lf 918836587893719098) (lf 1130494775867523092)) (node (lf 837769598262853778) (lf 811091) (lf 7114227752) (lf 1103490771497566246)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138002669371472) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12953526455) (lf 958517) (lf 94566053740588)) (node (node (lf 1187975) (lf 891787497707929608) (lf 1187975) (lf 1187975)) (lf 12027736546106405347334) (lf 3326223) (lf 12482936890)) (node (node (lf 8043618172539877081226) (lf 891809493577941018) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 6510223437) (lf 3490145) (lf 15435907174)) (node (lf 58827026571307) (lf 128108608413863) (lf 10469310492) (lf 138003608223766))) (node (node (node (lf 1409392645) (lf 1130514569895690302) (lf 1409392645) (lf 1409392645)) (lf 12684992669) (lf 2056379) (lf 12214255668)) (node (node (lf 2214731789) (lf 7674512144379207122956) (lf 2214731789) (lf 2214731789)) (lf 99740291233317385855918090) (lf 3309863) (lf 125357211287616)) (node (node (lf 35736342732817) (lf 127556636950560) (lf 35736342732817) (lf 35736342732817)) (lf 186924762046484) (lf 3408249) (lf 138001058430984)) (node (lf 1433647) (lf 893029) (lf 105563585773596) (lf 1130534358689366042))) (node (node (node (lf 581639) (lf 1130525566220091472) (lf 581639) (lf 581639)) (lf 864796144030826654) (lf 2105536) (lf 786484)) (node (node (lf 1220629) (lf 936830091722407956) (lf 1220629) (lf 1220629)) (lf 14832771277) (lf 3440955) (lf 119860458373196)) (node (node (lf 15235080355) (lf 936849888703545382) (lf 15235080355) (lf 15235080355)) (lf 14832853149) (lf 9060483083) (lf 138001058463756)) (node (lf 97318457409680) (lf 16040706222) (lf 10469851164) (lf 134702523777060))) (node (node (node (lf 1155085) (lf 6124985639985762959368) (lf 1155085) (lf 1155085)) (lf 1630403) (lf 3383707) (lf 981884781439172662)) (node (node (lf 32437539397651) (lf 1044949472692011028) (lf 32437539397651) (lf 32437539397651)) (lf 14027448523) (lf 3195211) (lf 983124)) (node (node (lf 30239724216359) (lf 7674737351848366751806) (lf 30239724216359) (lf 30239724216359)) (lf 15369789635) (lf 12483354682) (lf 1130512368053829652)) (node (lf 1387172460461588500) (lf 2007267) (lf 14630469672) (lf 1130525563401519142)))) (node (node (node (node (lf 1597573) (lf 16846225584) (lf 1597573) (lf 1597573)) (lf 11585104751532957909018) (lf 2023655) (lf 119858310889516)) (node (node (lf 1302667) (lf 1071931485487104008) (lf 1302667) (lf 1302667)) (lf 44535120453641) (lf 3277079) (lf 119859250413626)) (node (node (lf 15944730714125) (lf 891802890870751264) (lf 15944730714125) (lf 15944730714125)) (lf 114912791199888) (lf 3457381) (lf 137999850315814)) (node (lf 90068884478223274941366282) (lf 9076870067985174806694) (lf 85769960456220) (lf 137999044313114))) (node (node (node (lf 11074084997) (lf 138004280098878) (lf 11074084997) (lf 11074084997)) (lf 34638576148527) (lf 2056429) (lf 112157300195380)) (node (node (lf 9731940489) (lf 891789696731185164) (lf 9731940489) (lf 9731940489)) (lf 981896882577490058) (lf 3260715) (lf 112158239719496)) (node (node (lf 1297089471455658000) (lf 891809494249029668) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 135254830104774) (lf 3506553) (lf 1130517864806744072)) (node (lf 4228243495) (lf 7315693613) (lf 918820093944234012) (lf 16845766688))) (node (node (node (lf 1122313) (lf 1130534363252768862) (lf 1122313) (lf 1122313)) (lf 175926223028256) (lf 3219847) (lf 8053932084)) (node (node (lf 85771907383428) (lf 7305649324896429572116) (lf 85771907383428) (lf 85771907383428)) (lf 8707854109071898132620) (lf 3350935) (lf 1035940071595622476)) (node (node (lf 29140078370853) (lf 1044949473899970598) (lf 29140078370853) (lf 29140078370853)) (lf 192420978090062) (lf 112159246352424) (lf 1130514566540247052)) (node (lf 3691421747) (lf 24696946768) (lf 8053489704) (lf 1130514568150859812))) (node (node (node (lf 81000833945388945089052676) (lf 7453151213295266594824) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 13624729795) (lf 3260681) (lf 126456051843126)) (node (node (lf 10404224881745549475850) (lf 936838887815544854) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 13893198023) (lf 3391829) (lf 125358956118106)) (node (lf 88859811084653856798556166) (lf 13134604257418382426148) (lf 981896878281670732) (lf 137999044263958)) (node (lf 65425170161703) (lf 2023603) (lf 983080) (lf 16845832234))))) (node (node (node (node (node (lf 286725) (lf 138003608223786) (lf 286725) (lf 286725)) (lf 105015777091751) (lf 1859763) (lf 100067101294636)) (node (node (lf 7526974222789667537028) (lf 936823494652641288) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 13691797636) (lf 3260685) (lf 864793390150582330)) (node (node (lf 102815008792731) (lf 108863999754262) (lf 102815008792731) (lf 102815008792731)) (lf 16040845519) (lf 3440987) (lf 14630715482)) (node (lf 127005875298467) (lf 1892455) (lf 1106016) (lf 16845766678))) (node (node (node (lf 1597587) (lf 138002266783818) (lf 1597587) (lf 1597587)) (lf 1126004373065261210) (lf 206716307161204) (lf 11543707692)) (node (node (lf 1695879) (lf 936845488643768328) (lf 1695879) (lf 1695879)) (lf 50032947060803) (lf 3277083) (lf 1035930175990972474)) (node (node (lf 990895282651873420) (lf 108863462883360) (lf 990895282651873420) (lf 990895282651873420)) (lf 5704933395) (lf 3457393) (lf 137997836271624)) (node (lf 97318390243469) (lf 61030076801067) (lf 819740901202378780) (lf 138001058578458))) (node (node (node (lf 11074183301) (lf 134705745281094) (lf 11074183301) (lf 11074183301)) (lf 106115691405495) (lf 2105533) (lf 688180)) (node (node (lf 1204243) (lf 936845488912203788) (lf 1204243) (lf 1204243)) (lf 12249124497688531386380) (lf 3473717) (lf 8053850184)) (node (node (lf 2886000675) (lf 7305766427282834440228) (lf 2886000675) (lf 2886000675)) (lf 12765696388194831515674) (lf 3391869) (lf 1130484879725854732)) (node (lf 16040468655) (lf 1957999) (lf 85769021292572) (lf 138002265882656))) (node (node (node (lf 106507) (lf 5682227753418909384712) (lf 106507) (lf 106507)) (lf 106115557171377) (lf 3293443) (lf 8486340043499488362550)) (node (node (lf 1252030384766599174) (lf 936845489449074708) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 7449747535) (lf 3547567) (lf 14630469716)) (node (node (lf 125905692565637) (lf 127556637818950) (lf 125905692565637) (lf 125905692565637)) (lf 53332689952801) (lf 918834388870463542) (lf 137998641578004)) (node (lf 12282388627) (lf 1007715) (lf 105560230330408) (lf 138000521805862)))) (node (node (node (node (lf 286739) (lf 138001461411902) (lf 286739) (lf 286739)) (lf 1107986675685277862) (lf 991349) (lf 918828889097732140)) (node (node (lf 647215) (lf 738665108095631368) (lf 647215) (lf 647215)) (lf 1630279) (lf 3244303) (lf 102261024522298)) (node (node (lf 8043492070650799079562) (lf 936859778536783894) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 5436465225) (lf 3318163) (lf 125352379498596)) (node (lf 1035927981531652230) (lf 131407277777095) (lf 1138794) (lf 138001997414422))) (node (node (node (lf 872488965) (lf 16443572408) (lf 872488965) (lf 872488965)) (lf 12685107357) (lf 1007707) (lf 981884780365135924)) (node (node (lf 7600842271574581133446) (lf 7674737322161552801800) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 58829979607107) (lf 3277089) (lf 105560230494272)) (node (node (lf 14966579355) (lf 114361557975072) (lf 14966579355) (lf 14966579355)) (lf 14698569875) (lf 3391859) (lf 1130494775062216712)) (node (lf 1062952877965025420) (lf 7315742821) (lf 837755299711893532) (lf 1130514567479771162))) (node (node (node (lf 73735) (lf 1130525565817438282) (lf 73735) (lf 73735)) (lf 864796144299327662) (lf 1941693) (lf 119854821228596)) (node (node (lf 10403094675) (lf 1044943974596919308) (lf 10403094675) (lf 10403094675)) (lf 14832738507) (lf 3522871) (lf 112158239785036)) (node (node (lf 11208532131) (lf 936845490657034278) (lf 11208532131) (lf 11208532131)) (lf 9224362949183415074970) (lf 3506557) (lf 1130494775330652172)) (node (lf 106114751766673) (lf 13503516619794991923246) (lf 125354795368476) (lf 1130494776941264932))) (node (node (node (lf 1155211) (lf 7305541231908302716936) (lf 1155211) (lf 1155211)) (lf 1153027620096901296) (lf 3482023) (lf 918834386655871030)) (node (node (lf 1515657) (lf 7453376399873705295892) (lf 1515657) (lf 1515657)) (lf 6375989319) (lf 3260743) (lf 15301640276)) (node (node (lf 125355869642884) (lf 127556637884486) (lf 125355869642884) (lf 125355869642884)) (lf 7181475939) (lf 981886982408585274) (lf 137998641741844)) (node (lf 1387172460461703204) (lf 679987) (lf 8053751848) (lf 1130512369261789222)))) (node (node (node (node (lf 1106053) (lf 138003608895582) (lf 1106053) (lf 1106053)) (lf 12886417590) (lf 2007269) (lf 11543412780)) (node (node (lf 1302673) (lf 909801896485847048) (lf 1302673) (lf 1302673)) (lf 12027736546106338197510) (lf 3162391) (lf 8486484160886587736122)) (node (node (lf 1286173) (lf 891813891624452122) (lf 1286173) (lf 1286173)) (lf 6510223433) (lf 3514795) (lf 15436021862)) (node (lf 58827831877675) (lf 131407143297191) (lf 8043555121041219354652) (lf 16443572246))) (node (node (node (lf 2483200005) (lf 1130517868430622782) (lf 2483200005) (lf 2483200005)) (lf 1564735) (lf 1007725) (lf 12482723892)) (node (node (lf 2214731785) (lf 891789696731103244) (lf 2214731785) (lf 2214731785)) (lf 99740291233317385788735498) (lf 3457321) (lf 12885770304)) (node (node (lf 53330676293661) (lf 936859778536783904) (lf 53330676293661) (lf 53330676293661)) (lf 1827027) (lf 3424633) (lf 1130507969201946632)) (node (lf 3154468903) (lf 893005) (lf 85769960620060) (lf 137999715434528))) (node (node (node (lf 1122439) (lf 134705745363024) (lf 1122439) (lf 1122439)) (lf 860289795624386718) (lf 3162371) (lf 125351439925300)) (node (node (lf 46732801122323) (lf 7674539170375017906196) (lf 46732801122323) (lf 46732801122323)) (lf 14027432077) (lf 3244351) (lf 112158239883340)) (node (node (lf 1017911383462019235) (lf 127555698212902) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 14832738461) (lf 981870490002604060) (lf 1130507969470382092)) (node (lf 105564995960976) (lf 131407076245678) (lf 10469965852) (lf 138001058660388))) (node (node (node (lf 24740152582149) (lf 792714907404632072) (lf 24740152582149) (lf 24740152582149)) (lf 1663171) (lf 3178761) (lf 119858981978166)) (node (node (lf 50029725442067) (lf 936833390257324054) (lf 50029725442067) (lf 50029725442067)) (lf 14027448519) (lf 3260747) (lf 119853881753690)) (node (node (lf 56628540153895) (lf 1044943977952362558) (lf 56628540153895) (lf 56628540153895)) (lf 15369789603) (lf 12483387450) (lf 1130514567077117972)) (node (lf 1499191) (lf 2007219) (lf 125352379449384) (lf 134705745018918)))) (node (node (node (node (lf 1204359) (lf 138004682637422) (lf 1204359) (lf 1204359)) (lf 11585104749883086422042) (lf 16577781943) (lf 1026915281094344748)) (node (node (lf 1433739) (lf 792724803009429512) (lf 1433739) (lf 1433739)) (lf 180325276262408) (lf 3293463) (lf 102262635233338)) (node (node (lf 18143888187405) (lf 936838887815544864) (lf 18143888187405) (lf 18143888187405)) (lf 14027440272) (lf 3506533) (lf 138002266234954)) (node (lf 90068884532267570048622602) (lf 15638249700) (lf 10469408796) (lf 1130493676758532122))) (node (node (node (lf 1122437) (lf 1130534361105285182) (lf 1122437) (lf 1122437)) (lf 11732417495893935570990) (lf 2056413) (lf 112158239719476)) (node (node (lf 11879456909) (lf 936825693675978764) (lf 11879456909) (lf 11879456909)) (lf 981897982089117834) (lf 3309867) (lf 6443139144)) (node (node (lf 1297089473536073744) (lf 936845490522816548) (lf 1297089473536073744) (lf 1297089473536073744)) (lf 1794139) (lf 3539321) (lf 1130525561388253192)) (node (lf 7449468967) (lf 7315497005) (lf 112160655638556) (lf 16845832224))) (node (node (node (lf 40134926016521) (lf 134706148212846) (lf 40134926016521) (lf 40134926016521)) (lf 21475368992) (lf 3227907) (lf 868404)) (node (node (lf 1252030384766599174) (lf 7674584206371291693076) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 1695823) (lf 3408193) (lf 112158239965260)) (node (node (lf 55528357437477) (lf 108863462883370) (lf 55528357437477) (lf 55528357437477)) (lf 192420910940238) (lf 9060483112) (lf 1130517865075179532)) (node (lf 3959857203) (lf 1007735) (lf 426024) (lf 1130525563267301412))) (node (node (node (lf 81000834017446539126980612) (lf 7674512142180183867400) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 14161633475) (lf 3293449) (lf 12214681654)) (node (node (lf 10404368996933625331722) (lf 936839987327189014) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 14966972619) (lf 3424597) (lf 1035947768177016922)) (node (lf 88859811120682653817520134) (lf 1603345246266892324) (lf 9329000532) (lf 16844587030)) (node (lf 65425170161687) (lf 2056419) (lf 918828887084269612) (lf 138001460477994))))) (node (node (node (node (node (lf 548869) (lf 16846225450) (lf 548869) (lf 548869)) (lf 855785096552530086) (lf 1728691) (lf 837764095804915756)) (node (node (lf 7527046280383705464964) (lf 127552475807752) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 125358017364100) (lf 3293453) (lf 105565599039546)) (node (node (lf 102814874558611) (lf 114361557975062) (lf 102814874558611) (lf 102814874558611)) (lf 8781650092566125297862) (lf 3490139) (lf 868448)) (node (lf 127005875364007) (lf 65428391780423) (lf 868359) (lf 16845832214))) (node (node (node (lf 1597603) (lf 134704134553680) (lf 1597603) (lf 1597603)) (lf 1126003273486450842) (lf 25233924212) (lf 100060390408244)) (node (node (lf 1433759) (lf 127555161096200) (lf 1433759) (lf 1433759)) (lf 58829040083011) (lf 3490077) (lf 126456320278586)) (node (node (lf 8117414155484147122316) (lf 114361021104160) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1794259) (lf 3482023) (lf 1130488177992351752)) (node (lf 130304007577741) (lf 61030076604459) (lf 100066027552796) (lf 1130507970409906202))) (node (node (node (lf 1220741) (lf 138004280164422) (lf 1220741) (lf 1220741)) (lf 106115691405487) (lf 2007277) (lf 119853210615860)) (node (node (lf 1543675923) (lf 1071953477733564428) (lf 1543675923) (lf 1543675923)) (lf 1495254455284244492) (lf 3506485) (lf 868424)) (node (node (lf 3422871587) (lf 7674737337554715590692) (lf 3422871587) (lf 3422871587)) (lf 9224371956933029675210) (lf 3416479) (lf 137998104707084)) (node (lf 12819226791) (lf 7449960551) (lf 85769960816668) (lf 138002668584992))) (node (node (node (lf 221195) (lf 630578716770140168) (lf 221195) (lf 221195)) (lf 141300197695665) (lf 3326211) (lf 837769593363054646)) (node (node (lf 12416360585) (lf 1071953478270435348) (lf 12416360585) (lf 12416360585)) (lf 5302214727) (lf 3162439) (lf 8053850196)) (node (node (lf 94569074278532) (lf 127557308907600) (lf 94569074278532) (lf 94569074278532)) (lf 193520556818512) (lf 981884783653765174) (lf 1130488178797658132)) (node (lf 12550824099) (lf 1007699) (lf 112157300195368) (lf 138001058676774)))) (node (node (node (node (lf 548883) (lf 138001998282822) (lf 548883) (lf 548883)) (lf 1107989974287311014) (lf 958565) (lf 918828890037256236)) (node (node (lf 9961593105863934033926) (lf 96766150311944) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 12027628456416746422278) (lf 3260687) (lf 102261695610938)) (node (node (lf 8043618172539944263818) (lf 127557308121110) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 53331750395977) (lf 3342687) (lf 15301689444)) (node (lf 22542605918217) (lf 131407277777063) (lf 983051) (lf 138002265882646))) (node (node (node (lf 1409359877) (lf 138004682702958) (lf 1409359877) (lf 1409359877)) (lf 12953559213) (lf 1007675) (lf 100062001020980)) (node (node (lf 1187857) (lf 1044949471886704648) (lf 1187857) (lf 1187857)) (lf 99739700883462732043010058) (lf 3227943) (lf 12885590080)) (node (node (lf 14966841503) (lf 891817184522125344) (lf 14966841503) (lf 14966841503)) (lf 186924762046546) (lf 3252619) (lf 137997836435464)) (node (lf 1062952877763625100) (lf 7315742797) (lf 102265050841116) (lf 1130517866014703642))) (node (node (node (lf 188423) (lf 138004280197194) (lf 188423) (lf 188423)) (lf 864796144299327646) (lf 1810621) (lf 14630469684)) (node (node (lf 12013756563) (lf 1044949472155140108) (lf 12013756563) (lf 12013756563)) (lf 15906480331) (lf 3359035) (lf 13690896460)) (node (node (lf 12013838499) (lf 127555161341990) (lf 12013838499) (lf 12013838499)) (lf 9224371956382669815962) (lf 3539325) (lf 137998104870924)) (node (lf 864788446912544912) (lf 16040902862) (lf 126454307012636) (lf 137999715483684))) (node (node (node (lf 1269899) (lf 7674476113383164837896) (lf 1269899) (lf 1269899)) (lf 1597507) (lf 3514795) (lf 100062672355382)) (node (node (lf 12349243528) (lf 7674737328758622568468) (lf 12349243528) (lf 12349243528)) (lf 7449731143) (lf 3342663) (lf 15435874388)) (node (node (lf 1368103) (lf 999913478834339920) (lf 1368103) (lf 1368103)) (lf 7181492323) (lf 981886982677020730) (lf 138000521658388)) (node (lf 1387172460461703188) (lf 111830139851395718072385586) (lf 688168) (lf 1130514568285077542)))) (node (node (node (node (lf 1204357) (lf 16443572400) (lf 1204357) (lf 1204357)) (lf 1531963) (lf 8121147495) (lf 8486484153190006341676)) (node (node (lf 1433745) (lf 936823494652723208) (lf 1433745) (lf 1433745)) (lf 15503843527) (lf 3211543) (lf 981886980462428218)) (node (node (lf 18143888236565) (lf 936849887898239002) (lf 18143888236565) (lf 18143888236565)) (lf 5436416017) (lf 3391845) (lf 983146)) (node (lf 58827831894059) (lf 9076870068535266394278) (lf 774704904928591900) (lf 16846225430))) (node (node (node (lf 9463472261) (lf 1130525565012131902) (lf 9463472261) (lf 9463472261)) (lf 35738356244535) (lf 208915397509228) (lf 12885426228)) (node (node (lf 5435957257) (lf 936825693675896844) (lf 5435957257) (lf 5435957257)) (lf 8043708269824413548682) (lf 3195179) (lf 12885884992)) (node (node (lf 53330676293649) (lf 127557308121120) (lf 53330676293649) (lf 53330676293649)) (lf 1827015) (lf 3449251) (lf 1130512367248523272)) (node (lf 4228243499) (lf 892973) (lf 10469572636) (lf 137999849668640))) (node (node (node (lf 1368199) (lf 1130534362313244752) (lf 1368199) (lf 1368199)) (lf 1581121) (lf 3187075) (lf 125352379449396)) (node (node (lf 46732801187861) (lf 891794094777696276) (lf 46732801187861) (lf 46732801187861)) (lf 14832738445) (lf 3277119) (lf 1026932872340865100)) (node (node (lf 1351717) (lf 7674737338654227218470) (lf 1351717) (lf 1351717)) (lf 1826911) (lf 85770967449628) (lf 1103490769752735756)) (node (lf 105564995944592) (lf 7449976913) (lf 94566053412904) (lf 1130507971080994852))) (node (node (node (lf 42334217805837) (lf 7010429355525432049672) (lf 42334217805837) (lf 42334217805837)) (lf 1728707) (lf 3211529) (lf 1026920778652483638)) (node (node (lf 50031738724379) (lf 108856349032470) (lf 50031738724379) (lf 50031738724379)) (lf 14966989007) (lf 3457357) (lf 14630518874)) (node (lf 56628540203047) (lf 15504007331) (lf 9060384840) (lf 1130525562193559572)) (node (lf 34638307680295) (lf 2056439) (lf 15301640232) (lf 1130534359494672422)))) (node (node (node (node (lf 1335431) (lf 134702926594110) (lf 1335431) (lf 1335431)) (lf 105015911276699) (lf 2023607) (lf 125355869110316)) (node (node (lf 1695883) (lf 7305658325498614562824) (lf 1695883) (lf 1695883)) (lf 1663051) (lf 3162395) (lf 12483035194)) (node (node (lf 1279039888305635348) (lf 891803990382395424) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 1728595) (lf 3441003) (lf 1130480481410842632)) (node (lf 90068884532267569981440010) (lf 1908966) (lf 7084369465202851627036) (lf 1130494776270176282))) (node (node (node (lf 10000375941) (lf 1130514570432561222) (lf 10000375941) (lf 10000375941)) (lf 1432179870104240174) (lf 2056381) (lf 13690830900)) (node (node (lf 11879456905) (lf 7674584201973245181964) (lf 11879456905) (lf 11879456905)) (lf 1679437) (lf 3375413) (lf 8053751880)) (node (node (lf 1335331) (lf 127555161325604) (lf 1335331) (lf 1335331)) (lf 52232909905947) (lf 3187075) (lf 134705744773128)) (node (lf 7449600047) (lf 15906676941) (lf 10469670940) (lf 138001460477984))) (node (node (node (lf 9740061023700435124228) (lf 138004683096174) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 106115691389105) (lf 3252619) (lf 983092)) (node (node (lf 152833659912198) (lf 7305658332095684329492) (lf 152833659912198) (lf 152833659912198)) (lf 5436465227) (lf 3440961) (lf 13691076684)) (node (node (lf 55528894308389) (lf 909835981346619434) (lf 55528894308389) (lf 55528894308389)) (lf 14967070927) (lf 9060679720) (lf 1130525561656688652)) (node (lf 3959873587) (lf 974947) (lf 1026922976333217832) (lf 134705745002532))) (node (node (node (lf 95118293082253) (lf 74768938352648) (lf 95118293082253) (lf 95118293082253)) (lf 15369609411) (lf 3178765) (lf 12214796342)) (node (node (lf 10404369013426366930954) (lf 108863462883350) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 16040714443) (lf 3473749) (lf 126458467762266)) (node (lf 88859811120685952419553286) (lf 15638241507) (lf 119856096428122) (lf 137999715434518)) (node (lf 11437512784544503578662) (lf 2056403) (lf 94565113954348) (lf 138001997414442))))) (node (node (node (node (node (lf 155659) (lf 138004682096682) (lf 155659) (lf 155659)) (lf 9076653869361651925158) (lf 9224480056518695862450) (lf 864785693569187884)) (node (node (lf 7527046286980976582794) (lf 693629111553441800) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 15302410372) (lf 3162383) (lf 918836585679126586)) (node (node (lf 120409073885339) (lf 936857579513495574) (lf 120409073885339) (lf 120409073885339)) (lf 1712209) (lf 3211615) (lf 983136)) (node (lf 819750800901554310) (lf 61029808136231) (lf 1106026) (lf 138001460477974))) (node (node (node (lf 7158066364012550996100) (lf 138002669437008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12953559227) (lf 2056315) (lf 918834384642424884)) (node (node (lf 1695903) (lf 891813890416492552) (lf 1695903) (lf 1695903)) (lf 58829979623499) (lf 3178785) (lf 12483117114)) (node (node (lf 990895282651824268) (lf 130853695766560) (lf 990895282651824268) (lf 990895282651824268)) (lf 1728659) (lf 3506545) (lf 137997836353544)) (node (lf 130303739076749) (lf 109412288167125515646877738) (lf 7527109337371195686940) (lf 1103490770692259866))) (node (node (node (lf 1351813) (lf 1130534361642156102) (lf 1351813) (lf 1351813)) (lf 106115691405471) (lf 2007229) (lf 1035947767908483124)) (node (node (lf 1812111379) (lf 891813890684928012) (lf 1812111379) (lf 1812111379)) (lf 14027432139) (lf 3522869) (lf 983112)) (node (node (lf 3422904355) (lf 1044949473765752868) (lf 3422904355) (lf 3422904355)) (lf 9224371956933029675162) (lf 3441021) (lf 1130488178260787212)) (node (lf 16040452263) (lf 7449960527) (lf 10469769244) (lf 138003608223776))) (node (node (node (lf 352267) (lf 6124949611188743929864) (lf 352267) (lf 352267)) (lf 1153027620231151800) (lf 3350935) (lf 102266795671606)) (node (node (lf 1220745) (lf 891813891221798932) (lf 1220745) (lf 1220745)) (lf 6375989323) (lf 3211591) (lf 786516)) (node (node (lf 125355869642914) (lf 936853188446388286) (lf 125355869642914) (lf 125355869642914)) (lf 193520556818464) (lf 100064887128118) (lf 137998641659924)) (node (lf 12550824083) (lf 1007667) (lf 13690830888) (lf 1130507971215212582)))) (node (node (node (node (lf 548899) (lf 138002266718282) (lf 548899) (lf 548899)) (lf 1107989974220161190) (lf 958549) (lf 94565114216492)) (node (node (lf 1187979) (lf 101164196823048) (lf 1187979) (lf 1187979)) (lf 98531217785703672605851654) (lf 3293455) (lf 102262635135034)) (node (node (lf 8043618171440365453450) (lf 891797393312579610) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 5436448841) (lf 3440993) (lf 15301804132)) (node (lf 162730472685604) (lf 135805324288199) (lf 85769020833820) (lf 138002668584982))) (node (node (node (lf 2483101701) (lf 1130512370872401982) (lf 2483101701) (lf 2483101701)) (lf 12953559197) (lf 2056411) (lf 100062672109620)) (node (node (lf 1140957193) (lf 7305577262904345001996) (lf 1140957193) (lf 1140957193)) (lf 99740291179273090748661770) (lf 3260711) (lf 119859653066816)) (node (node (lf 122058542669978) (lf 936857579513495584) (lf 122058542669978) (lf 122058542669978)) (lf 1531287650685304852) (lf 3375481) (lf 138000521560072)) (node (lf 8707709976289488437388) (lf 7315742765) (lf 864776897476165660) (lf 138004279803930))) (node (node (node (lf 319495) (lf 1130534361910591562) (lf 319495) (lf 319495)) (lf 864796144299262110) (lf 9445858999802391134396) (lf 8053850164)) (node (node (lf 945853788618653843) (lf 891794094777614356) (lf 945853788618653843) (lf 945853788618653843)) (lf 13758980237) (lf 3391803) (lf 981896876067078220)) (node (node (lf 12013854883) (lf 891813892429758502) (lf 12013854883) (lf 12013854883)) (lf 14832853197) (lf 3383707) (lf 138000521592844)) (node (lf 105564995961004) (lf 16040902830) (lf 85769960898588) (lf 138000521789476))) (node (node (node (lf 1663115) (lf 666607513789169672) (lf 1663115) (lf 1663115)) (lf 5033746499) (lf 3547567) (lf 12214501430)) (node (node (lf 1269787) (lf 1044943975133790228) (lf 1269787) (lf 1269787)) (lf 7449862223) (lf 3457353) (lf 868436)) (node (node (lf 30239321546787) (lf 127557308973136) (lf 30239321546787) (lf 30239321546787)) (lf 15504023779) (lf 102263910383674) (lf 1130507970007253012)) (node (lf 11363716796102272647188) (lf 2056437) (lf 119853881704488) (lf 1130517866820010022)))) (node (node (node (node (lf 1335429) (lf 15570698363) (lf 1335429) (lf 1335429)) (lf 34638576050203) (lf 8121147447) (lf 981879283881033772)) (node (node (lf 1695889) (lf 127552475889672) (lf 1695889) (lf 1695889)) (lf 1035941177349128326) (lf 3227927) (lf 981886981401952314)) (node (node (lf 18143888236557) (lf 7674737332057157451802) (lf 18143888236557) (lf 18143888236557)) (lf 114912791199888) (lf 3424613) (lf 134701181263908)) (node (lf 90067113590792198824411146) (lf 9076843046387410583718) (lf 85768349843484) (lf 138004682096662))) (node (node (node (lf 10000343173) (lf 134705745215550) (lf 10000343173) (lf 10000343173)) (lf 35738356244527) (lf 2105595) (lf 8053653556)) (node (node (lf 5436088337) (lf 7305604284502109274124) (lf 5436088337) (lf 5436088337)) (lf 981897982156300426) (lf 3244331) (lf 112155823800392)) (node (node (lf 1297071879269613584) (lf 101166882258980) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 2023647) (lf 3473785) (lf 1130514566271811592)) (node (lf 7449468971) (lf 7315693645) (lf 918820093004709916) (lf 16844668960))) (node (node (node (lf 1630343) (lf 138004280361054) (lf 1630343) (lf 1630343)) (lf 21475369022) (lf 3195139) (lf 15301640244)) (node (node (lf 46732801122309) (lf 936830091722489876) (lf 46732801122309) (lf 46732801122309)) (lf 15906480269) (lf 3309887) (lf 125358016593996)) (node (node (lf 29139809902627) (lf 1044943976341749798) (lf 29139809902627) (lf 29139809902627)) (lf 1576312652513886286) (lf 10469212171) (lf 1130512367516958732)) (node (lf 1466419) (lf 24696963180) (lf 11543085096) (lf 1130512369127571492))) (node (node (node (lf 80999653353768227677749252) (lf 7305577260705321746440) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1859779) (lf 3227913) (lf 125356540198966)) (node (node (lf 50031738707987) (lf 114354578259990) (lf 50031738707987) (lf 50031738707987)) (lf 16040730831) (lf 3490125) (lf 1026940568922259546)) (node (lf 88858040197222780681601030) (lf 1603345246266892386) (lf 1105992) (lf 1130534358286712852)) (node (lf 34638307581975) (lf 2023651) (lf 868392) (lf 16845766698)))) (node (node (node (node (lf 1597575) (lf 138001461477438) (lf 1597575) (lf 1597575)) (lf 1126004373065261234) (lf 206716307161204) (lf 94566053920812)) (node (node (lf 1302663) (lf 1044926382142177288) (lf 1302663) (lf 1302663)) (lf 50033081294923) (lf 3195163) (lf 1026922976736215098)) (node (node (lf 86322065875085) (lf 936839987327189024) (lf 86322065875085) (lf 86322065875085)) (lf 6107603027) (lf 3211631) (lf 1130484879457419272)) (node (lf 1417261) (lf 1908964) (lf 7527091322972686172188) (lf 137999044395034))) (node (node (node (lf 11074117765) (lf 1130517868967493702) (lf 11074117765) (lf 11074117765)) (lf 1432179870104207406) (lf 2105581) (lf 6443139124)) (node (node (lf 14026940553) (lf 7674593209172499939340) (lf 14026940553) (lf 14026940553)) (lf 44535388921869) (lf 3391797) (lf 688200)) (node (node (lf 2617548835) (lf 891813892295540772) (lf 2617548835) (lf 2617548835)) (lf 52232909840411) (lf 3219847) (lf 138004279656456)) (node (lf 11879702695) (lf 15906676909) (lf 981870487788011548) (lf 134703462531104))) (node (node (node (lf 9740205138888510980100) (lf 5460866824533992112136) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 141300197744825) (lf 3260675) (lf 7527109351664846848054)) (node (node (lf 1252030384766599174) (lf 7674593213570546450452) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 5436465223) (lf 3506497) (lf 13691191372)) (node (node (lf 55528894341157) (lf 936857579513495594) (lf 55528894341157) (lf 55528894341157)) (lf 14967070879) (lf 837769590141796359) (lf 134705744805900)) (node (lf 12550856883) (lf 974931) (lf 102261695397928) (lf 1130534359360454692))) (node (node (node (lf 112711552966797) (lf 96766150230024) (lf 112711552966797) (lf 112711552966797)) (lf 15369609349) (lf 3195149) (lf 7527136375461634375738)) (node (node (lf 10404369013426299748362) (lf 114361021104150) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 14966972615) (lf 3490133) (lf 119854821359706)) (node (lf 88859811120685952352403462) (lf 15638241445) (lf 14630871130) (lf 137999849668630)) (node (lf 11437512784544503578646) (lf 2056371) (lf 94566053478444) (lf 138002265882666))))))
set_option maxRecDepth 524288 in
private def p19228 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaec1e886dd0a7e1f0c3e4829f0797147c1e54a4b81aa1bba524c3f507fa0ce2416c08d105a017a523c015006a2916093810e948711c421e8a2b146210dc11980e904cd29061e8879688db11b427f4a3f837e148a4c7c98f06cd11c62388982946f10f421d80a5012628dc0e64a3d88620974125447188e219ea51dc9b3096d28e6036842f08620444086843d0876008400a80cb02ca28de0d1812688e3077421387150816105c23845338a6a14ca27cc54509f128d620881db03d928ce15d8830945709545158982946310c45158682945f1e743d283ff07ea10c43bc820f03ee28ac3324a2d84ba1e8a515c67b046a1aca514c1db03d5289e41882e91075289609482529447032c088411f80da10bc218811e944301b42178431005600b43a9876f023f032c08f810e943f072450ec2f707a1286e3cf83a50f5525fe4bf872494330c0c1e849f785d60b9c4fb4a1787260ce250ac1c907a126c606589b0934b024c04c89a48e87285450b8743022a1d1a50bc11b022e1d9250ac7670f3204643a44a138862284a0a8c41102a1284e1298211049d05460ed81509423036c06480c50ec926760cc808d133a12d2507c2c900560172506c42f0ffe26343fe4a0b885e0adc16482bd141300ac03c4a0782860e1c0bf4a0581b61e02501c4a9140314b423b49ff80ce1f824fec04d01b927ee1d287ec93f310bc17482ed13ef1fb44c687ea8a9f01344ed415183d6054410c44cd8a9e1332164c42f00de263415b8757059220fa4cac41103d6265421049f58fda0e1c41e49f38a7e11fa4bdc42f0f3a1eac1c3898d0f5114a61f6843512f614a24f8c3c50e0127be01f808093db14fc25a49eb80d600d404049e988621a92092c43d087600d401b812493570bc44d549e785d20bb441e446789da0234233849093cb122c04649e3809e01443f549ab80d610bc4d549d184de0a4a4e5c42f05d20bb4404c80f131a20322c9c98d1081128e251859310111f3e02e800101b5164e4e581c500aa10f421d8431085e080c12981870132029c0968129004a052c09182bb0f721e843a787cf0fee204c4078117067e06842c944a3838a0154251814b13a127864ee808c93bf14b424b49dd892e14b424549db811a122c22ec45d092e038a4ecc3a50f19275e03280670f3d275601f816493a714f424944a38946071402a89d1830e080c40449cf82ba18024e1c04d1371269e026802f01660174046882d934e11ca251c43d087201ac0d484f3085e005c012882d0126029c096808501020aec15e81130fee00844d880670f061e84409880f01920bbc19f83a50562128c07d482d887a071421b8431138513ce21e843909e6273c0d480bf08b220b24e4c255026d1166218825d0406092a05fc9cf0fbe11644e487f5017e06343a08053135b00d403040bf939e1f7c3fa813f009e116403589c90862206c0e0880700ce06cc05f89ad04a6093c0f9825d02ee12b429689bb091602ac16d808c935b201c0d98067009e10c4096885913460234245845d095a26a40f989ac817f11643e480b3016e1d0442a8035017d26b64d6824a88c312bc230849901b5273e22c84f30346206a4e6c25503e6092a4e1c253049e080c135445588aa124c06e445988b202644e644598ec213cc4e587c901620704031843d0876201c4e189cd013e04b409488590f2e1ec40918117019201344d189b5011a06cc3fa818703e6036c24a8459093e03e40ca85d0939b13cc4e581c1086227324e1c4f31396070421889c3139b26b412749c38ec213cc3e4802113621ec408b8807087a10e40d6814b0fea06cc02780250162018c21780a7025a0aec42c8797109e268c064833f1385272e21e84390355272627984310126025412781cb1035271e29e84e4938b1174274828c938703ec046849f133b14fc24444f3933a20b2251c4a30a4213ca4dac0c9009a26d24e0c431049e02ac12a82db026e02344d384a6937f10c421789bd80da04323bbc777022e01ac3b049bb87fe0fd402a820b133d2676218899d103609741278093039926e606489b7811a26d624589b388ba125c06e49b1825212f24d7c0db00ba124c29e8472935b097441649ab85920ada0b5c98d0671059e0b3801702d526a60a18176934f14f424347778226045408b87770ec2269601e8080934710bc17582e71343211c4c6884e933f10c404f80a104a526760e0881a933710c4049809504a5150602a81c50a47052c0c3446b88d6148a265c541086912f6218842f049b01b4088424b849a0294125446f88de132a238c219099a11c4297842082a312f4266414f829e0544203446d88da14e24ccc415083d265e07a811c932b14c425fc545097d11a6299846909ba095a264c54f099112f62a784bc930b07b4260c435130a130227dc53509f5088e2188222932714d4260499186ca263e29985350a1d05360a6898a931b01bc17c82790575089621882290449262e2188224871f148424c438980ae0be414b8389071e101a4c4c09d0146009a4c3c4350a2e261629a8546930710c4353498180a601824bfc737067e1cea15ac06f04e60ad205fc053017e018215ac2c705e20ad24bec353089d25ee2a7854092f3102c21083790a6214562a2851492ef10ac1538342884b102c21244238816105c211497587660b0220fc40b083d1b4e18783130da5) (ReplayFast.packedGroup 6 0x74a152c0a7014a0e341e9400981de054409581290132012c21783ff07ea10c40b6820f08fe00243bd87870f2202cc0dc8a71079229cc4e4808d0e8a121c244802b0a7a14fc23e84570f02050c152810f022601dc0c9866687931e0c004c0090792118605987b88793002423f80ef02a204ac05380a500961fdc1e4852114ed05f602584610a1612c40bb800b000626ba004c47f0256012c5298585037205f400484610a1612c44d4880288c3012c23d849b0f9d05f65298585037211fc02580b3015e1d2408f87670f6e031423089a88013294c2c281b908fe029c052804b1502148424684af02ee05f40048383011a0f4c541c2ef13452a0623f8a768b0b11fc094804b14421ef4059858500b9294e052809314a6074a53fc42f0ce529f63e1898d0f8129de24c804b01c1294e0c68a5308fe012c12a8a77037229f43e6812b1006029c04980a503a20f440d188070e9a0bbc031808d047e123429084d494a7024c05280b3015e1ecc529874894fb06e423f80ef02a204ac05380a500960f2429084d5047d29ee1e887c894db0264025842f086229b253bc47f01de05440958129014e029404c804b085e10c43de80b30ff60f242908499095629b606d8137018629b223fc0ef02a204ac09480a7014a0264025842f14ee07dc23f87bd106a05c40b980b30ff6019c1e8883b05de0e9404688310916263415d852d105e09b4274829294f3024c05281d294ef04a451b89c90e8a00ac095879114e204a43c381b90ef602cc02580a514e60234244853f08ae121c29e84a708e611f4077815101260264217843100ba05bc152810f022604dc03b825514eb067c0e642a58ef6029c04c842f0046030c06582bb00221d8c3c682a5023601e24e4c12b0f2229c4094878703721dec059804b14e60234243853d094e11cc08f8763005a01740c6877d13920f2a539c0670f0129c621782e705d61e344c6878a88ff04a402581f714421ef4059805d08e611d429e853f090e124c23f8a6914df06cc3fd4a6d8226043a534c129009629a4535c76f018a0372534c1290f7a02cc0958835014e0264025842f0862047c0658753021e018c089808d05ce0b841758a0b106128de40581f70f052726089877d0ef6272451b4a678126029421e8439035a1ecc4e481cc879306cc0a18067091a12bc046817f07060f241e989a310b1289621881c1144929960648067042e07dc07c8a3114c7277c2504a6194561a0a25dc50b0975297e15d880e89db13642764a5d836202ec3f081b50fce296e12e81d293f30b6c4fc87f514b3070c1e84a5789120232526c7f7042e202a522c113022e0f2c3a84a03940604da521c21701f128e650084809463032406d4a2f8862284250bc055147d284609481c1049d118e0338196821b01b421e843b085e10c40df81cd012602ec08684bd0196049a021c06d087a10ec2178431002a010c01f8a4482a317dc08083ef00b226c421886a70cb60ffc1fa8151041e05b40ed8411149a17dc08083ef00b226c421886a70422196c1ff83f502a2083c21e843902aa056431081a9035a02ec2314151884e08cc101812902a2284c0c681c10fc526c61ff83f501da26c410449ef942e0f4a267c545099d260e02580b3026e036c3cdc9df0951161e04981d28b0b11cc29e849301c10fbe1f7876501d21e8a28fc4bb0a16121226ec79b08e302ec0d181cc88c706fc0e943ef8f4210f421d80d102421e8c08082110ba21d0c1e5879b017607cc23187a508e206fc3bc81cd009a28443cf89d7033e12640da81410a420fba238c1010f46084451744638f4210f421d80d102421e8c08082110ba21d0c1e5879b017607cc10181c10f3a1de40e6804f027e28440cf84990f3e275c29081b307df12e40cc43cb80d602ec0d189ee847314cc26e4101887a10ec5218101024217442c28764820317dc23889831486147c080867a83f712ec008850b08c504060368437087a28ac518823304d2161c21782390b1207ec51c80a5014e04ac3c881010efe062c51f818707061e043be8025027a196c0ac82bb03321e3425a82e707a214fc1e58796820307ec51c8093014a01b421b843d145628c411982690b0e10ec21784310202043c0938a570efa0fbc0c680350e45295e21b843d145628c4119826914a7068c0e8410181261d8c036801502020fbc2e8811b0e8a068c0404a3983f601b421b843d145628c411982690b0e10ec2178431021a12f40938021002a02ec52a877f14720fbe3be818d00c21c8a0fdc437087a28ac518823304d2161c0fb81fb07de12f40108a5314ab06fc0c34a53887a10ec036842f0862043409384270e32196c51c87150f960564310807f0dba0ecc210c42114a310d429885450a850fbe09580a503ee01b42c3842f08620fbc2e8810f0042061c3b485859496196a1f7c1f70b0a10f45158a31086e08cc133811307de1da406280eb0e5602cc527c137136612a21f7c437087a28ac518823304d2161c0c5865b0822161c51f81f703ba0fbc386815d149b07ac0c784c30967149425943ef87de0fec1fa843907fa0e042c5c3910671147e52184711306161c5158a31046617dc21e843b085e10dc218867b04721c042c5858904d21e643bd81f70f6a06fc0c58a3f030e0e0c3db87b30042009409e865b02b2043c08886210332049c053807f096a)) (q (ReplayFast.packedGroup 6 0x5f602181f3025a02cc004804b147a1e8c41480c902fa1f4c22a867082fb00243d180650166029c04c804b148a1fe409b89b5036612ac046852105c20b9c17584831416208a021c00900861e843d1825d02f9010e059804b00ca032451889830926126408981170a7a14840be8473091a12bc338804304ba1392338c04b031a00bc02e44e58ea20f2c3e9416b800602cc004804b02d613943d2880b019228c44c184930226045c29e847f0ea611cc02f83cb005e1f52272c4e502d60ffc1fa820f0006002405380a5085e0fec33881510f3e0f443d88a1b074a26344bd83990cf119c605981b9014e0294025842f00ca032451889830932125c290852d091a134c046823b07a2085c07a8807078e19c2272c16b0012000c025879d0fce28c424b852d09a61f840da8217047505ae0048003009605ac3ce87e700ca03243ed874b09ca044c08a8769134a067c3f081b5042e1a141e587cb028228ec0cb468580121e743f387e1042e10f421b843104d21a124d1c0a7014a0f42272c0090f3a012c27247db80121e74025811709cb05ec11bc2170fc105ee0648065046d05ae00480b3009607dc3d280c902d6044c527416b83ee1392001c43104aa000c0f9824b02d607dc0bd84e588fe1394015802f0ea61f541e58a3689cb00243d280c90166012c02f845588aa11ca26ec1430ff511fe004812f09ba11fc41944dd85320cd4417447f80121e9406480650166029c049804b01ba124c29e847d08fe0c5c15e82d314121d4a23fc0930132045408b876f0ea600f4177c2d3010505ee21e843b0012048c21881f3049607dc3d280c9025e029c049804b01ba124c29e847302f60cd4417829910660b4c18b417b887a10ec0048123022610c40f9824b03ee1e9409783550166012c02f802f02f628da0b5c2550862000c0f9824b0012012c3ce87e700ca032411a816b022608de07c8191936612820b5c4310b5a04cc34e400384aa02cc0048093014a012c001817d0f3a01945188493093214f4290847d091a064404682370f9600bc3f187e5039a29740cf816b0e9508de004879d00ca09540598093014a1f8c1e581cd0e96067c015816a832327e43f1417d8012024c052817d03a61e820bec0b30096019451884990a4212342578a79008505ae08b80768087029c05287f7028606cc046817f13960e0c1e9881a80070954004843d0876048c021819100ca10f421d80090246012c0c88a31092614f423984990a4212bc001818d092e14b425080c9022605ac07d80f9067e05ec409812d149905ee05284710fb61f340968a650fa9000e05980a7014a012c0be805d036606ec001817b07060f4c4034191816600240c8817d03661e7a0c8c009014a063411b416b809605ac290849901c105ae0598479032205aa11bc4dd0f41064621e843b0012048c0538099085e047c01780a5032105ae21e843b0012048c052804b00ba06340b581918fb211c4407416b814e0264217811e808710f421d80090246044c05980a70132012c217879d00ca03245188499092e1484296848d094203e407d80430fda047e16782b6808701941ff83f5067e1fc4096820f0fce28ac11b82a90119002600489a30256029c052811f02d60bbc021416b885e0fd41fe806700d205ac3ff4043825604a402580430ff61edc05989c9014e02941fa83fd037a27bc40340438322139423f81290096010c0008a2101b606d44f040438322139423f8129014e029404f8099009610bc2188043021e008401180c30576036c24c8521091a13ac04681b5036e0624418883b07060e4c4e8882e832302bc0c8404380861184094804313ee012c4e4c9c9011927de0da880a808704ac09480a7014a012c1fa83fd008606444e4808d036a06dc4f7883a9393139423f804b13ee122a0c8c0ef02a2029c05280b3016a1f143a489ab13921f0a021c11301de05440258071015e294c0cf819103420234243853d094e299c0a5804302c9294e05784e508fe012c03b848113ef14b424b80e0823f139423f812b0252024c0528099009610bc21888350f8e200c0598067036a27dc0468487091614f4296847d094e125c53680db04aa030c00080c51026043c3ba81cd0226047c0cf80770eb927de09580a7014a10bc4d4884b131a210417683d110b126a605380a505ca0ba4420885910af0e4c1e944e589ca04ac0f980090fe2200c0778151014e029404f8099085e061c42b8025054a0aec42c83a51095139600484e513471f8400480ef02a2029c05287cf0fda0e9441cc3d10fe9162e21789f689cb029c05284e505df0bbc1e889a289cb11fc09489a909ca13a4275853d0a5a148423e848b0932162c3fd8a69036e20ec15288388b1726a4274852d0916012c52987b70166162c4028069054a0234538c1bd100d294e4d484e90a5a122c0778151014e02940258067036a0234059858b13930e9453d49af814e026421787670fb126a64d4858b83e604ac05380a5013e026421783f507fa061c0c580250576162c42649a983e603bc0a880a5013e012c4d483a5031620141c1839113a21ff2291c0a5013e148a4d4c1f3014a027c025818b07062744422884707222172422c393054a211223fc00901de05443bf87810f9e1e341d2847f0f2d1f3e05380990f2b10bc3b3c273057516161c1818888ff0a943ca43c984aa) (ReplayFast.packedGroup 6 0x12c291897b0119148e3b7848f934603cc247812d12f61daa078c0f1008a1a144d1800913ae012c41c8523011a26cc3a84523808a0a94004800113ae122429f849f01f603242918786907303c40228685134600244eb804b01ee20e4046897b136704b44d7c7fb036e20ea4bdc009014e0264217812f09e606dc401833f0ece1ffa41cc045091614b424b876f025a1f7e3e587868edf122c2968497090e14f425382a5000200240258431025e11643dd876f0f9b04dc4e68a308edf029c04c842f0f220cfc3b3878c81e303c4247812d0ea11dae24782a50002116434287698012275c025808d091614b424b87cb0f09123e08980450d0a268c152800913ae012c3fd883b0f7a06dc08a8117011a1dbc3a984890796269429f87d5033e115c25a848e8d3b067c00489d7032e066c0a087df074a26ba022c045056f268c0538099085e1d9c3ed40458012275c342804b13460b1c046848b0a5a125c243853d094e01140c380450012275c342804b13460b1c04684890a7e12d424f82a50126029410b80f90016065c0cf81d0830f1da43db40458012275c342804b13460b1c04684890a7e12d424f80930132044c4bd80450e86061c10b80ff0016065c0cf80410101061e3db81150ed501164bd8113056e00244eb86850096268c163808d091a148426a84890a7e12d424f82a5012602643e68217030e03fc34e800d001601140cb819f010220e414c875a8f9b044c15b800913ae1a1402589a3058e0234243853d08e60a9440087b70532045c3a683cb0f9a00bc02f497b8012275c4d182c70d0a012c04684890a7e12d407a82a5091614b4246852109aa061c34e80f30226125c4bd89b301ba1dea4d9c1150f961d8a4bdc00913ae1f2c3bec7810e8a1df44d2817d828205f23e5c04b01b91a7608b87b70f6605040d0819685df0d8c34e418780020b1c04980a5013e052c0c342b78012275c342804b13460b1c046848b0a5a125c243853d094e0adc3ed897b0f6e1f2c3b48113022a1dac01e82ee92f7268c15b87db0012275c342804b058e0234244853f096a085c4d98197033e25ea4d9c9a3056e1f6c10b80090002275c342804b058e0234246852109aa0a9404980a5013e04f41638187830e07cc1e4823a92f70a9404980a503a120e6004800113ae1a1402589a3058e0234246852109aa122c29684e9054a024c052809f051e0e0c40cc18b039a07cc12a823a8fb700243e9c1510f3f286c3d842b3874a0aca177c09301320bba3b4c0090f3e012c3b447cb8f6e00243cf804b0e9a045c3b4c781146205ec11a8136858f06d453842b7814e026421782c7056d1d961aa87518516292238dc1f3030d1a164d1828b0012012c17682df08f61ec440384f310aa26ac41d8761042e1f243cb811702f5148e22c8784854b0004291880b09460a9440c4523814e029429189cb07a2206a2f0c3a50d4d164e0da8217001a003c07f82ab0339148e00489d70fee06d4025808d091614b424b80090f4200043fb8217009610f421c87b90f06032406d817b03e6044c08a81170eda1d3c29181a91349162e233829089632634425448f8ff600244eb80a70132012c217802f028200440cc826d074a28ca23dc9e7108e0b9442743a3890e02321d0c8190716203219ec33d037606f43f3433d8fea06e441d41f98b26212a0fac42f084e10c410b869904821a9c19f833d07460e843f6871b03f207d42944177874a1a52000c0010f02000405380a5148200040bb879100121de421787cf0f1a0cfc0bcc3a50e0105de000800907fe0fd4218812d041e1e1c3bc877f02ee1e0410b817902e6199a0bcc0010efe268c0048779025a1e1c3c082170b1601940dc877b0166012c218847702f21a9223bc797085e0fec1fa8431033a1a8c25a83990a7e2634244878d05d202320bcc42f07f60fd43cb8399074a26343c6417780021dfc09687870ef60ffc1fa820f014e02940bc8a2b02d629042c580090ef201940dc80b3014e012c0bb84b10a16123c23d808d05520b8c1768a0f0f1905de0dc843102ee08d42f0417980021dfc2c580090ef20194096878703721dec05980a7014a012c217847702f20e0c1e98797070e1e2c4c6878d05d20234244853f096a1e0410b83a50339162e0a1878088ef000400487790efe04b43c381b9095a14b42698781042e08f2001c42f05d20bb453e40018002000c23b83ff07ea08cc10780090f3207dc21887b70a57085c3334477800211dc3de44e5874a1fea23bc001012602943dd8a5b0f710fb609687bc84d7151429583ec8497050c10b817d833e065a0b5c42f086229fc11a8698808710bc35740038f6a0006001816b0002010c0be81f3147a1f920bec00302d6000409687f10b1627fc004879d0166029c052804b14621264290848d011a1f840db8838808705ac00187e3000304b40598009014e0264025842f008605f412584a9095614b4290845b08ee125c246800100ba05c40b787a110260194064808d00220b9c1368a5e8003012c00080dc849705f4021812d0166012c09d81370226092c24984990a7a1484239848d04d60174014802b10260d8c04980990e9e0bbc408426b825a02cc004804b02e21e84409806506c6023440889cb143e206a125c4370862010c0f9824b087a05f413580090096115406e80c501d21d9222ac0c901b9))) (q (q (ReplayFast.packedGroup 6 0x93a2b8c1f304a50026037842f05e2030400482ba808b10bc022898d14910f2612e87e4847b13cc41d41f5858e0f2411e407b805601ea022c33f008a1d7419f80450d4a0cfc3ff82170fda07d411983ff07ea10c4107866683eb07dc078404583ea000c19f884f15060194000804b08621ffc0db80450ae220c412981f30ae60234245852d092e16122b9c0b30f8515c63ff8431042e15cc2b880ab0182203a022c33f03ea0bcc022883c8d3b025c0e944eb909e0fec1fa84310d3907d6001833f150601940258849016a13ac0d8808d091a148426a87ff03ea1d7641881c1101d07d619f81f50d4b06fc40741f5867e07d4427469d873227d435244eb867e212405a8003109e2a0c0328001009610c43ff81b7011a122c296849705de20c412981f30b090bbe10b884908620bbc3e1429f9046097440741f5836e07d2001c42f00060a7a152ca01096d0a7e14f84eb143a0a7c15284eb8386204a152c2a507a10a3e16e804b04de0a3a23fc04b051f0a6414742a5853e212c4288301108211fc41a84310002094c14c829f109609bc16e804b09d60a92342c25d105113ae0f9804b09d6148424c8585946203c223fc29f0602210414c826f05ba02d4032804b100606d4046848b0a5a13a4152c28f05470e0c1e7429f853e070c054809b067e10bc3b3880e853f0f440fdc3f507fa0c0419c417d80960a64148417b801a0a320a5c04b027a003c0a1828f0b0a1fb2004c01f0155000e03782fd0ecd000605280a70012000c05780b500021d1c3d689ab07a21f6a044c75d13562142022c7651095000600180b300021ee402284590f75011600180b3015e1d2405a87c513561f0c3db89a30f920e9421784310f7a011410b869505461d8a022c003016602bc3a480b50f8a26ac3e180010f6e268c3e483a50f72022400489d70f7a085c3bd80c9008a1ecc0a581a313a90116025802f028207ec0ce40038002002405380a5085e011400187a9131a215c3ed408b82f220c203ac21701fd000e0018045001200044eb80a7014a012c2178685025a061c4d1817d00ea2634045829f093e14fc244817b01190a7e07d80fd0192085c3c3408b814a029c0008045025a061c00489d70096148c045808c82fb268c342812d00060114053842f08621a740be829f131a1244513429f908e1f0423d82e3022e0b220bec1130d3a268c05280a700020114342812d030e000c152800913ae024c025842f011a121c244853d0a7e11cc24f84b509e20a7c0be898d0ede032407f82170f7a20c423f82b3000a017a3b7c7870f1a164c159417d905e085c0be469d934602940538001008a1a1409681870a461a72342c0010d0a268c05280a7008a061c27981b7054a1da622c87f88d0b268c00082a5008a1a14004812f08b213cc00489d700960234244853f09e2000c21787f90ede26343b4800d01920acc3c6476f808a20822f0c42f0862124610b8698853f1f2441d8777042e067c07f800b032d0646248808c81e7085c21885e081e31e4419f878c8007011400080a7014a10bc078812d0006061c079829f00ea263442b817b944e085c0bd879705d21e320bdc04b02f501d609680450012275c025878b00ea03240c8429f8ffa215c2914187830e06d40db882f10ae20ea0c3c7fb0ffa215c16340f3800603c40968045001200044eb80a7014a012c217808d091214fc24f84b500ea263442b808b01e603e400580c9033a27643cb40f381e2000c045848b0a5a125c09680f7042e1f7a045c48b0a5a125c243853d094e04b40c387fa80eb1e2c3fe882f0192290a001c0751346022c00187c881170114291808b01e603d408982a50012275c0538115022e0a7c17182e905921e343b98759079626943ec819f0282065c25b876b8a5a125c3e5429f822e03d4218848f0ec20b74154829f10aa1d8e16986868a472834174880680eb03c4096852300ea021e16389ae80eb03c429180f502260114152800913ae024c04c804b085e0234244848b0a7e14b424f84b509e2125c34e817d131a1d8c3e483ed0f86164c1d282af03360af403a819f010e1d223b1c0f301ea044c152800913ae045408b87cb0ec61d141e5877c82fb044c3e08115022e1dc43ab83cb134a05f43eb469d801200044eb804b011a122c2968497008a029404f87fd0f0228c40f9818b07222012291c0450002029c052884507a503c602280090002275c025843101e21a14097876b09e606dc0468487091614f429684a7092e148c34e87910f9a1f1a34ec001008a03c4004812f0ed613cc0db868513ae10bc19f869d131a270c3c6469d808a00244eb89c30f15148e004800113ae0114342804b01e204bc3b584f3036e0234244853f096a10bc08980f50d3a148c420469d81ea044c004800113ae0a940228685009603c4097876b09e606dc046848b0a5a125c244853f096a10bc19f876f131a1f0c08a81170ee61d641e5869d13491dbe07987cb0f151dae1528001001204bc22c8045014e029442b88208d0b029c052842f07a22a0c42089a90961148e3e3898d022a045c42587750eba0e944d2819f0335123e21789a0856f10bc4178835131a0cfc41840f1941a0cfc4014045856e01144d1842f086203c424786950ea204b43fd883b0f9e0e94418448f81e20114025848f0a4604b40bd87868a471a144d1800913ae) (ReplayFast.packedGroup 6 0x47e0258299023d04f6002806500960bfc18182fb067a0234245852d09d208dc3f5813d0fd908de032804b011a122429f84f1096a0bec17f8003046e0a640a4883d04960ac41d287fc846f0194025808d091214fc27884b5093e0c0c17f82fb000608dc136883c846f0194025808d091614b427484890a7e127c0018237042e05ee0bd80fe846f07d4403400580060194025842f000a0a440fc8237105e26344188a59067a08f40468489091614fc29684f1092e1d2400680dd0f0d07e621782e105ba07e211bc291000610bc2188a59067a1d5c11b86988eaf0194025808d091a148428480030ead1f6e21783fb07ea211c1cc89f10df90a460028003085e0a44417898d060220c411e879182f21fea3a4c2b30ff50a46002804b00060a4416d8065067a023424685210a121d2416d8757808a0d6c3c8474985b6164e1ad87f08b17000c2178431055b1a6410b87fc85230b6c03282fd060220f43f581b9011a122429f849f096a13c4136c24b04da0ab2125c1b9012e027403282bd057e1d5c02087fd04960212136c5930ff900160028a59067a0a6416f806500960234245852d09d2047e145828d052209b413782c913ea213a002c29905be019402580050fce047c11e833d070e162a08fc0a905be019402582fd1062047c151828e823f13a4296848b14de0232002c2df00ca012c08f833d011a122c29684e9090e14f4239829905be012c002411f85fa0a6416f80650096047c04681b5033706e43f0411f80961224245853f0a5a127c274828d01ef000c032800d04de03fc10b87fe800700042188003023e03dc05680b3015e02d43de87b90e920704127806b0f8a097417a819a8b0b00042c24795942a08f22c2c3ff07ea10c42b9c1c1049e094c2b8c25d0415017e4dc8786800b017c002828c81ef10bc001800101ee0d821e4c1c10b090b26217819d80de0aea0cdc9bb0155051e1c387e081ef000c17f80f7101a00040548431023e000c17f857301ef000c17a80f7102200040548431023e000c17a80f71066093c12e882681ef000c18180f7023e08f40a381b705f60b6c032804b0ae2203a09ec29900960f2207bc11f00060bec16480f71062116441140f781ee0b2408f8003060608f40a381b705320b6c04b80a901460194025826f074a066c0c4813d033a271425b419b87060a3c27381d10a7e067c25a819a81ef000c17d80a9023e000421880f501ee1e544188253049e07cc12a87c18f86260c3c6479585b6019408f8003060608f40a381b70ecf012c2b8c08d091614b42748299079309bc14642c9823e000c181823d028e06dc17d82db01520194000804b08620234245852d09d212b41e48143070e0a3c0bf85711061051e0a387f6837706ec3f14147823e02a400084310ff6093c12e87f8823f000c00083ff07ea10c41198147015a02cc05780b50f721edc10b874900d6047c38c876705921f0c3da8a59041e1dec3e4875d83ee0e94332471985ea0bfc41f411f828e02cc057874900d61ee43db8217015a000421787190ece047c3ae476780aa06fc055471980060bec38c475d85160fec1fa843114b20e643e187c90f6a0e943ae4719828e02d400182f50fb2212407988008d470b8c333c775091d051e2178003028e0bec294c06f0ecd148e037879488ab1df441e414b83ee199a0a3c003028e10bc00082db06c1051e29181b500ca012c046848b0a5a125c0a380f308aa1e320a3c1470a4606d4032804b011a122c29684970006052421387750295109e02584550f2d0e160df83d08297000c0a48523036a0194025808d091614b424b87b3008a1e5c0a5834187420f320a5c1c30295011603280448297052400083d10efa211a0a4c2ff0606211a0a3c003000210bc1b08523036a0194025808d091214fc25a87c101e6051c02a848b0a5a13a410b800301520bd442482990296065c0cf880f012e02a40e841478f820f0c1458523036a0194025808d091214fc27884b5093e085c1fd83f50732051c4fa89e8828f0f0c1fa828b07f60e6410b81b500ca109c21883410b260e94157819d0d46066c1dd81430292051c1c287190a511f063ed87c1101d1f6e00187c10316213a3e0c523036a0194025808d091614b427484890a7e12d424f80030b261f04000842f06c21f6617a830310a91f0602587c08eef01bc21782fb0ecd148e00187710eee1f6417685228fb31ddc0de806500960234245852d092e1f5e22a87808f8f012c13787c70f9f00043e6c42f06c11f1e17a88010f830a6414647b3809611543bf477d885e0bfc1b041f5837a07d23bbc0030ee2201a3bac1c707a11dc60c587f68d4b06e43f141f580ca1f84022878083170c0c52c4045819207dc2a7400380060114352877501121a1441a40898112019410b818a811302bc05a80888317204c217898d0ee2216442082ed036e012c046848b0a5a13a43bb8055091a148426a8001037e002442881f508fe0e0c0c581f3048107d60df806f085e09b415d809703e91dde42c884105da012c3f8838705211dd602288028ee310bc4c6884105320ad442847638fe221641fd83f5086221041cc875d870e1a8a352c04510961a9441a80450d0b204c000843103821a1412746a58006011442c80f3100505f61e2817c8b0b00243e24573905e093c12e88208793000421887e70792)) (q (ReplayFast.packedGroup 6 0x61c25180bf101a05dc032804b011a122429f84f10fee10bc4c6880f000601941d282b1061e1b02043c00b000a2034180834080170014001842f07f60fd4145800b030e128c05f8399027a1f8a005c087142a0a640058065009600144fb808d091614b427484890a7e127c0018a4d02f5021e0018005010e03fc251842f0862293434c4087800a021c0bb80a900ca00040258431011a002c245852d095a061c12980bf03e6281c3f141878016001400185e1101505de19e81bb017d021e002800b010e03de0d987e2810f00040548431010e093c17e829f00ca1d9a043c00b05fa02a40028065009627dc07b808c80171fdc002c003000210bc0028055037e002c16d8087046e0f440bb823d05d2061c0fa41779506000c00081770efa0a4211bc08705b606fc14582e503ea002452c847a83eb148c424408785b60b7c17182dd0ccd002e0058005037e0154001806501de0004025843d087610bc218808703ea093c129825503e6092c1e884f304da06dc046848b0a5a125c11b80c1001202ac035857d02460e942a987c3022e1d62136c00110021edc3c080c1019202ac4c1806b022e1d32125c0650096022c04481b7011a122c2968497046e0bcc2734237809628c43c741f5810e002c00281bf00aa000c000811f07a208dc2f081f4846f20cc11e80c1001209b405541f5885e20040c3c0c10a11047e04585e110660bcc41740898112215417988468117200417987fc81130bdc180883e810f000404380890eca1f343424089810e002c0018065009603fc27987650d0a0bd417d8801109206dc04682b303ea1222043c00b000a06fc00180650002012c217808b07a2021c04684890a7e13c40c3811f06c2022208fc065009600140df808b07a2021c08f408b80160194025808b046e021c046824b10660bd441a424b891214fc278800b046e000c03284e501120bd417d87d90566212211bc30305ee2142045c00b0006022c04382b4830f1fec419823d00120acc418408b885e10c417b8075846e20ca005c075000a00040df843104a607cc22c8233001612441254075801600140df80650002012c03a8187011a122c296849701161dd414688350efa20ba136c26d10610a360018001085e10c40bb84270a460a3410b8695074a1152146c04b0fad05de21784311082200c42c898d042e05dc425408b80ca012c0058005037e01d40c3808d000610bc23f8357011501d6005800300ca012c14c8573070a021c04684890a7e13c403a87fb047a0acc291883080eb122c29684e9091214fc278849f0006019402580890a460a34258800d00e90226001806510b2200c04482b3109515ce005800300ca012c217847f010e0234244853f09e20d5c3fd823d056614a441845098afe02aa1abc48d0a421424001842f08621a641ab821706c61eda23fc00b070b0e1400242ad857e15e2005c005037e0004218800b04a611640f982ad08fe124427944e794621e2a248c06500961fe40db808d091614b424b8a310f0911fe1808820855b002c0028001037e10c412981f300ca012c14c80ff09e61d9434282fb055a06dc046848b0a5a13a424b847e856709bc159447f851a003413780e30f190ab63b4800481ff0ff41fa828b06060ce2005c00b055a000c21780ff01171fec417823d131a022a07fc2ad010e0194025808d091a1484284800b000610bc218835b0922200c17f87fc80170ab4043800300ca012c04682b5091214fc278800b106a08f417d883104de1d22005c005055a021c032804b011a123429084d5091614b427484890a7e12d424f82b5012e06fc02a800309ca085c07f800d001611fc0cb8383033e2062272c80305f612c6245852d09d21f1c3ff42b580ca012c08fc08d091a1484284811e855b000c217843106020ad4156882e85db0d8c17642b585fa0c0c032804b09620ad404687bd036a1eda258c00300ca012c15a808d05da0d8c41a81b510050bb621786f4856b00140df80f78546122c29684e9091214fc24f828f08fe03dc418400580020ffc1fa84310ae60012125c3d10479017e00081c10862093c12e87ba800b017c001842f000a296411e824b105e26343c8883084db10bc272857c849708f413687e6800b001402f88330fce000c21783fb07ea0bcc17b882f073204f411e405f80060004217805f05b60d841254291885e11ec15a883e849710bc1258a8310b20bb417484b10fb5092e16d8a5880bf017c00287cf000610bc1fd83f505ea0bfc18187d90e32092c3f7405f80ca012c02f8a59067a023424685210a12000c21784310922200c08fc00306b5017e0028003085e10c402f833d023e162c17982378d32085c400411f80ca012c046848d0a42142400183fb07ea0a2c1cc8593000610bc08f813d870e1bf208fc003085e10c4248880680bf02a4002806500960bf417b830110921fbc41f826f03720234245852d09d20a8c1494005827a047c3f3800500ca012c11b8a59067a017a136c42f07f60fd4145824b870e0e6437e42378006019417f830305f620bc11e8831070e09bc147874909ce07d629f84f0823f047c09ec2db05be0b8c16e8a59091d047e0018065009610bc09e8a59067a0234244848b0a7e14b424f84b509e2125c08f84270f662634022876f03e9047e52c806500960234245852d09d2047c3f580450f15) (ReplayFast.packedGroup 6 0x4004800500be000c02c405f800a000405980b50792118202cc00900de0004217843100ea017c0888023057602a416d82fd02ee051a004c00501ee000421881c504a6080c2188009000200141298059136100260b5800881bb10bc218806d000204440618021137e044c00281c504a607cc127825500aa012c005808b012e0b6c03389c1011a03743bd400388620714129820300061e8a07bc00507fe0fd407b814908c2054651785711449052605980030f3103de0028001085e0ffc1fa8431029206c4127825304aa07cc0a8806d137e044410581130186097407b808a82a310c400280010362093c0018a2d0f4105260a48005000605440bc83c709e505e60a482db142a00120a4c00302a201d4002805f028e07240444147885e10c403680010222030c4df8113000a012c127825304aa07cc0458067011a121c245853d0a5a129c24b813701b61dea02fc05f00eb1614002c00500ea202a06ec04b091614b424b871b01b501d60028075085e2634037800107ea10c41fe80dd00bd04f617e877481bb044401182bb05f60ce203ac075001210bc218806d00020444061800508c20b1c06e804b027a20f43c687ff00ce051c0468a83066a212a09ec075001210bc218806d00020444061800508c20b1c0258069027a023423d82e705d20cd442c413d800604f40a841478ed6122a06ec075000a11841638009085e10c403680010222030c145847b0006054402580dd00d2023409ec48b0a5a125c3e580df828e1e5a06ec04b0ffe1e3403389b68113203c3fb83a5103501d609e83cd00ea00141d04075827a1dd403a800508c2203c13782e500d21a94217843100da000408880c300960234244848b0a7e14b422b84970fee022406e877e811310bc218806d0002044406580c30096050c008802d0ed901d6002805f80061e82002c00302a20004025842f086205ec00287a5047a01b40888a210046017c03381b7074a20c44c682bb105e0b6c178807510660a64416405f8ff600160bd8001085e001402f81bf001614a4004405f800a000c000842f0862017c044806f131a0aec3d480230221022602f817b067a001400181510002012c2178431001201b4088801b0046030c0bc8089074a1fb441e878d028607dc0a480de811302243ff417980961e5c40387f5108e07dc0a181bb0293126429084af02fe0e0c14b4089885e10c403680010222030c0018151009601a417483a50fc21e040fb80db0932148424681790119017e002842f00020d843a8400b887a10ec217843100bd002600187d2800b05ec002800b058e02a4051817b011210bc218809d0002044401080c3137e044c16d8a5503e6052400480750f1e2004033854e8293025c054800302a2074c12a808b02920e943e041498f2e260c3e4408b8f02260c3db40898006054400087ad0f62002450d400b8006001400580a9013a05ec0a88001085e10c419e87510112052408880c301160e940be898d001220fa0bec17d00ea0bcc41e41498f5a0bcc3d4400b8006054417a87d905f621241d28800800b0b6c05480a3013a05ec000804b085e10c405a8005029207e4163800b02220084061818903f60a744c68a0d0f16019c0468a55091607cc22e41fb80060c1c0a883050722201442e83a5109907e6002817b067a07e20a4c00302a200040a4877d05f61ff41d2883c83f302d416d809d0002012c217843100160444061817d053a263450687eb0f16019c0fb89da82fb0b6c0018151009605f4033808d091614b424b81bb074a1fb40fa878c8377012c3cb81f50fe905f616d804b0ffe1f843c0806903ee02344ee8a048017000c0a8842f0f521ec44c68a1a800b02a4051809d02f60004217843102fa044401080cb058e002c0c483830ea20bec14c80b505b6012c00287ff0ee6019c016882c801710c404e842f0002044406183ff07ea083c3a882fb0015051e1d2878080170b1c05a82db0006054402581bb028e019c046848b0a5a125c005804b070e1e5c0fac1f701b506ee14583f507f60e6405a82db000a1fb40dd878c828f051c40341bb83ee19e20bec0b505b6000c0a8804b0f6206f44eb808d091614b4274817c82f7070c0b5c13d07a1021e21d842f087201b4035806f0e8e0b6415687aa80bf01b44df81110036032c02f80aa80eb02cc05a87c480bf02ec093405b85ee2962002c04b00d2119c1474003800a02cc3dc8003000a02cc02f400382f6000c00280af016a05ac03a842f010e1d4c11e89ab10620e942f7817b02d608f40018005015e02d403a8753135620c41d2842f00b61b020c3c7e7047a10bc1fd83f5073220bc1c386fa810f021c0bdc00502f302cc3db4075885e10c403a416b82d60bdc52c8461000905ae00280b5015e02b40018001085e10c440888330eb620040e1821700d615ac055813d860607ea021c20f02d6010a043c0030bc1002e4fd87f4800b002c0028003085e20440c3813d103605ec04381790fed05ee25187e3103610f421783fb07ea10e4218828b070e0e6437d86930fee0e940c9880f0c2a26ac0d5413d830e08cc005800510220f0c17b87948017000c21783ff07ea10c400582db05be0b8c16e81f9091e1a8c50a817b131a20c43f6813d0ee105ee16f82dd03f21ddc41e413d841e1e3407fc21703ee1982043c42f1011002e0058005010e)))) (q (q (q (ReplayFast.packedGroup 6 0x10c44df81110196049c05c8060801300240758038801f031406d4009801200a40078831103e03bc000873300aa02f43fd81bf00b2040452a83a5004208f425e80a70ee9003e00481bf00aa00a421e83ff07ea10dc21c800f04ce08240868a3f011306b402dc0bb03a5003e01480ef001e0404075800900021cdc3968089074a1d02007c009037e003c05e8058801f00240df802900021cdc0448741001e030402cc21103a5003e000872d074a0ba40da8723009a01a40df873900160234244853f096a13c402c810d033e06640078141055e1ca415f84710e390166246852109aa06d40f98255047d010e0008730801300a4021883100d203bc3c3808b07fe0fd4107810100121fec1d2823d00b620cc02c82dd011a122c2968497103e000439980e514d5010e01483ff07ea083c021843d086e025c13380dd008602f40614037806e038a06ec0bd087a10e40ea80dd0359030e036842f0862074c06180a51445038e036843d087610bc2188a4681bb00d405e8980818710f421d81d303aa02940d18127137d025e075804281170134027877e808703bc08080010e561cdc39181b903ee010c3a083a50e59010e034804f0002016c39c800b05ba0234245852d095a010c0bf81430e59010e0e182a2805300a4021808b038e0f3c1c687ae8113000439f805f837e0e341e740438086202c021805f101d021e16e82e910a9017e0148043007200ec02f805500c210bc049809706c1017e3fb80c31025010e02f80290002010c399405f80be000439b80430051017e014805f010e010e05e81bf0085021e000874101e61cb202fc05f005206fc50c407580021cfa02fc00100be1ccc41887fb106a02f419f8087047a0e9403a8751105d021e41a87bd00b60bb4419405f805206fc06e80bd0087074c05e81bf087a10dc21c82670086017c0d681d080bf02f402a89ac808701541088a3e8053010c01487a08087010c014880a808700a402183ff07ea083c21b843d04d210c40448a4d14c1011606481f48087268c014880f00521f8c014805f009e1a9421b843d04d2021c3fb82170f72010c078804501c604c4532878281c710c407140f187fe0fd421882a90d06083c5154045808a1e0a071c683054e0b4c33f4087887a10ec09187f7042e10c43dc874f022e16b2039c48d0119010e1ff83f50085017e02f80290fc5017e01480390d4a10bc02f807306060d82039c0b9009e01943fb8217028601cc244853f093e12d40cb819f13d6044c07e80f9019203c2039c81105ba023405b87b880bf0ffc1fa820f00e500e6000872e805300a401c89a3011500e602f87fb00be021c513823d067a00a43f384dd106200043998093013e0e9409783ed135a013c000873300ca1d4c058808d091214fc25a8061033200e40d087d480bf0ffc1fa805f0fda083c3c681f70ffe10c429540df809e299206ec00112fe17843964087934600a2039c43d087610e421882d90246037410b807301be07dc3f787b5010e1d2a06fc4310ef61e3c043874481bb20043db87e10e9a1e0415f811703ee167a043c117057e169a039c42f0862199433082a70cbd017e01480a714b20fd4049809f07fe083c02f80010e5a085c07b402993ae000421780870116037407f80290e6620c411e80bd074a01cc1b0807580021ccc1458057085e0adc0308037006a04943a185be80e70bfc03a402987fe0fd41078431042e00a43f6814b0f1900a61ff83f5041e002410b80f7017a00a409e81f701e61e5a014c217085e10c42af85610cc2199415480df074a0aac06487f5028601140718499092e1484296845f09721284008819701f200a4039819f022602043b040ff800203fc39980eb103d03fe1fa808707f60e6406e808b07fe083c218821701fe1fb43c6884f13ea07dc33140ff81ba021c04583ff07ea083c00489d714921f3417a8217085e10c407f86950cc20e9408f87f481ff085c07b80ff023e04f607987f4823f278c0a181f70f161dec3c7879701be0e1c05b847681ff025c051843b087210c433282a70cbe26b416c40f7800210c439587230eba1d0206ec08701160024000872d0ff61ffc3f08781100e014c05e82e9008a1edc05889ad0e99021e1ff83f5041e000421d84390386016c07f83ef0f4a1eac392879d0ef21eb402980bd03ee037418080ab00d603dc04340ff823e037402b828b06021df402d81c307fe0fd4107843b085e10e407f80bd015601ac16c813d10620adc41982ad0ea504f62178431042e15842b6856f0ad203c415381f70fd903fe1ff83f5041e000421784310e561c8c399897f01fd047e02d81c307fe0fd41078001087610bc21c872d0ff61ffc3f0878100a602f40fb80dd060202ac03585670aca03de16c82a70ac503761fa83fd03160ce2061c33f0bc1022e3cf83ee80eb01d414582f3011620c4177884a8117022c41a80f310b1022e217833f023e17843de823d06c60e94379407580ea20c410b84ea80eb01d441a8859042e0e943b14075867e17840c383a50479017e01d806080b320cc05b87bc8017000439380b70e71002600481b503661f9a004c19b0ff5001619f88288007070c0e94001800a002402f8059000204f42514001800a002402f8059000210c40e2825303e6093c12a806f085e000c4df811101ba002c08980c305fa022c0db84f28007) (ReplayFast.packedGroup 6 0x4e2143c3891469045e00f8013050e0ef414140f181e2160a015c11700550cce029805510e2028404881b910ea296c43940f180a60c4c078833308cb0fb443d43ef86d60eac0fc433381e2028c048831b06650cde1b781308667014c18980e9115107a60508091073e0efc0e840f181e203a418980a3012207a410ec31b11e107a618983ed073e015446f837f11b606342ae8991084905c600f801308260a1a078c31301e2015400f801b002600741f6882512da2544482892b12de0cdc19980b3050e036c1be8941080e19c423989d30f96038406481f303ee24540f4821d12cd036e1bf83ee8057018c0158079090211f450089df039201740b880da8233119448781191171119608d8115116d11860fb81b903a9093604f801b01fe0fa412640f18146027c029842f06c203c222fc531097e07aa22ec45d10ca0464443445d82360454431445b80a6221222cc053112d10d61158434874f0ee41d34457877e113a0bac67108e605d40e4445589b6096a229c05700aa252221dc055129510e61c381ea886f09541fe42ed84620bb221ac351020e0482213c4bf03d90ffe1a9828287fb028404881d287f30d442274349869228d21fac05500a622b44ac818d128d0fbe009801d02d10fb6051809106350c06200840502a50426180810887d308ac4be40658192045403240b981722602177c22705dd0f261dd82c0878f107420343c386d607ea136c41d04d90d2e1ef83e1069509b6192810b05ca0ce2042c44b0892048c090803d0109092e136824a86f310441bc417382e6254a1d3c15b042d0e8e0d8821e874305e42988424871b07b41c4c1c30a76107a15bc0d1056d0e1e0c584c2870b14c420f438183b207b21bdc15903b226521bcc4c102790dde29884bf02790d5e20b834d8816108215bc40b02f605ac0d882b6869708dc0f68349838614021a3c177031607ea04dc1ab0136023c0e9434586de101a1a1c42d02f107fe20b81fe829309bc0a44341863e108c19fc53109f2087a0ffc1ff083e11bc29d433d8a72108a198c31b05b10cbe0ed8984865b0c94086430588da08da15cc2b902d50c0e163821e828f10ac0bc404f809e04fc0a342e985d209bc1c3825285ff0d3c15942e780d20b9c0e442fd86d607e217cca5108450bde235853685eb050c03b851f08c50bce0dd817a8293052423a42f1809a26da152c2a508c50b9617c82e483ab278407041cf83aa02540e742ef8486077c08042ed86a601fc09342e584f20422144c41102ed0a06140801905110b760bb846b07b10b6e02082cf04e60a0a163c1b102f50afe27c851503f60fa410f42bb883a0ce215cc4fb046d0ade299823707be107a15ac10705670c9408842b18452113a157c23904b10ab60be83db083d0aae0ed821a84430c7c11042a98082020a14fc031009a02c414f800f0547274c23e429f823601da14bc0bd007700ec4c0429383ee036a060c0c103a5098e131844e851b077c4c54247848e02aa124c02b00b905461c78150829b0a343384137829a059206cc11301b101964fe8a6301f500a6064848108fa120c4ef8029030e036c032813703e6085412a8248852309c414342778902277c4fe427584ee069e13a8406807f00fc0d382d701090a3e02e828d88e6274c4fe428b82f606ec1b2426d834205ea134c31f043d083620e820e840b08141fc820c84cf09e41c4407b80c601ea02ec04b00b903e621483a680cb019407c40fb80ca03ea03bc06300ed094e028829282ff013c0bf40e1809a038203cc06300f1092e188897483df10440f741ed882207b20f8c41103e108fe2078330846f103c19741eb882207aa110c42b0685086e216821a843310b410c421f881e0cb210bc40d06f507ee206837683f310341bc41f58a6a145a0bcc54502f1052e296814a839314f41d141478a7a051a0e3c4e309c1070e27184c68377144c28841b58a2614120d8c51309fd068628984f68337144c25241998a4a13d20cbc52509dd062e29285188313136428641878a4212aa0a4c53f029105f62a6843482f7152c21a41798a8610d20bbc549086905ae2a3843480231194008415188be00420a5c45b0021052622b8010828f114c00840978166012c04b40db809a036a09ec4111451021603580848263104c1c0412f80de0ae2092c0550311047e2188220822310bc1a3410f885e0d22086c42f0695042e21783448213015c14b408380d6020a040c06b01010406218821e81ff01b408540fd80da042207bc06d021d03ce217834c800b0a7400240f180021cea073c0010e6d0396000873481c7000439640dd80021ca2061c0010e4502fe000871e812f280c02e408d833e0592045c3c103510116022879b026d0116027804480c30dfc142405988e614f424987ca80870d84192834a8073142c26b4037895a14b4269400580120ffc1fa8151007200140048a3d008600d44cf899b00c1001604583ef00120704218803904a604b451e843d087610bc0918037000a01642df4005801210c4129812d000900de000897f006d022e01c8009147a07042188253014e1fe41d283d1017d0166073874280730ffc1fa820b001210c40e0825d0b0e093a01bc0010e4e0fbc21e843b085e048c38e81170b7d00a629e849c801300240218029006e014c01c809300c100e6014803700a601b421e843b085e)) (q (ReplayFast.packedGroup 6 0x31405180a100a60124449845900d209bc06d888b006604fc00884ed05d2094c44c838307a500fe029801f002601741f68895008a00fa03cc2f306d101761f6801d02e2014c4368061114600bc4564059803e004c141801f01460b240b8818705960b340ba800100a6223416782bd0002014c4348007007f031408d827701690076050809f14260022000c3ed00360a640038001030e01540b8805d0102007401f80d912b100fe059829902e200fc03c8059000219c404b407981660a6401680c507ea0a3a01fc29902e2000404880db007e25940d180c8803b0a6403c801d01b6233200ec11b016600b4009801d01e212544f9808d00ed01e614c80c500aa037c05f895900f2251a06fc0b30532015445f814d117902fe14c8171000202fc06cc02f087502fe14c81710002031403c8097805e24ea040c29902e2031402a891f126a020445d80db00f2246a040c00100520b5c0ba892480f302bc0a6405d800e006c14c802d018a0154024801f0026017448f893500c2036c14188bb12360b2c03180af0ce204fc0a4893280bb006c14c8007018a01843e5801f00260a0c15e80b3005a015424a838f13e611e4039805d117e23340c680db1179018600f801305aa0a0a01cc239084900a600f80130505006e05f800700ae01540148929123a248c00d81d10072068c48c818d0122015c0518559062e156c186892e807307440d280570f7e014c07282d502e9006e02b802d003e004c45c80af003600e42408079008b0af4141403980ae22e40578055123a2804338891901b624c200dc057117223d40628055123a028404f80910036044c08c80fd042a018449681b903ee0a4c24d80390476095402240618036027c07e82150142024402b825d008b248453a805500ae24740a181b3015e007c0098463096e12ec50084850ce201ec48c82bd00c224c2014c3ed010200a402b8961017e001c059802d062604e42548a0100ba036402b80db12c500a60c38029000e03440508091003e004c022825d039a0bb41414045800e02fc0408029012e037c06284370089025e02b805301ca015400f80130fd2025c4ab40df80ae014c072801f00261e24484809787fe00ba022c02d00ae260c04b81f7031a25cc06d8942805302041f680bf000e02cc068805700aa014c07680e10312255448389170052095412e804512e100a602b8907005a016402b890700aa255405980a1013e02443388945039a068c0cf88c912be01dc06f802912e1038605f80070312006c04f80fd042a015c02a895501c206cc4af40e180ae241c02a8955016600b4009801d00b219c44a28165033e068c46482f512bd0166062805881030fb405f80070166027c048805700aa006c00981130236045407089551192245c04080fd033e085407f83cb128a257c338813f03660a9207fc05712c10386003811b0226015c02980e50122004c0708789120622cc484808305aa00bc47e40e18036044c04f8007032203fc02b805501c2253c4ab805700aa014c072816f0fd200bc4a440e1800e027c089801b032203fc08d805700a6039407088c711961d540b7802f118105be00f8013069e0a0a070c09f003603fc05f8053000e03440488013010602041e080e101da0d3c02b805301ca05c40ba40e182de024400980e082df072404f801b01fa085402b81e9061605ba0f4c06700d225720e4c0570366256a0b7c091002602040cf80c5016600b402b80490392295c4ed847313da01740b7846312b5064608a811300ae014c072809100261e9c08c891301060b5416b8175122106261898554830f001c068805301d903c606287ca81b3015c229818d12710326050809101b2073205fc05300ae22040038891018a27f44ef84a907da22ac05b83130272044c08d886b00a6015c04880130102067c45080b700a6015c44080c513fa277c254849513da015444e809f0036019c0d9814305e2118c1848215027203f408a888880e7046c03940b5806201ce0588078801b14dc2124007803e004c141800701d20032017c1e902e900360398053017e03c401782eb000e05c405a80c907da003445882d505ae05d4471400d80a602fc0b883ed11c607a4006817587fa03661328262801b015446f88d1057a027c024801b06a60d3c07f88d7001a234a064c0a30122087205ac05308c901ce078802f05d6001c029829900e60d8c437407380a602d418a8072816b018c034885f059e21e2039c333009203640c8402f800e03c402b83ed005e23b4189805700a621dc47780c905c2233c02a88dd003e004c46a8073050a0dfc2a888d9031a269a039c05700a621dc06480b500aa23740248073115e0b3c47582e708e6036c33888d880e7015c029887701920b8405a804900c601cc0c3813b086e2382070c2cf0105032602a805711ba06e447088e904ba0ff2017c0e9000d00ae02b840107ee0ce2006c0b30055001e1f6805301e2015402480c905d60624454890512a225bc06d8941125600bc0c680b300ba11cc4e389d301c21f2c003800d02ea094a0c4c0f10192014c14c888f06c6160a06cc18906b10326078805711ce25a4494836300a6015c45380d9125100ae064802a842f0e1c10b41d1814202440e84005800a039a1c4c10703be047a06cc0130166015c02a801b053225ac4a780db127e19c423c818701b2) (ReplayFast.packedGroup 6 0x6740da82f90c5506d609b82d5016606d40f282f90c49079618f817304d20a9c0d8833d0c5d06d609b82f90c4d0676082802b012e04dc16a80b314a2108c31441758c5a193c31f83410c89041604b802b020905ce186821f0582066427e414988520992082c10502920a4c1318702829308740a4416589f209a20a4c08f04ca098c3394105820a1bc404782650cdd041608283bb075a183a082c6c9075e182204bc0970056190c059813705aa077c21881790a620524082864a829304dc1314105933205c40828646826f052416685fc812f00ac04b86f104560a4c20882b102f606d40ef898b01de1c0c11086df054e1c52024c2430091005e00b80250505041618e8102812f00ac04b808f0822087421083df02e1040e2098174812f023c208802b0d9a087437186bf0dce184c377817b061a0a9c165408f885209d2046c2ad038607ac1f383e1084101ce21584290dc100ae015822b06a601cc192810d05b6048a039c3bd06a6023c015822b055e09fc09b813104fa0e7420c812101a2025c18e807304a60ac4046840f05710236046864080e70d4c1de822b00560abc047827f026e09f4098839d0832025c18e81fd005609f40394097882610c4142823880e709fc1de8353011e08ac04b81e7131500ae16c810705de00ac32e80730c8500ae083802b04a60ac4378819d0e0500ae1de82d9020e09fc015810305de04c411581650a8209140b9827704be041420882d7083e14c427c8269043e0a941f28420820b04140b9c419072e0e5414a83d0820b19bc2f681730dd901ce039853109f209a4326410382060e74015822b00da09f420c810504721014080408d88221b9404686bc805b0ea4016416582ca0794080410384fa0b64121802b020a01b41ce841904720c740818643043e06c429c80730cb9040e13e806d073a106401581050472040c18e810703fa0ac4129817083fb0cfc212410384ee0b64130825f048608cc13e806d073a1064015810504720dfc04b82c9060205b449b81030bd605643084103884a14bc264866f03b2105c0fe402b820a040c083806d06e60dc44c4802b05910b662288276855f100c4c5408f80d601bc047809d066108e620982af0472262402a805701420f441cc42d7882e105433c42d5885610a4324402b86c200aa168c40b07410b361dd8638859706841e442c98456079c01381051315079e0f281e7004d0b1e1b98152856b10444c242b1885610a437f42ad8a760ab2145c31105150abe209843103ca0dcc203424d87520932152c3a9076a185a129c3a904a50a4e14983ad075e1832149c61f07761b6a10ec3a90439012620e8048851f05640f5428583ce101a096c12d044509de20983bd034509d6215870084df0344090426b82b20532132c4170239098e215819c84ab050c2e84253876a187a126c3b50c4108ee0e48120847310c401381e5003908761d983b50c1507de20b867a825f09cc09741ef846606ca0f4c13306cd075631083b90e1907460af815d0ba90736214816a839303441c041b388d2107a0d7c3a30a3506964c383c28313070c0c441a388620fa20cec31f02e106460ad897883130f840f5418782ba175a0bac41d068905c6207830282330464211416f82be05360ec81ea82930ebc1d685fa823f089c0ef8243023d050e06a8080827705742fc40818696020209cc3eb046d049e26281c3036205f41f28236823b1044210411b858e08fa08cc1d908bd045e21882b0800300042bb41138252093a084c3b1074103fe0ec81ee81e3040c09140e588520db420a826b070903862168411065d020620f8531097e13e404040df88be109206dc31300f103664c981f081930c9c20340c581aa16fa05fc25b0472107a05cc1cb035d02de1d4808c816b0abc21140b38816103c32040a3809a075204bc0010ae90246099811c811b0c4c16e4081846e0fac0f6407b87621c2a039c4230c61018e214865a80c30ec41d48652806300c4039405d86a20ad2007c04d001d0166057807a809f10bc21880f7004626f4053819d0252002201ac035017101260ef8206808b0ec40fd403f87b20bdc212402f87520ecc1d886d4805b0ed43074029817a074a00ec40704ea0dd4013401b87160422009c3cd01520f3a003c3b703f5000602980010036001c43e80a301220c6c14c88f6800f014c00080c3030e006c0038013005a0a640b88029003a00fc1f6802f121900fe0b8805301861124220834f049a0b4415e805511f6243445a88f30596036c0318073018e242c02488f8803b00a403080a301220c6c0b8829900a6030c16b801c805f00bc47f4013803e004c14180070002014c0228861023600fc06880a30122013c0c4831b1105013e1a98126808b014c00087210186061c030845b005e21fa01fc1870002006c01f80530002061c43f844d088e112c02980c302e900fe22684470896014c061829907da00760ba88fe80230c7410f4001800e061c029801f002600040b88059003a00fc0088071008a1124220816f050609341a9845d0311012623e826f009d011600381870002016401f801100e20c1c00f80130506045c16c4011830e000402c801d02e20154029801110ce227c030802f1135004600d8007030e000402c803f05be03140248011016e0c4c4fe85510b02277c23084a9027611a4212401185be))) (q (q (ReplayFast.packedGroup 6 0x26200cc403015500561d486c8801f00840078335089a08a4118835500ca0ecc19281e5067608b400a80eb0096006400d801f00620dbc0008120806301542d885d10b5a16442de859b0b8e16d42e6855703b60204212822101ca037c01980d30a6214e409a832102ae133c0dd814b06ca1284184803113ca0654155405580aa1ab40a1863480ab00940f4850f00a314cc21240258ca2050c373401f845a08a4118800f06aa19742e9801f0d5228d4011c0d50de1007e26281bb0e0e07a435a401b80361b7a00cc325046208a42268025003e008c00c81a501ed006e00d863c802b003c226822904620d7c032841d07660c940f2822d088e10f402a8015080603341968273024218f400d86890b72097c365401b8b76050c3664015820602aa007c021002a0c94226810b00ca08c411482b3057609e402b841d03e60ecc0f2822d033e01441308205041e006c201809f019a04840528093014e074c0748041001e0f54462890111ca0a7c493400f91fe238c461800f12490146192844d02160aec13c805703ca10f4225805102060cdc0b1809e80a31134136402184620ec41d48114802b019419282310452113415982bb01de042c20e822d088e10f41198a11022604a40e280cd01fa082c0108015013a099c03080eb02d2014405a823909a214cc212807b075617ca05ac5dd0756177a04ec447045211341598231025203340da836f04d901961188229045a0a8c14380b500ca08d42d2809d01aa020433e406584b20a1c11880650dce04cc2de406584b202d4143822904620a8c19d806501aa04cc040870680cb076c2e985a5010207fc211806502a109661148231054602d40ed8287064a113412c84db09be12fc26781bb03da08e4077811106aa0d9c156c6e701aa171a05ac631050e08a411882a3046a197405a859b02661942143c22d0c6a08b435a822d045208c415182870b3a050c3344287882e075414342a38c660a662d6869102861aa2149c3a90526196a14ac3a90cb50a4e2d580d50d190a4637581430b9504562e4865b0e16050c37440f781ee043205cc22f017100c608a8030824f103c09341b5885e06d20d1c02b0782068a0a8c531099e05420a9c18302a50a361da816a850b104c22b427781aa08fa104c713078a1c520eac6ad01aa16c2095c067133902ae104820b038a02aa03cc3b300f102360ed808c816f10a405b4121882609fc0ea40f781fa03dc095810a807b048c01e812083f705ac1f181fa84eb0edc1d6870c84df0f6c168426187220b9212fc0d5069208fa103c4c104d5053e20183f7040d04be167812e817b285c0d640ab829e0492029c053017a02aa128c1590cad04e633b86b1046a1a82021c361008602aa066c0cd01f902763378691046a1ab204cc0d502720ad2021c42f013a0264037806d0085093e035843f088606b205dc06d03be0892041c1ad0176020a0f5c42907520d320a2c73d028a214a02cca3900b1011e14c80471085051614c8842827f04fc0a281ea8437104c1cf411f820e047a023c047043504161d581048437104c148419383b6064c10d424b846a095a10cc2bf070904c61df8130814302840134051914a25340c6893c8097012c026805111010806207817882bf17cc2ec815f0ba907760ac815b0ca9029e04980a7063105460ee821881f7080407d804d02a1025e1138111021a0bec04b822281f727f410040c787520ecc2f24031818e03ea007c0310546003a123c3b3049504d629d81c7026a096a11dc0d5070108e60ed82188443263c4cc4217860a107a0fcc2290201046e207811a83df0ea41d986da817301f405c41e580da01bc08640a1813e02820c8c1910d69069e20e81a683c707bc10641d7885a10a435341a580de06920eac42f013e06d619283c68087010c08741a584e6009a0cec1c50249064635482350cf903260ac813c81431074064409f83c2064202ac0550142027a072c40b01c906460f18026830f107419381e3080d05d6348813d0c85027e04f824f0409052603e812282130ecc1a64097848a091a046c21703d5021621486ee805700ac04b870d010a025c01581090816195c30e808d02b217d2084c3af0c39025e0848097010a05240ef862102be046433d41498cb6025e0ba80850212077c0eb80970292180a04bc3ab012d05d6300810903be18c4042841702ea176a0a4c3ab029105d61b583ab0321003600681f8821302142058175011e04220bac22b02e9021601580850e1d05d6083898a810b188c38a8175026e19740af808482eb0ee41d5861e801b062c006417382be061c3004079862201e2042c40d010904b61d481d4820b10a40d2409782be10e417e4095854e0b02042c98707dd01c61da83d6805701c432e822b012e041c015807106a2018c10e812d0c8501c60158097010a1c1c09b8411043a08ac083835102f6068436f831102460c94038810d053a0b0a042c097010a00ac1158107023e08741a88095020a10a4096c2b7024104161158107023e0d440fb867b03b209bc1c6409588221bbc214816b132608ec33740858056025c02e8413045610c41a88451089e041c0968105010a02541288222826f10a438a41058456041c14640b3885205e204bc02b020a04dc04b8175016618ec31b86410c96196418f82a702e502ce082802b012e05d409b82d50166) (ReplayFast.packedGroup 6 0xd32013c16302c2009a022c36b12ee140c0fa8044809f02a434e4041833a040201fc41304fa09fc1be804e801f0584007403b84fa09fc04f4021839e0e7c49e40178762102c04d83dd07b60d1a007c37501a500361d9828a800f005c0008021001e057400386dd06d60eac006400782ba09d4003836b0019001e00386ee8043000436b80b504ea0b4200bc65b0002008432b400f8bda001c2f340038fba1fcc0c6873c800300ec1b7803f077e005c000800f083606b40208283010606a4138807d03a6000c0c28398807f016401d8001043a0dbc20984250a6213e401f809105a206d40ef80b68077005c01d845100b208c407e84250a6213e404782d1019e105400a826903d60ecc3674059843a036a02ac055017d00ee01d8015052a033c0a18415076607ac2db403f81320b44215842905aa0314039403b84de0d34214806304aa021200cc40107f6006200bc059018e005c00081cb007600fc10880ec807f075c06882d1002a020414a401781720004063822f0862077c121801702060c74212853109f2087c00a803f01420c3c3664017877e005c05f839d026208440a740b980b2031c1df822d0171036e01580ea80b30164063c00105de031a069c1e102a5031e10e80ea80b30efc02c40b983960aa40d64001800203d406d82d0800302e400084170816107c29880c702f210ac21485ee812f0ea404b40018002049c01580b9082e087406f834c817302e420b8135083e14c427c82690da2023c08440b981a6000609384170816107c299809d0002075c0b583a907661b7204bc3b30d0d00061a883bf017208c407e824f020e005c01e8001012d034e094841706f604a40a4821d01a609920a4c02b024f049c07a81490cda10a416840f5875203d20a4c1490286018c1684149824e168c2cf85a107520c4401f4127882e049c09ac0150291049e20b841f0a6212fc094823b006604a420b841f0a6212fc11d85bb0252105c20f8531097e08ec29b846b0a66102c0e681270b8504a632d83a9082e018c1a64059845a06a200fc059003d01560c0805480f70ea403d4121876a0ec430d4083810606a2089c6d3022504761e2870882271ae418886c281fb10bc1a8828481eb0ecc335409d813a015c33d409d81fa045404e865b082e107c29884bf0a76071c07a860704d6178a07ec115013a196c20b841f0a6212fc01580a504d603f408a809d0cb6105c20f8531097e0294135858e81fb08ec2f440e58b5e050c35540a58b2a050c307409b883e14c4299851501f901ae035809a813b027408a84170cb607641c68a4b0ba1027608a8417083e14c425f809d014a196a04ec1150252105c20f853b038e039408986c904960d04343809d0d9d044e1d9811c81cb04540948417083e14c425f812101ca1b2420b841f0a76071c1a0824b026903960948115023a105c20f8531097e048407283b7082e107c29d81c704961a7c21a834102250526042834c823b045420b841f0a6212fc090865b082e047209ac113086a1a1a08ec11d03ae10d40474129822a1aca093c31107660f62092c06b0359048e0aa8118813b0efc209809c8243072432d411588520ea41ab40f58242045413580f48243092c2ef40e581ca1ba2059c3a90165045620b81b2813b114404e40578852015a089c6f7000e1b3a04ec4310139042e1168148820b10441a140fd881a07ea04bc1e5012d03de216837881eb08d4302409985a2026403940eb83ae0b42074c2a7048d03961db86c881bf10b421485de81b710a433d409181220f9410f40d3885a10a4302401587660052067c3a907661b62066c4290bed02fe09281bf035102de2168690809f027c0138061064e013c06740b588521c32050c0a10d6d02be11880ab80fe0d4c09140a58702034417640898462029202ac08903510006000805480c3000403040438002010a04bc001012d027e000809e814f00040f3401d80020072013c001004d02460b883df0699001e04883dd07be06bc00340a5878201fc0d640a186221aea04ec22b07f102661ed83e5042d024e115838881230edc10c4065824e07b41f383eb057101860d380a080ab0cac194802680730ddc20f4025844e0402011c1730bb6056c4e74021881a0412007c0210cba08b401086b5004600840078025045200e434d86970d1e04cc22a831f09f208da01cca35098a066c01c80f50e0500e60488706804700840118025804208c42e282310042166420885b3016e173a010c021004a00e451a81c30a76109201cc021045200e401280810d1500e6010802500aa08c411480810b5204cc01c405584520084012822d01021a0201cc25b017e136c1f08426804308a4319800f004a0084322863f063e08dc0d8853908490086007864d045a009401c80550266008202ac9970336137c12d8634807308c42cd402580aa08c401c80250b2d00e611680550c6a015411880390b35015602a8231045a075202ac00f0462018406a80550b81018611885bd007208c4156405787520b4202ac31f03f900e6099803904b5012e1d4820080670ecc2dd4021845a18d200fc0af0491003e114800f004210942988031045208c414c800f003d00c620583430c65008611682290462003c32e84110ba61c1c35a86a90d8e04cc21680da803f10b4168401b803603541f3812703d9006e208817b0362)) (q (ReplayFast.packedGroup 6 0x1d2003c0010c45001632e8001800e00040058057002605540fb865b083e14c425f8059023207c433680f501aa009c2d1400180020bbc0044001800a001c00484250a62000400f81d7097e102c0168179077e0054059868d0af604f451a815501a20844007841b066e00ec01f81830415003e0048011000d00160258007001210942988001003e050c0eb84bf0816003c1de808102f20a4c09e80c902aa005c116827f024a0014008c06904220062002c005084a14c427c836f0836014c01d80110039003e20580248003002410884250a62001c205802f011e00040078031011e008a007c009045e001c01581df00aa01040244001800e0004007802a800300dc212853109f212fc000815504d205d2000c08f084a14c40038001004e013a017c009000e047c0eb84250a62102c0178031849a05e2017c11f03ae008e2128531097e102c01380830001007e14a80308013001c228800b077e007c00484250a62102c0388179069e01440eb401f8016001c14a80230752007c072402387521c141d484250a76071c12d80070016007c09985d0803f0ecc1d480270db9005e20580b30149002e2128531097e012c205824d0015002621280090a61002e0bc83e7085218841478062801300040aa8084800f007c003801700d5001e00b870d0752195c0058007084a047c01c8530800f0d4400b8657001619dc01184230a6212fc003807f00b61a840838033005e0bfa003c017000e0554004402f806a021a005c00b005e005c033806b806e1c341d4807c80cf0274212853b038e14c425f80170d62195c12b805b0466024c350402f884a14c400b80b5005d012e2f680cd009617da004c0090ced018634780e10c8101561df822903be058416382ef00a9011e03080470e1d018621486f1081e009c2e983a90cba05f40e182ef047619f2023c65d075610a4048813b008d016e09e81550111000e00181a280a7000c0c340518006045a00ec0030039011e1f787148027004c0008047004e00ac0eb824d05a100b60168178809f13e4205806102f1011e0458047009e10a4025c425009614c2027c66f01160454023c65b0dde07dc20f852f099214dc0cb853109f2050c2d1858f03b2170c10f823f06260464191832101ae0a6c0ab818d00a100e608286a0802700e400940238cee008c08c40398072007e00f8017052100e600f80170cee109429884bf00721bac17680af02ca034401b8a35020e1a8201cc4250a6213e425f8417000e055401c80ff0d42034421a86eb04d200da019c22b01e100a6187808a804b00cc0bc401f802e195a001c413073e205410d801f00060844415401f8826009400b86570cee048c00f8025002e104c33b84230a6212fc32b86eb0476172c0448006804b104c012839f10550096209870f076219742fc815d00060fcc12e8025011a1aa200fc01f005219742fc867d0c4605bc261818b074d00a6209816700e61c5c09084090be6195430d82070ce9007e2098013802e19dc01180098232195a001c01f0012004c0278445088e01ac53c81c100a6030402d80bd0005007e0048213103a004c20983f303f2064400b81388027084c209816700461f42004c3f3001207040df820c801307cc00980c103a6016c01480ad0006022c10d8853028a20ac1c9820310b620dc3c982e3037a019a001c4130016067c045839f10a61d7c39e80470006002400f401388260e6c04b80130412216a04bc01310b6025c3888413002e047204bc3c50826005c3864095820e00da048c18b0511022e36380570d89021e08383510042042c0214085881605e4219842900b2196a041c15502f20a5409e8096805f102c017817880d30e740984061854a09a4016400f801e0dbc0ef80bb0862104c034806080fb01f4212406d876a01b2038c4250a62102c047817880d3058c13f800080b301641ed83e71329014602880fa80cf014405140378e0600dc00b86f8806f1c0c2128531097e00dc0338155029a1932033c0370be21c0c2128531097e0004326826b010500de381864d006e17040a186e2806f1c0c0338001006e1bf4212853708d6009c30c89f100e1019e38184250a6212fc3268155027a1a6401b86fd0ce60bbc35785f10e06109429b84b3031e05b43398531097e04f434c81df082a078a01bc673070617c438184250a6212fc01b80690c9a000437181430b82009c30c82ef00cd00de357864d0be21c0c212853b038e14dc2598531097e095c01b815502b20004041c6190dc6009c0a185c0806f063c09e813f0372090401b817e80d3055438184250a6212fc326813d05de1a62033c0c90d3101462c4858d00ce014428e406788521634205806900ce0ea407c83dd084101f6298840b028d01ee053822480eb01ec0f7802704a501b60ac80f680330fdc1f8801880bf0eb404a405d853a091a026c411051a056406c4023804617d4128861c806b0d7402e4021844e0914111400b8016073c1cf8817025a0b42005c16700e60082004c2bd050100161df8005001200d403a4009887a01d414b81aa800b10f421783bf033e0dfc0d6808b025e0b4c14b8009000a038c07380dd001608cc02f8141010e08f406183a5036e0134095402785da08c405580cb00da022413e802680cb103c032407382be01cc0ee81d10bfd01ce2f981dd0c350166205817d0312) (ReplayFast.packedGroup 4 0xa000400380030531001e007801c8003085400180090001000e0038003002a00640038411003e03dc02080270022004c00b8029001a002a000c01f00ca0002003c01d000e00640368014801b10b426584cd02d613ec0bb819904c601e4006811b04ee091c162817101620d5406b829d05420d6c18e8507006a27cc077819300ed003e0028003001e004400d801f8752002a00ec02b000e001400e8019009a002602280108007000c00b801300120094206801f004200bc00e802d00ba00e2010c0030026002c00b82a7001200942158017081a091a00fc09501de000c00480250016005c01f80108007000c228802300150026013800b000a10a42088009002603a400b4009801208ac218802f08a20a12004c009012a00bc01b8021021600c401980428013009c00f800b0012005c02f81a10a4e0f6201bc02f012a08ac01d803700de09ec01e807a80770254017803a808b001406a800e808300940ae8004807f0c7c0224037822200da01dc10f006d00e60868036806b03cc01b403386ba00da018c35f006d00be1a88036805b0c9401b400180020182012c0010e1d008e0008046803f0004089401d800204da00cc0010bf1005e00086de802b0004354401380021c1a008c0010de1003e00085d28017000438a40098002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19228 : (runProg 6 (evenMask 217) (s19228,get4 s19228 0) p19228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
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
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  intro h15 h24 h28 h30 h46 h52 h56 h63 h64 h75 h76 h80 h84 h85 h90 h98 h107 h108 h117 h120 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s19228 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6476 u85 85),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1365 u28 28),(R u121 Z2961 121),(R (R (R Z5207 u63 63) u90 90) u127 127)⟩,⟨⟨Z294,(R Z6757 u75 75),Z294,Z294⟩,(R (R (R u98 Z1759 98) u100 100) u106 106),Z3375,(R Z5511 u106 106)⟩,⟨⟨Z626,(R (R Z7247 u24 24) u75 75),Z626,Z626⟩,(R u71 Z2022 71),Z3715,(R (R (R Z5834 u63 63) u117 117) u127 127)⟩,⟨Z954,Z2608,(R (R Z4666 u112 112) u124 124),(R (R Z6188 u75 75) u85 85)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6544 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1496,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z5309 u63 63) u117 117) u127 127)⟩,⟨⟨(R u71 Z328 71),(R Z6822 u85 85),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1874,Z3445,(R (R Z5576 u63 63) u127 127)⟩,⟨⟨(R Z701 u80 80),(R (R Z7427 u80 80) u85 85),(R Z701 u80 80),(R Z701 u80 80)⟩,(R u57 Z2091 57),Z3823,(R Z5962 u75 75)⟩,⟨Z1082,Z2723,(R Z4959 u112 112),(R Z6252 u24 24)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z6644,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R (R Z1579 u15 15) u63 63),(R u126 Z3202 126),(R (R (R Z5380 u90 90) u106 106) u124 124)⟩,⟨⟨(R u71 Z370 71),(R Z6985 u24 24),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1945 u34 34) u46 46),Z3566,(R (R Z5683 u100 100) u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z7526 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2313,Z3873,Z6028⟩,⟨(R u71 Z1163 71),(R u126 Z2818 126),(R (R Z5035 u63 63) u127 127),(R Z6324 u80 80)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z6714 u75 75),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1641,Z3324,Z5423⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u43 43),(R Z7121 u24 24),(R (R (R Z518 u12 12) u15 15) u43 43),(R (R (R Z518 u12 12) u15 15) u43 43)⟩,(R u7 Z1986 7),Z3619,(R (R Z5764 u106 106) u117 117)⟩,⟨⟨Z897,(R Z7713 u24 24),Z897,Z897⟩,(R (R Z2451 u112 112) u127 127),Z4316,Z6100⟩,⟨(R u121 Z1276 121),(R u57 Z2941 57),(R (R (R Z5114 u63 63) u84 84) u127 127),(R Z6404 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z6496 u24 24) u28 28),(R u1 Z13 1),(R u1 Z13 1)⟩,(R Z1390 u75 75),Z2965,(R Z5258 u106 106)⟩,⟨⟨(R u7 Z305 7),Z6772,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R u98 Z1764 98) u100 100) u106 106),Z3384,(R Z5540 u124 124)⟩,⟨⟨Z646,(R (R Z7276 u52 52) u75 75),Z646,Z646⟩,Z2035,Z3754,(R (R Z5856 u63 63) u127 127)⟩,⟨(R Z966 u84 84),Z2642,(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z6206 u75 75)⟩⟩,⟨⟨⟨Z35,(R Z6560 u28 28),Z35,Z35⟩,(R u126 Z1535 126),(R u62 (R u57 Z3129 57) 62),(R (R Z5317 u90 90) u106 106)⟩,⟨⟨(R u71 Z332 71),(R Z6843 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1885,Z3471,(R (R (R Z5586 u63 63) u124 124) u127 127)⟩,⟨⟨(R u71 Z745 71),(R (R Z7446 u28 28) u80 80),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u121 Z2126 121),Z3833,Z5976⟩,⟨(R Z1124 u85 85),(R u62 (R u56 Z2774 56) 62),(R Z4969 u106 106),Z6268⟩⟩,⟨⟨⟨Z88,Z6656,Z88,Z88⟩,Z1600,(R u126 Z3207 126),(R (R Z5393 u90 90) u117 117)⟩,⟨⟨(R u1 Z398 1),Z7017,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1954,Z3572,(R (R Z5713 u106 106) u117 117)⟩,⟨⟨(R u1 Z830 1),(R Z7581 u24 24),(R u1 Z830 1),(R u1 Z830 1)⟩,Z2345,Z3877,(R Z6044 u80 80)⟩,⟨(R u71 Z1175 71),Z2837,(R Z5043 u117 117),(R Z6348 u80 80)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6720 u24 24),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1656 u80 80),Z3333,(R Z5433 u106 106)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z7138,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,(R u7 Z1993 7),Z3645,(R (R Z5775 u106 106) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7749 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z4380,Z6120⟩,⟨(R Z1282 u90 90),(R u57 Z2945 57),(R (R (R Z5153 u84 84) u106 106) u117 117),Z6422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6516 u24 24),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u76 Z1426 76),(R u62 (R u57 Z2972 57) 62),(R (R Z5275 u106 106) u124 124)⟩,⟨⟨(R u71 Z319 71),(R Z6786 u80 80),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1790 u43 43),Z3390,(R (R (R Z5550 u63 63) u106 106) u127 127)⟩,⟨⟨Z651,(R Z7346 u24 24),Z651,Z651⟩,(R u56 Z2044 56),Z3762,(R (R (R Z5865 u63 63) u117 117) u127 127)⟩,⟨Z1027,Z2649,(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z6224 u75 75)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6580,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u126 Z1546 126),(R u126 (R u121 Z3157 121) 126),(R (R (R Z5326 u63 63) u90 90) u127 127)⟩,⟨⟨(R u7 Z336 7),Z6896,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1895,Z3505,(R (R Z5642 u63 63) u127 127)⟩,⟨⟨Z772,(R (R Z7472 u52 52) u80 80),Z772,Z772⟩,(R (R (R Z2162 u34 34) u44 44) u46 46),Z3859,(R Z5992 u28 28)⟩,⟨Z1129,(R u62 (R u56 Z2783 56) 62),(R (R Z4990 u63 63) u127 127),Z6292⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6680,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1604 u127 127),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R (R (R Z5402 u63 63) u90 90) u112 112) u127 127)⟩,⟨⟨Z440,(R Z7048 u75 75),Z440,Z440⟩,(R u98 Z1961 98),Z3593,(R (R Z5731 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),(R Z7592 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u126 Z2384 126),(R Z3947 u112 112),(R Z6064 u28 28)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z6362 u28 28)⟩⟩,⟨⟨⟨Z247,Z6735,Z247,Z247⟩,(R u98 (R u65 Z1689 65) 98),Z3341,(R Z5484 u117 117)⟩,⟨⟨Z605,(R Z7165 u52 52),Z605,Z605⟩,(R u71 Z2007 71),Z3663,(R (R (R (R Z5788 u63 63) u106 106) u124 124) u127 127)⟩,⟨⟨Z922,Z7777,Z922,Z922⟩,(R u121 Z2541 121),(R (R Z4418 u63 63) u127 127),Z6144⟩,⟨(R (R Z1314 u28 28) u30 30),(R u121 Z2951 121),(R (R (R Z5171 u63 63) u84 84) u127 127),Z6440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6528 u24 24) u52 52),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1470 u30 30),(R u121 (R u107 Z3058 107) 121),(R (R Z5291 u63 63) u127 127)⟩,⟨⟨(R u71 Z324 71),(R Z6792 u80 80),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1825,Z3427,(R (R Z5565 u63 63) u127 127)⟩,⟨⟨Z657,(R Z7404 u80 80),Z657,Z657⟩,(R (R Z2079 u100 100) u120 120),Z3780,Z5902⟩,⟨Z1046,Z2665,(R (R Z4950 u90 90) u124 124),(R Z6236 u80 80)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6596 u52 52),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1564,(R u126 Z3197 126),(R (R Z5369 u90 90) u117 117)⟩,⟨⟨(R u71 Z361 71),(R Z6939 u80 80),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1922 u117 117),Z3522,(R (R Z5661 u100 100) u124 124)⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z7515 u24 24),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,(R u107 (R Z2241 u75 75) 107),Z3863,Z6012⟩,⟨(R u7 Z1146 7),(R u62 Z2790 62),(R Z5010 u124 124),(R (R Z6308 u24 24) u80 80)⟩⟩,⟨⟨⟨Z141,Z6708,Z141,Z141⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3320,(R (R (R Z5413 u90 90) u117 117) u124 124)⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z7088,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1974,Z3613,(R Z5743 u117 117)⟩,⟨⟨Z875,(R Z7625 u52 52),Z875,Z875⟩,(R (R (R Z2426 u15 15) u43 43) u63 63),(R Z4146 u84 84),Z6080⟩,⟨(R u57 Z1239 57),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R (R (R Z5086 u84 84) u90 90) u124 124),Z6380⟩⟩,⟨⟨⟨Z269,Z6742,Z269,Z269⟩,(R u65 Z1698 65),Z3355,(R (R Z5502 u63 63) u127 127)⟩,⟨⟨(R Z620 u15 15),(R Z7210 u75 75),(R Z620 u15 15),(R Z620 u15 15)⟩,(R u71 Z2016 71),Z3708,(R (R Z5827 u63 63) u127 127)⟩,⟨Z940,(R Z2582 u52 52),Z4524,(R Z6172 u75 75)⟩,⟨Z1359,(R u121 Z2957 121),(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127),(R (R Z6456 u28 28) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6484 u85 85),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1372,(R u121 Z2962 121),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨Z295,(R Z6759 u75 75),Z295,Z295⟩,(R (R (R u98 Z1760 98) u100 100) u106 106),Z3376,(R Z5517 u117 117)⟩,⟨⟨Z628,(R (R Z7250 u28 28) u75 75),Z628,Z628⟩,(R u71 Z2023 71),Z3737,(R (R (R Z5837 u63 63) u124 124) u127 127)⟩,⟨Z958,Z2613,(R (R (R Z4670 u63 63) u112 112) u127 127),(R (R Z6192 u24 24) u75 75)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6548 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1497 u85 85),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z5312 u63 63) u124 124) u127 127)⟩,⟨⟨(R u71 Z329 71),(R Z6834 u24 24),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1876,Z3446,(R Z5577 u117 117)⟩,⟨⟨(R Z702 u80 80),(R (R Z7437 u24 24) u80 80),(R Z702 u80 80),(R Z702 u80 80)⟩,(R u57 Z2093 57),Z3829,(R Z5964 u75 75)⟩,⟨Z1114,Z2732,(R Z4962 u117 117),(R Z6256 u28 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6646 u52 52),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1580,(R u126 Z3203 126),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127)⟩,⟨⟨Z387,(R Z6987 u24 24),Z387,Z387⟩,(R Z1948 u46 46),Z3568,(R (R (R Z5691 u100 100) u112 112) u124 124)⟩,⟨⟨(R u1 Z823 1),Z7532,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2320 u46 46),Z3874,Z6032⟩,⟨(R u71 Z1165 71),Z2825,(R (R Z5038 u112 112) u117 117),(R Z6328 u80 80)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6715,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1643,Z3325,Z5426⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R Z7123 u24 24),(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,(R u7 Z1987 7),Z3620,(R (R (R Z5767 u63 63) u106 106) u127 127)⟩,⟨⟨Z909,(R (R Z7716 u24 24) u52 52),Z909,Z909⟩,Z2463,Z4328,(R Z6104 u75 75)⟩,⟨(R u121 Z1277 121),(R u57 Z2942 57),(R (R Z5123 u84 84) u117 117),(R Z6408 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6500 u24 24),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1391 u75 75),(R u62 (R u57 Z2966 57) 62),(R Z5264 u117 117)⟩,⟨⟨(R u7 Z316 7),(R Z6779 u80 80),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1765,Z3385,(R (R Z5544 u106 106) u112 112)⟩,⟨⟨Z647,(R Z7278 u75 75),Z647,Z647⟩,(R u56 Z2036 56),Z3756,(R (R Z5858 u117 117) u124 124)⟩,⟨(R Z968 u84 84),Z2645,(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z6208 u75 75)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6562 u28 28) u52 52),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u126 Z1536 126),(R u62 (R u57 Z3130 57) 62),(R Z5319 u90 90)⟩,⟨⟨(R u71 Z333 71),Z6864,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1888,Z3472,(R (R Z5613 u106 106) u117 117)⟩,⟨⟨(R u71 Z746 71),(R (R Z7448 u28 28) u80 80),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u121 Z2128 121),Z3835,Z5980⟩,⟨(R Z1126 u85 85),(R u62 Z2777 62),(R Z4975 u117 117),Z6272⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6664,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1601 u127 127),(R u126 Z3208 126),(R (R Z5395 u90 90) u124 124)⟩,⟨⟨(R u65 Z418 65),(R Z7020 u52 52),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u98 Z1955 98),Z3579,(R (R Z5715 u106 106) u124 124)⟩,⟨⟨(R u65 Z840 65),(R Z7583 u24 24),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2346,Z3878,Z6052⟩,⟨Z1222,(R Z2851 u63 63),(R (R Z5046 u63 63) u127 127),Z6352⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6724,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R Z1658 u80 80),Z3335,(R Z5460 u117 117)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z7152,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,(R u7 Z1995 7),Z3647,(R (R (R Z5778 u63 63) u106 106) u127 127)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z7752 u28 28) u52 52),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u57 Z2512 57),Z4390,(R Z6124 u85 85)⟩,⟨(R (R Z1310 u28 28) u30 30),(R u57 Z2947 57),(R (R (R Z5155 u84 84) u106 106) u124 124),Z6424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6524 u24 24),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1442 u84 84) u90 90) u124 124),(R u126 (R u121 Z2996 121) 126),(R (R (R Z5276 u63 63) u106 106) u127 127)⟩,⟨⟨(R u71 Z320 71),(R Z6787 u80 80),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1791 u43 43),Z3422,Z5561⟩,⟨⟨Z652,(R Z7355 u28 28),Z652,Z652⟩,(R u56 Z2047 56),Z3763,(R (R (R Z5868 u63 63) u124 124) u127 127)⟩,⟨Z1032,Z2658,Z4929,(R (R Z6226 u52 52) u75 75)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6584,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1553,(R u62 Z3181 62),(R (R (R Z5339 u63 63) u90 90) u127 127)⟩,⟨⟨(R u7 Z339 7),(R Z6910 u75 75),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1897,Z3512,(R (R (R Z5649 u63 63) u117 117) u127 127)⟩,⟨⟨Z774,(R Z7474 u80 80),Z774,Z774⟩,(R u108 (R u107 Z2216 107) 108),Z3860,Z5996⟩,⟨(R u7 Z1141 7),(R u62 (R u56 Z2786 56) 62),(R (R Z5000 u100 100) u124 124),(R Z6296 u80 80)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6682 u52 52),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1605 u127 127),Z3317,(R (R Z5404 u90 90) u117 117)⟩,⟨⟨Z450,Z7063,Z450,Z450⟩,(R u98 Z1963 98),Z3609,(R (R Z5736 u112 112) u124 124)⟩,⟨⟨(R Z859 u85 85),(R (R Z7595 u28 28) u52 52),(R Z859 u85 85),(R Z859 u85 85)⟩,(R u126 Z2394 126),Z4092,Z6068⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z2877 u117 117) u127 127),(R (R (R Z5056 u63 63) u124 124) u127 127),(R Z6364 u28 28)⟩⟩,⟨⟨⟨Z259,(R Z6737 u24 24),Z259,Z259⟩,(R u98 (R u65 Z1692 65) 98),Z3351,(R (R Z5487 u63 63) u127 127)⟩,⟨⟨Z606,(R Z7183 u75 75),Z606,Z606⟩,(R u71 Z2010 71),Z3666,(R (R Z5819 u112 112) u117 117)⟩,⟨⟨Z926,(R Z7780 u52 52),Z926,Z926⟩,(R u121 Z2542 121),(R (R Z4420 u63 63) u127 127),Z6148⟩,⟨Z1341,(R u121 Z2953 121),(R (R Z5181 u84 84) u124 124),(R Z6442 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6532 u24 24),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1472 u30 30),(R u121 Z3059 121),(R Z5301 u124 124)⟩,⟨⟨(R u71 Z325 71),(R Z6807 u24 24),(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R (R Z1844 u34 34) u44 44) u52 52),Z3428,(R (R Z5570 u112 112) u124 124)⟩,⟨⟨Z663,(R Z7406 u80 80),Z663,Z663⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3782,Z5930⟩,⟨Z1047,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z4951 u63 63) u90 90) u127 127),Z6240⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z6600,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,(R Z1574 u15 15),(R u126 Z3198 126),(R (R Z5371 u90 90) u124 124)⟩,⟨⟨(R u71 Z363 71),(R Z6941 u80 80),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1923 u117 117),Z3524,(R (R (R Z5665 u100 100) u106 106) u112 112)⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R Z7517 u24 24),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,Z2295,Z3864,Z6020⟩,⟨(R u7 Z1148 7),(R u62 Z2792 62),(R (R Z5011 u63 63) u127 127),(R (R Z6312 u28 28) u80 80)⟩⟩,⟨⟨⟨Z160,(R Z6710 u52 52),Z160,Z160⟩,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z3321,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127)⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z7090,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,Z1977,Z3615,(R (R Z5748 u117 117) u124 124)⟩,⟨⟨Z877,(R (R Z7636 u24 24) u85 85),Z877,Z877⟩,(R (R (R Z2427 u15 15) u43 43) u63 63),(R (R Z4162 u84 84) u112 112),Z6084⟩,⟨(R u57 Z1242 57),(R u57 Z2938 57),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z6392⟩⟩,⟨⟨⟨Z270,Z6743,Z270,Z270⟩,(R u65 Z1703 65),Z3357,(R (R (R Z5505 u63 63) u117 117) u127 127)⟩,⟨⟨(R Z621 u15 15),(R Z7222 u75 75),(R Z621 u15 15),(R Z621 u15 15)⟩,(R u71 Z2018 71),Z3710,(R Z5828 u117 117)⟩,⟨Z941,(R (R Z2586 u34 34) u52 52),(R (R Z4576 u106 106) u117 117),(R (R Z6176 u75 75) u80 80)⟩,⟨Z1360,(R u121 Z2958 121),(R Z5197 u90 90),(R Z6460 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6488 u52 52) u85 85),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1388 u75 75),(R u121 Z2963 121),(R Z5231 u117 117)⟩,⟨⟨Z296,(R (R Z6762 u52 52) u75 75),Z296,Z296⟩,(R (R u98 Z1761 98) u100 100),Z3378,(R (R Z5520 u63 63) u127 127)⟩,⟨⟨Z631,(R (R Z7252 u28 28) u75 75),Z631,Z631⟩,Z2024,Z3739,(R (R (R (R Z5849 u63 63) u112 112) u117 117) u127 127)⟩,⟨Z961,Z2630,(R (R (R Z4717 u63 63) u117 117) u127 127),(R (R Z6196 u28 28) u75 75)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6550 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1498 u85 85),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z5315 u90 90) u100 100)⟩,⟨⟨(R u71 Z330 71),(R (R Z6837 u24 24) u52 52),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1877,Z3456,(R (R Z5580 u63 63) u127 127)⟩,⟨⟨Z703,(R (R Z7439 u24 24) u80 80),Z703,Z703⟩,(R u121 (R u107 Z2121 107) 121),Z3830,Z5968⟩,⟨Z1118,Z2735,(R (R Z4965 u63 63) u127 127),Z6260⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z6648 u52 52),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,Z1581,(R u126 Z3204 126),(R (R Z5390 u90 90) u112 112)⟩,⟨⟨(R u1 Z389 1),(R Z6991 u24 24),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1950 u34 34) u46 46),Z3569,(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127)⟩,⟨⟨(R u1 Z825 1),Z7547,(R u1 Z825 1),(R u1 Z825 1)⟩,Z2342,Z3875,(R Z6036 u75 75)⟩,⟨(R u71 Z1172 71),(R u56 Z2826 56),(R (R Z5040 u112 112) u124 124),(R Z6332 u80 80)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6716 u80 80),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1650,Z3327,(R Z5427 u117 117)⟩,⟨⟨(R u76 Z586 76),(R Z7127 u24 24),(R u76 Z586 76),(R u76 Z586 76)⟩,(R u7 Z1990 7),Z3642,(R (R (R Z5772 u106 106) u112 112) u124 124)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z7725 u24 24) u52 52),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z4340,Z6108⟩,⟨(R u121 Z1279 121),(R u57 Z2943 57),(R (R Z5144 u84 84) u117 117),(R Z6412 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6508 u24 24),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1392 u75 75),(R u62 (R u57 Z2970 57) 62),(R Z5266 u124 124)⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z6782 u24 24) u80 80),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,(R Z1787 u43 43),Z3386,(R (R Z5547 u106 106) u117 117)⟩,⟨⟨Z649,(R (R Z7285 u52 52) u75 75),Z649,Z649⟩,Z2041,Z3757,(R (R (R Z5859 u63 63) u117 117) u127 127)⟩,⟨Z973,Z2646,(R (R (R Z4731 u63 63) u124 124) u127 127),(R Z6212 u75 75)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6568 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u126 Z1541 126),(R u62 (R u57 Z3131 57) 62),(R (R Z5320 u90 90) u112 112)⟩,⟨⟨Z334,(R Z6876 u52 52),Z334,Z334⟩,Z1893,Z3501,(R (R (R Z5616 u63 63) u106 106) u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z7454 u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R Z2157 u34 34) u44 44) u46 46),Z3854,(R Z5984 u85 85)⟩,⟨(R Z1127 u85 85),(R u62 Z2780 62),(R (R Z4978 u63 63) u127 127),Z6276⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6668 u52 52),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1602 u127 127),(R u126 Z3209 126),(R (R (R Z5396 u63 63) u90 90) u127 127)⟩,⟨⟨(R u65 Z430 65),(R Z7029 u52 52),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u98 Z1956 98),Z3589,(R (R (R Z5716 u63 63) u106 106) u127 127)⟩,⟨⟨(R u65 Z845 65),(R (R Z7586 u24 24) u52 52),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2347,Z3879,(R Z6056 u85 85)⟩,⟨(R Z1229 u84 84),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z5050 u63 63) u127 127),(R Z6356 u85 85)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6726,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1659,Z3337,(R (R Z5469 u106 106) u117 117)⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u80 80),Z7153,(R (R u76 (R Z593 u75 75) 76) u80 80),(R (R u76 (R Z593 u75 75) 76) u80 80)⟩,(R u7 Z1996 7),Z3651,(R (R (R Z5782 u63 63) u106 106) u127 127)⟩,⟨⟨Z917,(R Z7760 u28 28),Z917,Z917⟩,(R u57 Z2518 57),Z4392,(R Z6128 u24 24)⟩,⟨(R (R Z1311 u28 28) u30 30),(R u57 Z2948 57),(R (R (R (R Z5156 u63 63) u84 84) u106 106) u127 127),Z6428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6526 u24 24) u52 52),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1447,(R u57 Z3020 57),Z5287⟩,⟨⟨(R u71 Z321 71),(R Z6788 u80 80),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u107 Z1808 107),Z3424,(R Z5562 u117 117)⟩,⟨⟨Z653,(R Z7357 u28 28),Z653,Z653⟩,(R u56 Z2049 56),Z3776,(R (R (R (R Z5871 u63 63) u117 117) u124 124) u127 127)⟩,⟨Z1038,Z2661,(R Z4933 u117 117),(R (R Z6228 u52 52) u75 75)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6592,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1554,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R (R Z5351 u63 63) u90 90) u127 127)⟩,⟨⟨(R u7 Z341 7),(R Z6912 u75 75),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1919,Z3519,(R (R (R Z5652 u63 63) u124 124) u127 127)⟩,⟨⟨Z778,(R (R Z7481 u52 52) u80 80),Z778,Z778⟩,(R u108 (R u107 Z2220 107) 108),Z3861,Z6004⟩,⟨(R u7 Z1143 7),(R u62 (R u56 Z2787 56) 62),(R (R (R Z5001 u63 63) u100 100) u127 127),(R Z6300 u80 80)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6688,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1606,Z3318,(R (R Z5406 u90 90) u124 124)⟩,⟨⟨Z459,(R Z7075 u80 80),Z459,Z459⟩,(R u98 Z1968 98),Z3610,(R Z5739 u117 117)⟩,⟨⟨Z864,Z7613,Z864,Z864⟩,Z2401,(R Z4094 u112 112),Z6074⟩,⟨(R (R Z1234 u84 84) u120 120),(R u56 Z2881 56),(R (R Z5071 u84 84) u124 124),Z6368⟩⟩,⟨⟨⟨Z267,Z6739,Z267,Z267⟩,(R u98 (R u65 Z1694 65) 98),Z3352,(R Z5497 u124 124)⟩,⟨⟨Z609,(R (R Z7195 u75 75) u80 80),Z609,Z609⟩,(R u71 Z2012 71),Z3675,(R (R (R Z5822 u63 63) u112 112) u127 127)⟩,⟨Z935,(R u121 Z2548 121),(R (R Z4474 u100 100) u106 106),Z6160⟩,⟨Z1352,(R u121 Z2954 121),(R (R (R Z5182 u63 63) u84 84) u127 127),Z6448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6534 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1485,(R u121 (R u107 Z3060 107) 121),(R (R Z5302 u63 63) u127 127)⟩,⟨⟨(R u71 Z326 71),Z6811,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1871,Z3441,(R (R (R Z5571 u63 63) u112 112) u127 127)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z7416 u80 80),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z2083,Z3805,Z5956⟩,⟨Z1049,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),Z4953,Z6244⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6632,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1577 u15 15) u63 63),(R u126 Z3199 126),(R (R (R Z5372 u63 63) u90 90) u127 127)⟩,⟨⟨(R u71 Z366 71),Z6954,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1924,Z3563,(R (R (R Z5670 u100 100) u106 106) u124 124)⟩,⟨⟨Z811,(R (R Z7520 u24 24) u52 52),Z811,Z811⟩,Z2308,Z3866,(R Z6022 u52 52)⟩,⟨(R u7 Z1149 7),(R u126 Z2815 126),(R (R (R Z5020 u63 63) u106 106) u127 127),(R Z6316 u80 80)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z6712 u52 52),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1637,Z3322,(R (R (R (R Z5417 u63 63) u90 90) u124 124) u127 127)⟩,⟨⟨(R (R (R Z515 u12 12) u15 15) u43 43),Z7100,(R (R (R Z515 u12 12) u15 15) u43 43),(R (R (R Z515 u12 12) u15 15) u43 43)⟩,(R u7 Z1981 7),Z3616,(R (R (R Z5749 u63 63) u117 117) u127 127)⟩,⟨⟨Z879,(R Z7667 u85 85),Z879,Z879⟩,(R u107 Z2438 107),(R (R Z4182 u84 84) u124 124),Z6092⟩,⟨(R u57 Z1248 57),(R u57 Z2939 57),(R Z5109 u84 84),(R Z6394 u52 52)⟩⟩,⟨⟨⟨Z287,(R (R Z6749 u75 75) u80 80),Z287,Z287⟩,(R u98 Z1744 98),Z3372,(R (R (R Z5508 u63 63) u124 124) u127 127)⟩,⟨⟨(R Z623 u15 15),(R (R Z7241 u24 24) u75 75),(R Z623 u15 15),(R Z623 u15 15)⟩,(R u71 Z2019 71),Z3712,(R (R Z5831 u63 63) u127 127)⟩,⟨Z942,(R u98 Z2589 98),(R Z4636 u117 117),(R Z6180 u75 75)⟩,⟨(R Z1363 u28 28),(R u121 Z2959 121),(R (R Z5204 u90 90) u117 117),(R Z6468 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6492 u85 85),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1389,(R u121 Z2964 121),(R Z5243 u117 117)⟩,⟨⟨Z297,(R Z6764 u80 80),Z297,Z297⟩,(R (R (R u98 Z1762 98) u100 100) u106 106),Z3382,(R Z5538 u117 117)⟩,⟨⟨Z635,(R Z7273 u75 75),Z635,Z635⟩,Z2030,Z3752,(R (R (R (R Z5852 u63 63) u112 112) u124 124) u127 127)⟩,⟨(R Z964 u84 84),Z2632,(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z6200 u75 75)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6552 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u126 Z1530 126),Z3124,(R Z5316 u90 90)⟩,⟨⟨(R u71 Z331 71),(R Z6841 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1879,Z3469,(R (R (R Z5583 u63 63) u117 117) u127 127)⟩,⟨⟨(R Z704 u80 80),(R (R Z7443 u24 24) u80 80),(R Z704 u80 80),(R Z704 u80 80)⟩,(R u121 (R u107 Z2125 107) 121),Z3831,(R Z5972 u80 80)⟩,⟨Z1121,Z2744,Z4968,Z6266⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z6652,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,Z1582,(R u126 Z3206 126),(R Z5392 u90 90)⟩,⟨⟨(R u1 Z392 1),(R Z6994 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u98 Z1951 98),Z3570,(R (R (R (R Z5707 u63 63) u100 100) u124 124) u127 127)⟩,⟨⟨(R u1 Z828 1),(R Z7559 u52 52),(R u1 Z828 1),(R u1 Z828 1)⟩,Z2344,Z3876,Z6040⟩,⟨(R u71 Z1174 71),(R u56 Z2828 56),(R (R (R Z5041 u63 63) u112 112) u127 127),(R Z6340 u80 80)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6718,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1655 u80 80),Z3328,(R (R Z5430 u63 63) u127 127)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z7130 u28 28),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,(R u7 Z1992 7),Z3644,(R (R (R (R Z5773 u63 63) u106 106) u112 112) u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7736 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4356 u117 117),(R Z6112 u80 80)⟩,⟨(R u121 Z1280 121),(R u57 Z2944 57),(R (R (R Z5147 u63 63) u84 84) u127 127),Z6416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6512 u24 24),(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1393 u75 75),(R u62 (R u57 Z2971 57) 62),(R (R Z5273 u106 106) u117 117)⟩,⟨⟨(R u71 Z318 71),(R (R Z6783 u28 28) u80 80),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1788,Z3388,(R (R Z5549 u106 106) u124 124)⟩,⟨⟨Z650,(R Z7300 u80 80),Z650,Z650⟩,(R u56 Z2042 56),Z3760,(R (R (R Z5862 u63 63) u124 124) u127 127)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),Z2647,(R (R Z4917 u84 84) u117 117),(R Z6216 u75 75)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6576,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u126 Z1542 126),(R u126 (R u121 Z3156 121) 126),(R (R Z5323 u90 90) u117 117)⟩,⟨⟨(R u7 Z335 7),Z6894,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1894,Z3503,(R (R Z5631 u63 63) u127 127)⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z7469 u80 80),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,(R (R Z2159 u44 44) u46 46),Z3858,(R Z5988 u24 24)⟩,⟨Z1128,(R u62 Z2781 62),(R Z4987 u117 117),(R Z6288 u52 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6672,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1603 u127 127),(R u126 Z3210 126),(R (R (R Z5401 u90 90) u112 112) u124 124)⟩,⟨⟨(R Z436 u75 75),(R Z7046 u75 75),(R Z436 u75 75),(R Z436 u75 75)⟩,(R u98 Z1957 98),Z3591,(R Z5728 u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z7590 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u126 Z2382 126),Z3881,(R Z6060 u24 24)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z5052 u117 117) u124 124),(R Z6360 u24 24)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6733 u80 80),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u1 Z1672 1),Z3339,(R (R (R Z5472 u63 63) u106 106) u127 127)⟩,⟨⟨Z599,(R Z7156 u52 52),Z599,Z599⟩,(R u7 Z1997 7),Z3656,(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127)⟩,⟨⟨Z919,(R (R Z7761 u28 28) u52 52),Z919,Z919⟩,(R u121 Z2535 121),(R Z4408 u117 117),Z6136⟩,⟨(R Z1312 u28 28),(R u121 Z2950 121),(R (R Z5168 u84 84) u117 117),Z6432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6527 u24 24) u52 52),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1461,(R u57 Z3022 57),(R Z5288 u117 117)⟩,⟨⟨(R u71 Z322 71),(R (R Z6791 u52 52) u80 80),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1814 u100 100),Z3425,(R Z5564 u124 124)⟩,⟨⟨Z654,Z7378,Z654,Z654⟩,(R (R Z2078 u100 100) u112 112),Z3778,Z5899⟩,⟨Z1044,Z2663,(R (R Z4945 u90 90) u112 112),(R Z6232 u75 75)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6594 u52 52),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1555,(R u126 Z3195 126),(R (R (R Z5361 u90 90) u100 100) u124 124)⟩,⟨⟨(R u7 Z343 7),Z6925,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1921 u117 117),Z3521,(R (R Z5653 u100 100) u106 106)⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R (R Z7512 u24 24) u28 28),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,(R u108 (R u107 Z2221 107) 108),Z3862,Z6008⟩,⟨(R u7 Z1145 7),(R u62 Z2789 62),(R Z5008 u117 117),(R (R Z6304 u80 80) u85 85)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6704 u52 52),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z3319,(R (R (R Z5407 u63 63) u90 90) u127 127)⟩,⟨⟨Z460,(R Z7077 u80 80),Z460,Z460⟩,(R u98 Z1969 98),Z3611,(R (R Z5742 u63 63) u127 127)⟩,⟨⟨Z866,(R Z7616 u52 52),Z866,Z866⟩,(R (R Z2425 u15 15) u63 63),(R (R Z4119 u63 63) u127 127),Z6076⟩,⟨Z1235,(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R (R (R Z5072 u63 63) u84 84) u127 127),Z6376⟩⟩,⟨⟨⟨Z268,Z6741,Z268,Z268⟩,(R u98 (R u65 Z1695 65) 98),Z3353,(R (R Z5498 u63 63) u127 127)⟩,⟨⟨Z618,(R (R Z7197 u75 75) u80 80),Z618,Z618⟩,(R u71 Z2013 71),Z3677,(R Z5824 u117 117)⟩,⟨Z938,(R (R Z2581 u34 34) u52 52),(R (R (R Z4510 u63 63) u100 100) u127 127),Z6168⟩,⟨Z1358,(R u121 Z2955 121),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R (R Z6452 u24 24) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6536 u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1495 u85 85),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z5308 u117 117) u124 124)⟩,⟨⟨(R u71 Z327 71),(R Z6816 u52 52),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1873,Z3443,(R Z5573 u117 117)⟩,⟨⟨Z683,(R Z7418 u80 80),Z683,Z683⟩,(R u57 Z2089 57),Z3820,Z5960⟩,⟨Z1076,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),Z4955,(R Z6248 u85 85)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6636,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1578 u15 15) u63 63),(R u126 Z3201 126),(R (R (R Z5375 u90 90) u106 106) u112 112)⟩,⟨⟨(R u71 Z367 71),Z6966,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1928,Z3564,(R (R (R (R Z5671 u63 63) u100 100) u106 106) u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z7524 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2310,Z3868,(R Z6024 u52 52)⟩,⟨(R u71 Z1161 71),(R u126 Z2816 126),(R Z5032 u117 117),(R Z6322 u80 80)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6713,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1639,Z3323,Z5420⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z7102,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,(R u7 Z1984 7),Z3618,(R (R (R Z5752 u63 63) u124 124) u127 127)⟩,⟨⟨Z882,(R Z7668 u85 85),Z882,Z882⟩,(R u107 Z2440 107),Z4313,(R Z6094 u52 52)⟩,⟨(R u121 Z1274 121),(R u57 Z2940 57),(R (R Z5111 u84 84) u117 117),Z6400⟩⟩,⟨⟨⟨Z293,(R (R Z6753 u24 24) u75 75),Z293,Z293⟩,(R u98 Z1757 98),Z3373,Z5510⟩,⟨⟨(R Z625 u15 15),(R (R Z7243 u24 24) u75 75),(R Z625 u15 15),(R Z625 u15 15)⟩,(R u71 Z2021 71),Z3713,(R (R Z5833 u117 117) u124 124)⟩,⟨Z943,(R u98 Z2602 98),(R (R Z4648 u63 63) u127 127),(R Z6184 u75 75)⟩,⟨(R Z1364 u28 28),(R u121 Z2960 121),(R (R Z5206 u90 90) u124 124),(R Z6472 u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19228 ok19228)
