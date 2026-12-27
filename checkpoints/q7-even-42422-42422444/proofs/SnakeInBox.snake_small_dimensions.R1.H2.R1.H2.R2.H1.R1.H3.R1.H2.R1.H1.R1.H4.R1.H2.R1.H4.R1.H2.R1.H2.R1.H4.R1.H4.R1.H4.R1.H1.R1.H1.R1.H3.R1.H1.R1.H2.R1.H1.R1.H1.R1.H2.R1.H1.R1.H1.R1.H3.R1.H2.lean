import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s16920 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130512368188047382) (lf 155653) (lf 155653)) (node (lf 35737416605713) (lf 101166881816624) (lf 35737416605713) (lf 35737416605713)) (lf 7584202800) (lf 864785693569187884)) (node (node (lf 2214731789) (lf 1130511269750145062) (lf 2214731789) (lf 2214731789)) (lf 12953526425) (lf 3260675) (lf 12214403126)) (node (node (lf 119309428007061) (lf 5534689829625983565832) (lf 119309428007061) (lf 119309428007061)) (lf 15369543813) (lf 3219847) (lf 1116998268758130752)) (node (node (lf 126456052375714) (lf 675621310113693716) (lf 126456052375714) (lf 126456052375714)) (lf 52232909905995) (lf 105563317338136) (lf 1103478674856214536))) (node (node (node (lf 1089541) (lf 1130525562596212762) (lf 1089541) (lf 1089541)) (node (lf 12148170915) (lf 7969903271426765963326) (lf 12148170915) (lf 12148170915)) (lf 2056403) (lf 981879283881033772)) (node (node (lf 12013756563) (lf 138001058758704) (lf 12013756563) (lf 12013756563)) (lf 1126002723126591642) (lf 3244303) (lf 981884781841825846)) (node (node (lf 18143888236557) (lf 7969732104954111623176) (lf 18143888236557) (lf 18143888236557)) (lf 58829979639883) (lf 1026919677798285323) (lf 136353669906516)) (node (node (lf 1351817) (lf 855766396733489174) (lf 1351817) (lf 1351817)) (lf 7181475939) (lf 10201464856) (lf 134699302109192))) (node (node (node (lf 13221601413) (lf 138003205521440) (lf 13221601413) (lf 13221601413)) (lf 1098977826827436180) (lf 7986798647) (lf 98963160629300)) (node (node (lf 117110136283269) (lf 134703731900490) (lf 117110136283269) (lf 117110136283269)) (lf 35738356162593) (lf 3277089) (lf 12482838586)) (node (node (lf 1827007) (lf 7453376393276635529224) (lf 1827007) (lf 1827007)) (lf 5302214727) (lf 702645109585575960) (lf 15435956326)) (node (node (lf 12483657899) (lf 972867685371379744) (lf 12483657899) (lf 12483657899)) (lf 61029808136231) (lf 8486313007608072929308) (lf 1103490769752735756))) (node (node (node (lf 221195) (lf 1130512369127571492) (lf 221195) (lf 221195)) (lf 9076653869361651826838) (lf 2007277) (lf 7084387493895012302902)) (node (node (lf 13745439023113) (lf 1103500669115629636) (lf 13745439023113) (lf 13745439023113)) (lf 6644392003) (lf 3309873) (lf 8043735284817523802176)) (node (node (lf 10773132750418740527108) (lf 8191020978444014092300) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 119311307530437) (lf 8412526029114077249560) (lf 1117019159479058534)) (node (node (lf 1062946280693907620) (lf 828759099599880230) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1941733) (lf 9150611967044938924060) (lf 1103486372243030036)))) (node (node (node (node (lf 286731) (lf 1130525562327777302) (lf 286731) (lf 286731)) (node (lf 11216124826914795126800) (lf 909834889216999492) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 811059) (lf 981879282807144492)) (node (node (lf 3288604689) (lf 1103503965637296166) (lf 3288604689) (lf 3288604689)) (lf 9150449853405433594008) (lf 3211529) (lf 116560447045686)) (node (node (lf 972878684850667656) (lf 675614713043927048) (lf 972878684850667656) (lf 972878684850667656)) (lf 98531217785703672605851654) (lf 774704900767711243) (lf 868424)) (node (node (lf 1368229) (lf 101165002129428) (lf 1368229) (lf 1368229)) (lf 1126021967331868874) (lf 1026904284635660312) (lf 1103486371437723656))) (node (node (node (lf 4630585349) (lf 134701314785312) (lf 4630585349) (lf 4630585349)) (lf 12282388627) (lf 1728691) (lf 9150611975841031946284)) (node (node (lf 46732801155093) (lf 1103490772168654896) (lf 46732801155093) (lf 46732801155093)) (lf 35738356244527) (lf 3195157) (lf 9150611981338590085174)) (node (node (lf 15944663597068) (lf 7969786148149640167432) (lf 15944663597068) (lf 15944663597068)) (lf 99740291233317385788735498) (lf 102261695397899) (lf 1035944469642133588)) (node (node (lf 1515657) (lf 828759098526138390) (lf 1515657) (lf 1515657)) (lf 15504007363) (lf 1026904285038542872) (lf 134699569905676))) (node (node (node (lf 7231862348606289805445) (lf 1103473179177041956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 34638307581975) (lf 991350) (lf 954862084163272756)) (node (node (lf 7822230218758660702340) (lf 138003608961118) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106115691389105) (lf 3211559) (lf 125356808634426)) (node (node (lf 1297054836503805968) (lf 5534689831825006821388) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 7449731143) (lf 8412417942723020161048) (lf 16643981424)) (node (node (lf 26941055131685) (lf 107764488110112) (lf 26941055131685) (lf 26941055131685)) (lf 1108012517094375590) (lf 7084369465202851627036) (lf 1130525561656688652))) (node (node (node (lf 80999653353768227677749252) (lf 1103503965503078436) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 101717107974297) (lf 7986733119) (lf 8412553067204515938358)) (node (node (lf 48929945346057) (lf 1103500669249847366) (lf 48929945346057) (lf 48929945346057)) (lf 15235326147) (lf 3227973) (lf 12885819456)) (node (node (lf 12148056197) (lf 855760899175350284) (lf 12148056197) (lf 12148056197)) (lf 1098997070630109332) (lf 6863008534118911098904) (lf 1103463281693196296)) (node (node (lf 3288719403) (lf 909828290939273254) (lf 3288719403) (lf 3288719403)) (lf 7584211051) (lf 810742498443296812) (lf 137998775877654)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130494776270176282) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12886352044) (lf 909835988728627270) (lf 12886352044) (lf 12886352044)) (lf 2056437) (lf 8486457131592242069548)) (node (node (lf 5570207763) (lf 1130500274902138922) (lf 5570207763) (lf 5570207763)) (lf 32439015923739) (lf 3326217) (lf 954863184077553718)) (node (node (lf 10404224881745549475850) (lf 7969669054559328321544) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 15436669122) (lf 85769423388683) (lf 126451354222664)) (node (node (lf 12416508041) (lf 828753600833699860) (lf 12416508041) (lf 12416508041)) (lf 1826911) (lf 1116976278525247512) (lf 1103490769484300296))) (node (node (node (lf 2483200005) (lf 138000520839200) (lf 2483200005) (lf 2483200005)) (lf 3557179428) (lf 2007253) (lf 819754095341912116)) (node (node (lf 99516071190675) (lf 1103503966308384816) (lf 99516071190675) (lf 99516071190675)) (lf 4362592303) (lf 3277079) (lf 864793387868880954)) (node (node (lf 10537353356) (lf 909828288926007304) (lf 10537353356) (lf 10537353356)) (lf 1941707) (lf 14630469643) (lf 1117009263874408532)) (node (node (lf 58827026571307) (lf 891813891356016662) (lf 58827026571307) (lf 58827026571307)) (lf 6778798148) (lf 1116976278525575192) (lf 1130494775330652172))) (node (node (node (lf 581639) (lf 1130500274499485732) (lf 581639) (lf 581639)) (lf 105015777091751) (lf 16711884985) (lf 12080463924)) (node (node (lf 10256632912558071889926) (lf 1130511271360757822) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 140750441922744) (lf 3162411) (lf 1035930175990972474)) (node (node (lf 2885984291) (lf 6124985642184786214924) (lf 2885984291) (lf 2885984291)) (lf 14295916691) (lf 6641602569237720039448) (lf 1117012562409242714)) (node (node (lf 26391299309604) (lf 972881979022753824) (lf 26391299309604) (lf 26391299309604)) (lf 16644882660) (lf 864776897476165660) (lf 137998641659924))) (node (node (node (lf 11611119757) (lf 1130496976098770982) (lf 11611119757) (lf 11611119757)) (lf 12416639129) (lf 7919616062) (lf 9150422830154240180278)) (node (node (lf 48930482233353) (lf 1130525565817438282) (lf 48930482233353) (lf 48930482233353)) (lf 8338874188302428700867) (lf 3342663) (lf 1026926275271098432)) (node (node (lf 8412526040113556504708) (lf 7453232280287582666764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 66526426865737) (lf 8412535036313332006936) (lf 1130488177992351752)) (node (node (lf 3154468903) (lf 7969849215037097885734) (lf 3154468903) (lf 3154468903)) (lf 7584211023) (lf 819749697698054188) (lf 1130494776001740822)))) (node (node (node (node (lf 1335443) (lf 1130507970409906202) (lf 1335443) (lf 1335443)) (node (lf 3959873587) (lf 118759604731992) (lf 3959873587) (lf 3959873587)) (lf 2023651) (lf 125355869110316)) (node (node (lf 12013707411) (lf 1130514568553513002) (lf 12013707411) (lf 12013707411)) (lf 32438948806682) (lf 3260685) (lf 12214730806)) (node (node (lf 120409073885339) (lf 101164196823048) (lf 120409073885339) (lf 120409073885339)) (lf 48933166964805) (lf 94565113888779) (lf 125358553464916)) (node (node (lf 11879620745) (lf 891813891221798932) (lf 11879620745) (lf 11879620745)) (lf 2105567) (lf 954846691403137048) (lf 1103500665089097736))) (node (node (node (lf 11074084997) (lf 134703328296992) (lf 11074084997) (lf 11074084997)) (lf 99517816152213) (lf 8121147495) (lf 864790091615698996)) (node (node (lf 99516071190661) (lf 134702926594110) (lf 99516071190661) (lf 99516071190661)) (lf 12953575607) (lf 3244315) (lf 8486367067296275890234)) (node (node (lf 1564827) (lf 7231979435594699227144) (lf 1564827) (lf 1564827)) (lf 1613965) (lf 125351439925259) (lf 126459138850916)) (node (node (lf 90068884532267570048622602) (lf 855768595756744730) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 15369789637) (lf 774704905331245084) (lf 134702523580428))) (node (node (node (lf 79791760533807327459983364) (lf 1130507971080994852) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7010591510958326464662) (lf 2105595) (lf 1026919678603984948)) (node (node (lf 12282175639) (lf 1130522266477199422) (lf 12282175639) (lf 12282175639)) (lf 4765294659) (lf 3178801) (lf 1116994970223247418)) (node (node (lf 12013887651) (lf 7231790286609372577804) (lf 12013887651) (lf 12013887651)) (lf 48384216547396) (lf 774702706307989528) (lf 125351842627684)) (node (node (lf 97318390292621) (lf 855785095276511268) (lf 97318390292621) (lf 97318390292621)) (lf 60480320979018) (lf 8486457122796149047324) (lf 1130494775867523092))) (node (node (node (lf 385031) (lf 138001058676774) (lf 385031) (lf 385031)) (lf 106115288703129) (lf 3162371) (lf 8412580088802280210486)) (node (node (lf 119307280507017) (lf 138003205701720) (lf 119307280507017) (lf 119307280507017)) (lf 14295802051) (lf 3318163) (lf 1035933474928508992)) (node (node (lf 10847144912193109417990) (lf 882806691430170636) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 16711885013) (lf 7084387477402337886232) (lf 1130493675550572552)) (node (node (lf 7449468967) (lf 101166479163434) (lf 7449468967) (lf 7449468967)) (lf 7449960527) (lf 837764095804915756) (lf 134702523662358))))) (node (node (node (node (node (lf 286725) (lf 1130514567211335702) (lf 286725) (lf 286725)) (node (lf 62126769446957) (lf 7969849220534656024624) (lf 62126769446957) (lf 62126769446957)) (lf 925744) (lf 864785693971841068)) (node (node (lf 3288473613) (lf 1130512369261789222) (lf 3288473613) (lf 3288473613)) (lf 16711688377) (lf 3293443) (lf 981884780365283382)) (node (node (lf 828746454143238280) (lf 666607513789169672) (lf 828746454143238280) (lf 828746454143238280)) (lf 1026937276495052932) (lf 774702701744422923) (lf 14227767368)) (node (node (lf 11879637157) (lf 828744804740546580) (lf 11879637157) (lf 11879637157)) (lf 52232909840411) (lf 8412580072309605793816) (lf 1130500272620437512))) (node (node (node (lf 872488965) (lf 137999044952090) (lf 872488965) (lf 872488965)) (node (lf 12148170899) (lf 972881980499361854) (lf 12148170899) (lf 12148170899)) (lf 2056371) (lf 981879284283686956)) (node (node (lf 1220629) (lf 1103486374122078256) (lf 1220629) (lf 1220629)) (lf 9224227823600260169882) (lf 3260687) (lf 9150566945342316298294)) (node (node (lf 15944730714125) (lf 828753600028393480) (lf 15944730714125) (lf 15944730714125)) (lf 58829979607107) (lf 98963160465419) (lf 981901274113589332)) (node (node (lf 12416589961) (lf 972859988789952534) (lf 12416589961) (lf 12416589961)) (lf 7181492323) (lf 136349643374616) (lf 137997836992520))) (node (node (node (lf 11074183301) (lf 134705073340448) (lf 11074183301) (lf 11074183301)) (lf 1098979476296204436) (lf 16712130791) (lf 116560312827956)) (node (node (lf 6641530511650192507012) (lf 138002266783818) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362584112) (lf 3178789) (lf 116560715481146)) (node (node (lf 122058542629014) (lf 8191246156226359771144) (lf 122058542629014) (lf 122058542629014)) (lf 6375989323) (lf 7822122132363240767512) (lf 136354877866086)) (node (node (lf 102266125508770) (lf 101166210138144) (lf 102266125508770) (lf 102266125508770)) (lf 531485236082262054) (lf 810733702350274588) (lf 1130512367516958732))) (node (node (node (lf 352267) (lf 1103492970386636836) (lf 352267) (lf 352267)) (lf 9076653868811560468630) (lf 140754267570412) (lf 837769591081353270)) (node (node (lf 48929945346069) (lf 1130525565414785092) (lf 48929945346069) (lf 48929945346069)) (lf 13356277955) (lf 3244351) (lf 9150539929242110165056)) (node (node (lf 10773348923200854310916) (lf 666609718046916620) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 119311307530389) (lf 8486313005409049673752) (lf 136347495825514)) (node (node (lf 1062946280693907596) (lf 855785095410728998) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 15906676909) (lf 1116978477548781596) (lf 1130507970007253012)))) (node (node (node (node (lf 286739) (lf 137998776516630) (lf 286739) (lf 286739)) (node (lf 91882494649641645491191824) (lf 972885284000301124) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 679987) (lf 94565114118188)) (node (node (lf 1204243) (lf 1130525563401519142) (lf 1204243) (lf 1204243)) (lf 34638576115755) (lf 3227913) (lf 8043735279319965663286)) (node (node (lf 1269787) (lf 6493929528659879837704) (lf 1269787) (lf 1269787)) (lf 12027736542807803314182) (lf 810733698323546123) (lf 917576)) (node (node (lf 12416589991) (lf 855765297221861396) (lf 12416589991) (lf 12416589991)) (lf 1126021967331868826) (lf 1035911484024619032) (lf 1130507969201946632))) (node (node (node (lf 1409392645) (lf 137999849668640) (lf 1409392645) (lf 1409392645)) (lf 12550824099) (lf 9224480056518695862450) (lf 1116987273641803820)) (node (node (lf 46732801187861) (lf 1130512369932877872) (lf 46732801187861) (lf 46732801187861)) (lf 4362592315) (lf 3227925) (lf 9150620988537844842550)) (node (node (lf 86322065875085) (lf 855785093397463048) (lf 86322065875085) (lf 86322065875085)) (lf 14698504387) (lf 1026926274868150283) (lf 1035944470044786772)) (node (node (lf 828759099600830600) (lf 7969786155846221561878) (lf 828759099600830600) (lf 828759099600830600)) (lf 15504007331) (lf 1026904285441196056) (lf 137998104789004))) (node (node (node (lf 73735) (lf 1130494776941264932) (lf 73735) (lf 73735)) (lf 65425170161687) (lf 991320) (lf 954862084565925940)) (node (node (lf 7822230220957683957892) (lf 16443179118) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 141300197744817) (lf 3227943) (lf 12483166266)) (node (node (lf 1297071879269580816) (lf 5682263784414951669772) (lf 1297071879269580816) (lf 1297071879269580816)) (lf 7449862223) (lf 8486204919017992585240) (lf 1026940568922259546)) (node (node (lf 26941055131661) (lf 108863999754272) (lf 26941055131661) (lf 26941055131661)) (lf 1892581) (lf 7822239228152575868956) (lf 134699570544652))) (node (node (node (lf 9887580933094851559428) (lf 1130525563267301412) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 136901614297269) (lf 7449862207) (lf 8486340043499488362550)) (node (node (lf 18143619751945) (lf 1130525565549002822) (lf 18143619751945) (lf 18143619751945)) (lf 13624729795) (lf 3162439) (lf 136352327729216)) (node (node (lf 15369412773) (lf 972854491231813644) (lf 15369412773) (lf 15369412773)) (lf 1098995421161226388) (lf 7084369463003828371480) (lf 1130484879457419272)) (node (node (lf 3288719399) (lf 972878685722574886) (lf 3288719399) (lf 3288719399)) (lf 62129856929871) (lf 9150395803058917769260) (lf 1103472078725873686)))) (node (node (node (node (lf 1204357) (lf 1130496975293464602) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 972886383511928902) (lf 1466419) (lf 1466419)) (lf 2007267) (lf 954857686116761644)) (node (node (lf 1812127763) (lf 138001058709546) (lf 1812127763) (lf 1812127763)) (lf 34088820293674) (lf 3178765) (lf 9150539923744552026166)) (node (node (lf 10404368996933625331722) (lf 828747002958528520) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 15436669122) (lf 810742494416699403) (lf 7517061192)) (node (node (lf 1515687) (lf 828759098391920660) (lf 1515687) (lf 1515687)) (lf 192420910940238) (lf 116558433779736) (lf 1130512367248523272))) (node (node (node (lf 4630683653) (lf 16443179040) (lf 4630683653) (lf 4630683653)) (lf 3557179412) (lf 2007221) (lf 9150404814656219037748)) (node (node (lf 99516339626131) (lf 1130525564072607792) (lf 99516339626131) (lf 99516339626131)) (lf 4228341815) (lf 3293463) (lf 105565599039546)) (node (node (lf 86321998758028) (lf 972878683709308936) (lf 86321998758028) (lf 86321998758028)) (lf 1663117) (lf 15301640203) (lf 14630600794)) (node (node (lf 58827831877675) (lf 972878684648833046) (lf 58827831877675) (lf 58827831877675)) (lf 6778798116) (lf 6641602571436743295004) (lf 1130496974353940492))) (node (node (node (lf 1122313) (lf 134702523777060) (lf 1122313) (lf 1122313)) (lf 105015777091735) (lf 9445854497302812229816) (lf 12080513076)) (node (node (lf 1252013892092182534) (lf 1130512370872401982) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 140750441922736) (lf 3195179) (lf 1035930176393625658)) (node (node (lf 2886000675) (lf 6493920523659648335884) (lf 2886000675) (lf 2886000675)) (lf 14698569923) (lf 774702703623634968) (lf 1117012562409291866)) (node (node (lf 26391299309580) (lf 828753601907441700) (lf 26391299309580) (lf 26391299309580)) (lf 61030076801099) (lf 1116978477548503068) (lf 1103472078591655956))) (node (node (node (lf 94568470126724) (lf 1103478676869480486) (lf 94568470126724) (lf 94568470126724)) (lf 16711622839) (lf 2105593) (lf 864791188845625398)) (node (node (lf 84122774184073) (lf 134703731294282) (lf 84122774184073) (lf 84122774184073)) (lf 1613893) (lf 3162443) (lf 1026926275673751616)) (node (node (lf 1368103) (lf 828755799320117260) (lf 1368103) (lf 1368103)) (lf 48933972287513) (lf 8486322012608304431128) (lf 134699301470216)) (node (node (lf 4228243499) (lf 7969876236634862157862) (lf 4228243499) (lf 4228243499)) (lf 7449960551) (lf 9150404810258172526636) (lf 1130496975025029142)))) (node (node (node (node (lf 1597587) (lf 1130511268944838682) (lf 1597587) (lf 1597587)) (node (lf 3959840787) (lf 7305793463174249873470) (lf 3959840787) (lf 3959840787)) (lf 2023635) (lf 126455380754476)) (node (node (lf 14161191059) (lf 1130525563669954602) (lf 14161191059) (lf 14161191059)) (lf 1126004372998078634) (lf 3293453) (lf 136351656640566)) (node (node (lf 981886983818403986) (lf 855758700152094728) (lf 981886983818403986) (lf 981886983818403986)) (lf 40136939708425) (lf 94565516541963) (lf 126458065109076)) (node (node (lf 1450149) (lf 999900282278887444) (lf 1450149) (lf 1450149)) (lf 2105561) (lf 9150539907251877609496) (lf 1130522262853320712))) (node (node (node (lf 13221568645) (lf 138001863180320) (lf 13221568645) (lf 13221568645)) (lf 101716973625493) (lf 8121147447) (lf 9150449850652492824628)) (node (node (lf 117110136316053) (lf 138001461477438) (lf 117110136316053) (lf 117110136316053)) (lf 12819325111) (lf 3178785) (lf 864793390150582330)) (node (node (lf 1826971) (lf 7305766411889671651336) (lf 1826971) (lf 1826971)) (lf 1941645) (lf 125351842578443) (lf 15301738596)) (node (node (lf 90068884532267569981440010) (lf 828753601236353050) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 15369543845) (lf 9150359765465805717532) (lf 1103486371706159116))) (node (node (node (lf 9740205138888510980100) (lf 1103489671851704356) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 9076653869361651925158) (lf 2056429) (lf 1035926877858742324)) (node (node (lf 100065759912082) (lf 1130525565012131902) (lf 100065759912082) (lf 100065759912082)) (lf 5033730115) (lf 3211569) (lf 12885491776)) (node (node (lf 15235113123) (lf 7305577262904345001996) (lf 15235113123) (lf 15235113123)) (lf 48384216547348) (lf 9150359763266782461976) (lf 1117018059967381604)) (node (node (lf 95119232770189) (lf 101166076510244) (lf 95119232770189) (lf 95119232770189)) (lf 60480320978986) (lf 954848890426392604) (lf 1130496974890811412))) (node (node (node (lf 647175) (lf 1103486373450989606) (lf 647175) (lf 647175)) (lf 136902151184565) (lf 3187075) (lf 8486367065097252634678)) (node (node (lf 119309428007063) (lf 138003608354910) (lf 119309428007063) (lf 119309428007063)) (lf 15369543875) (lf 3285391) (lf 9150620994035402981440)) (node (node (lf 12282290339) (lf 891813890684928012) (lf 12282290339) (lf 12282290339)) (lf 14564368537) (lf 102264782405656) (lf 1103473177297993736)) (node (node (lf 7449600047) (lf 7969849217236121141290) (lf 7449600047) (lf 7449600047)) (lf 7449927759) (lf 837764096207568940) (lf 138001058545686))))) (node (node (node (node (node (lf 548869) (lf 1130522263792844822) (lf 548869) (lf 548869)) (node (lf 62126769446929) (lf 972881985465417790) (lf 62126769446929) (lf 62126769446929)) (lf 974931) (lf 9150449846254446313516)) (node (node (lf 2214731785) (lf 1130514568285077542) (lf 2214731785) (lf 2214731785)) (lf 136902151184537) (lf 3318163) (lf 100062672257078)) (node (node (lf 972861642219094152) (lf 828743704423596040) (lf 972861642219094152) (lf 972861642219094152)) (lf 56630151028807) (lf 83567715745803) (lf 15301640264)) (node (node (lf 12416508069) (lf 7969669061156398088212) (lf 12416508069) (lf 12416508069)) (lf 50033349713947) (lf 864774698855563288) (lf 134702523547656))) (node (node (node (lf 1409359877) (lf 134701180551200) (lf 1409359877) (lf 1409359877)) (lf 12550856883) (lf 1859795) (lf 9150566939844758159404)) (node (node (lf 29139004497941) (lf 1130507971886301232) (lf 29139004497941) (lf 29139004497941)) (lf 1564735) (lf 3293455) (lf 8486529194683838267446)) (node (node (lf 18143888187405) (lf 7969741112153366380552) (lf 18143888187405) (lf 18143888187405)) (lf 12175256455500754599946) (lf 98963563118603) (lf 981901274516242516)) (node (node (lf 1515697) (lf 7969732112650693017622) (lf 1515697) (lf 1515697)) (lf 15369789635) (lf 9150566928849641881624) (lf 1130485979237498892))) (node (node (node (lf 13221666949) (lf 138003608223776) (lf 13221666949) (lf 13221666949)) (lf 1499191) (lf 16712130743) (lf 8412670159695316156468)) (node (node (lf 7822122132367603810436) (lf 134704671424600) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362584096) (lf 3195173) (lf 9150539925943575281722)) (node (node (lf 35736342732825) (lf 7969903241739952013320) (lf 35736342732825) (lf 35736342732825)) (lf 7449731147) (lf 85772107743256) (lf 917610)) (node (node (lf 12483649698) (lf 972874282441244704) (lf 12483649698) (lf 12483649698)) (lf 16577781959) (lf 9150395794262824747036) (lf 1130514566540247052))) (node (node (node (lf 614411) (lf 1130514568150859812) (lf 614411) (lf 614411)) (lf 106115288719541) (lf 7986864223) (lf 102266795671606)) (node (node (lf 18143619768329) (lf 134703328641092) (lf 18143619768329) (lf 18143619768329)) (lf 13624713411) (lf 3277119) (lf 126456722931776)) (node (node (lf 12148056227) (lf 7969669056758351577100) (lf 12148056227) (lf 12148056227)) (lf 119311307415701) (lf 810731503327019032) (lf 1103458883646619656)) (node (node (lf 1062944631225090188) (lf 882806693175001126) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1941677) (lf 1116978477548830748) (lf 137998642298900)))) (node (node (node (node (lf 548883) (lf 137999044313114) (lf 548883) (lf 548883)) (node (lf 11216124835161333678096) (lf 999906881764573252) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 64877763379250) (lf 116559775957036)) (node (node (lf 1543675923) (lf 134701315375142) (lf 1543675923) (lf 1543675923)) (lf 34638576115739) (lf 3260681) (lf 8486457137089800208438)) (node (node (lf 50031738724379) (lf 828744803935240200) (lf 50031738724379) (lf 50031738724379)) (lf 12027736546106338197510) (lf 864776894657298443) (lf 16643981384)) (node (node (lf 11879637129) (lf 972858889278324756) (lf 11879637129) (lf 11879637129)) (lf 1126021967331803290) (lf 83569997840408) (lf 1103489669972656136))) (node (node (node (lf 2483134469) (lf 138000118136864) (lf 2483134469) (lf 2483134469)) (lf 6863008549520194945170) (lf 2040053) (lf 1116987273641852972)) (node (node (lf 83417800140907063963435012) (lf 1130514568956166192) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35738356211759) (lf 3162391) (lf 1116992771199942710)) (node (node (lf 86321998758028) (lf 882806691161735176) (lf 86321998758028) (lf 86321998758028)) (lf 14631395522) (lf 105560230330375) (lf 116555749605460)) (node (node (lf 1400875) (lf 855785094336987158) (lf 1400875) (lf 1400875)) (lf 1035953273856082082) (lf 9150611964845915668504) (lf 1103472078054785036))) (node (node (node (lf 188423) (lf 1130496975964553252) (lf 188423) (lf 188423)) (lf 531458844581576742) (lf 16712130777) (lf 9150539922645040398388)) (node (node (lf 7822230220957885309060) (lf 16845832302) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106115624272048) (lf 3260711) (lf 981886980462428218)) (node (node (lf 1335331) (lf 666609712812425228) (lf 1335331) (lf 1335331)) (lf 6107603027) (lf 702645112269930520) (lf 9150612001129799385178)) (node (node (lf 24741897609229) (lf 118759604551712) (lf 24741897609229) (lf 24741897609229)) (lf 2040039) (lf 7084387479601361141788) (lf 137998105427980))) (node (node (node (lf 9887652990688889487364) (lf 134701181157412) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 12953526455) (lf 7919747166) (lf 837769593363054646)) (node (node (lf 48930482233365) (lf 138001997742150) (lf 48930482233365) (lf 48930482233365)) (lf 14161600707) (lf 3227975) (lf 981890278997311552)) (node (node (lf 125906229502117) (lf 828752500785184780) (lf 125906229502117) (lf 125906229502117)) (lf 1098997070629994644) (lf 7822239225953552613400) (lf 1103464381204840456)) (node (node (lf 4228259887) (lf 999900283486847014) (lf 4228259887) (lf 4228259887)) (lf 62129856929839) (lf 8043600165833586163756) (lf 1130493676490096662)))) (node (node (node (node (lf 1335429) (lf 1130500273828397082) (lf 1335429) (lf 1335429)) (node (lf 3691421747) (lf 999907981276201030) (lf 3691421747) (lf 3691421747)) (lf 2007219) (lf 9150539918246993887276)) (node (node (lf 10134659219) (lf 1130507971483648042) (lf 10134659219) (lf 10134659219)) (lf 34088820293658) (lf 3195149) (lf 125356540198966)) (node (node (lf 10404369013426366930954) (lf 7305604282303086018568) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 1884359) (lf 819749693805658123) (lf 136347495776328)) (node (node (lf 1368201) (lf 855785094202769428) (lf 1368201) (lf 1368201)) (lf 1827035) (lf 8412670144302153367576) (lf 1103492968507588616))) (node (node (node (lf 9463472261) (lf 16845832224) (lf 9463472261) (lf 9463472261)) (lf 3557064724) (lf 2023543) (lf 8412553066105004310580)) (node (node (lf 117110136283283) (lf 134701986463792) (lf 117110136283283) (lf 117110136283283)) (lf 11732417495893935570990) (lf 3162395) (lf 8043645209526441345082)) (node (node (lf 10537304204) (lf 999900281473581064) (lf 10537304204) (lf 10537304204)) (lf 15906463885) (lf 15435874315) (lf 14630649946)) (node (node (lf 90067113590792198824411146) (lf 101165136986134) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 55531914428452) (lf 7822194192156302082076) (lf 1103478675124649996))) (node (node (node (lf 40133852209157) (lf 138001058660388) (lf 40133852209157) (lf 40133852209157)) (lf 105015642841239) (lf 2056411) (lf 136351522422836)) (node (node (lf 1252030384833748998) (lf 1130514569895690302) (lf 1252030384833748998) (lf 1252030384833748998)) (lf 140750441873584) (lf 3244331) (lf 102262098444346)) (node (node (lf 11476967587) (lf 828743704692031500) (lf 11476967587) (lf 11476967587)) (lf 14698569875) (lf 7822194189957278826520) (lf 1035953265735155812)) (node (node (lf 24741830492172) (lf 828755800930730020) (lf 24741830492172) (lf 24741830492172)) (lf 61030076604459) (lf 116558702215196) (lf 1130493676355878932))) (node (node (node (lf 385041) (lf 1130500274633703462) (lf 385041) (lf 385041)) (lf 136901614297241) (lf 17249018049) (lf 105565330604086)) (node (node (lf 101715094462613) (lf 138002266177610) (lf 101715094462613) (lf 101715094462613)) (lf 55531042054213) (lf 3195211) (lf 9150611986836148224064)) (node (node (lf 10846928735012479320070) (lf 828759097855049740) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 66526426865689) (lf 819738702581776408) (lf 137997836353544)) (node (node (lf 7449468971) (lf 7969885243834116915238) (lf 7449468971) (lf 7449468971)) (lf 61030076833871) (lf 7084387488397454164012) (lf 1103478675795738646)))) (node (node (node (node (lf 1597603) (lf 1130512368456482842) (lf 1597603) (lf 1597603)) (node (lf 12282405043) (lf 7969876249829001691198) (lf 12282405043) (lf 12282405043)) (lf 2023603) (lf 11543642156)) (node (node (lf 12013723795) (lf 138000118693930) (lf 12013723795) (lf 12013723795)) (lf 1126004372998078618) (lf 3162383) (lf 8486484158687564480566)) (node (node (lf 1286173) (lf 972852292208558088) (lf 1286173) (lf 1286173)) (lf 48933166964745) (lf 864790088797028363) (lf 14227947604)) (node (node (lf 12416491657) (lf 101165002768404) (lf 12416491657) (lf 12416491657)) (lf 17181688024) (lf 125354526933016) (lf 1103503963624030216))) (node (node (node (lf 10000375941) (lf 138001997414432) (lf 10000375941) (lf 10000375941)) (lf 1098979476296319140) (lf 974951) (lf 12080185396)) (node (node (lf 99516339626117) (lf 134703329247300) (lf 99516339626117) (lf 99516339626117)) (lf 105565935583414) (lf 3211553) (lf 864793390553235514)) (node (node (lf 1564823) (lf 7969849198544423469064) (lf 1564823) (lf 1564823)) (lf 15906414733) (lf 6346382606463792283672) (lf 136354743648356)) (node (node (lf 102266125508770) (lf 882806692369694746) (lf 102266125508770) (lf 102266125508770)) (lf 9003074083391570215076) (lf 6715425576528734748700) (lf 1130507969470382092))) (node (node (node (lf 10201669764) (lf 1130511269615927332) (lf 10201669764) (lf 10201669764)) (lf 9076653869361651925142) (lf 2105589) (lf 1116991671688314932)) (node (node (lf 1253401) (lf 138001460871230) (lf 1253401) (lf 1253401)) (lf 5033746499) (lf 3244337) (lf 1116998268757803072)) (node (node (lf 1351717) (lf 7453151215494289850380) (lf 1351717) (lf 1351717)) (lf 46734747664404) (lf 6715425574329711493144) (lf 1117018059967430756)) (node (node (lf 97318390243469) (lf 7969849213937586257956) (lf 97318390243469) (lf 97318390243469)) (lf 60480320782378) (lf 9150539909450900865052) (lf 1103478675661520916))) (node (node (node (lf 9961593105863934033926) (lf 1130507971215212582) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 12416622745) (lf 3219847) (lf 864791191127326774)) (node (node (lf 101715094446217) (lf 5460866824533992112136) (lf 101715094446217) (lf 101715094446217)) (lf 15369674949) (lf 3252619) (lf 105560633327680)) (node (node (lf 15503515811) (lf 101164465897484) (lf 15503515811) (lf 15503515811)) (lf 16711884953) (lf 8486340027006813945880) (lf 1130494775062216712)) (node (node (lf 1450033) (lf 855777395071238186) (lf 1450033) (lf 1450033)) (lf 7449927727) (lf 8043645201829859950636) (lf 1130507970141470742))))) (node (node (node (node (node (lf 286727) (lf 1103503964563554326) (lf 286727) (lf 286727)) (node (lf 11215908654132681342992) (lf 104465953570878) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 811091) (lf 11543314476)) (node (node (lf 3288473609) (lf 1103500667102363686) (lf 3288473609) (lf 3288473609)) (lf 16711622809) (lf 3178761) (lf 1116992771199664182)) (node (node (lf 972878684850667668) (lf 7969660047360073564168) (lf 972878684850667668) (lf 972878684850667668)) (lf 12027628456416746422278) (lf 954846689523597323) (lf 15435874376)) (node (node (lf 11208532105) (lf 7010456383720266088468) (lf 11208532105) (lf 11208532105)) (lf 50033282596890) (lf 10201137176) (lf 138001058430984))) (node (node (node (lf 2483101701) (lf 137999715434528) (lf 2483101701) (lf 2483101701)) (lf 12282388643) (lf 1859763) (lf 1026915280557473836)) (node (node (lf 46731190542357) (lf 1103489672657010736) (lf 46731190542357) (lf 46731190542357)) (lf 35738356244535) (lf 3178773) (lf 1026920778115612726)) (node (node (lf 144131132739452940) (lf 828759097586614280) (lf 144131132739452940) (lf 144131132739452940)) (lf 12175328513094792527882) (lf 102261695397895) (lf 8486529211176512684116)) (node (node (lf 1450121) (lf 828753600967917590) (lf 1450121) (lf 1450121)) (lf 15369789603) (lf 8486529178191163850776) (lf 1130488178260787212))) (node (node (node (lf 13221798021) (lf 16845226016) (lf 13221798021) (lf 13221798021)) (lf 34638307680279) (lf 16577781943) (lf 8486457135990288580660)) (node (node (lf 7822230220957885309074) (lf 134705074077790) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4362469408) (lf 3162407) (lf 119859250413626)) (node (node (lf 10625612834976674545680) (lf 8191327221019652587528) (lf 10625612834976674545680) (lf 10625612834976674545680)) (lf 6375989319) (lf 8043483061248158040088) (lf 16643981418)) (node (node (lf 1417261) (lf 104465953177632) (lf 1417261) (lf 1417261)) (lf 15503777959) (lf 6863008536317934354460) (lf 1103500665357533196))) (node (node (node (lf 1155085) (lf 1103500666968145956) (lf 1155085) (lf 1155085)) (lf 12416639157) (lf 7986864191) (lf 8043618185729653817398)) (node (node (lf 48930482233367) (lf 1130514570432561222) (lf 48930482233367) (lf 48930482233367)) (lf 14161584323) (lf 3350935) (lf 12885770304)) (node (node (lf 12148121765) (lf 7010456379322219577356) (lf 12148121765) (lf 12148121765)) (lf 1098997070630109380) (lf 9150395792063801491480) (lf 1130480481410842632)) (node (node (lf 1062946280693858444) (lf 891813892429758502) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 62129856929895) (lf 7822230229749414133804) (lf 1130488178931875862)))) (node (node (node (node (lf 548899) (lf 1130493676758532122) (lf 548899) (lf 548899)) (node (lf 12953460909) (lf 107764488454212) (lf 12953460909) (lf 12953460909)) (lf 2023669) (lf 8043735273822407524396)) (node (node (lf 1812111379) (lf 137999850258470) (lf 1812111379) (lf 1812111379)) (lf 34638576050203) (lf 3293449) (lf 954863183674900534)) (node (node (lf 50031738707987) (lf 7010438362724686807048) (lf 50031738707987) (lf 50031738707987)) (lf 1630402) (lf 954848888546885643) (lf 126450951569480)) (node (node (lf 1450151) (lf 828752501322055700) (lf 1450151) (lf 1450151)) (lf 1126020317460381850) (lf 83570400493592) (lf 1130511267736879112))) (node (node (node (lf 4630618117) (lf 134701985955872) (lf 4630618117) (lf 4630618117)) (lf 1482805) (lf 2007269) (lf 7822239241346715402292)) (node (node (lf 83418980732527781374738436) (lf 1103500667773452336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4362592311) (lf 3227927) (lf 1116992771199991862)) (node (node (lf 10537353364) (lf 891813890416492552) (lf 10537353364) (lf 10537353364)) (lf 1663173) (lf 105560230330379) (lf 1117009263874359380)) (node (node (lf 32438747504683) (lf 882806692101259286) (lf 32438747504683) (lf 32438747504683)) (lf 1876069) (lf 1116976278525526040) (lf 1130493675819008012))) (node (node (node (lf 319495) (lf 1103478676735262756) (lf 319495) (lf 319495)) (lf 531458844581576726) (lf 17249018073) (lf 126455917625396)) (node (node (lf 1237015) (lf 1103489673596534846) (lf 1237015) (lf 1237015)) (lf 1153027620231119024) (lf 3309863) (lf 9150611983537613340730)) (node (node (lf 2617548835) (lf 6051198665889813790732) (lf 2617548835) (lf 2617548835)) (lf 14295916739) (lf 9150287705672744402968) (lf 119854284488794)) (node (node (lf 26941055082509) (lf 12348932128) (lf 26941055082509) (lf 26941055082509)) (lf 2040037) (lf 8043645193033766928412) (lf 1103464382010146836))) (node (node (node (lf 10537246853) (lf 137999716040740) (lf 10537246853) (lf 10537246853)) (lf 136902151184567) (lf 7919747134) (lf 837769593765707830)) (node (node (lf 48929945329673) (lf 1103500669518282826) (lf 48929945329673) (lf 48929945329673)) (lf 15235342531) (lf 3293511) (lf 981890279399964736)) (node (node (lf 125905692565637) (lf 828753600296828940) (lf 125905692565637) (lf 125905692565637)) (lf 1777753) (lf 100065759117336) (lf 1130485978969063432)) (node (node (lf 7449485359) (lf 101166210727974) (lf 7449485359) (lf 7449485359)) (lf 7584211047) (lf 819749697295401004) (lf 1103473178237517846)))) (node (node (node (node (lf 1597573) (lf 138001058578458) (lf 1597573) (lf 1597573)) (node (lf 3959857203) (lf 108864000081990) (lf 3959857203) (lf 3959857203)) (lf 2056439) (lf 119858310889516)) (node (node (lf 10403094675) (lf 1130512369530224682) (lf 10403094675) (lf 10403094675)) (lf 34088820228122) (lf 3244301) (lf 126456051843126)) (node (node (lf 12550643867) (lf 7969687068957837836296) (lf 12550643867) (lf 12550643867)) (lf 15436669122) (lf 864785690750451723) (lf 136347495825480)) (node (node (lf 12416589989) (lf 882806691967041556) (lf 12416589989) (lf 12416589989)) (lf 1827033) (lf 8486457120597125791768) (lf 1130514566271811592))) (node (node (node (lf 10000343173) (lf 138001460477984) (lf 10000343173) (lf 10000343173)) (lf 101716973740181) (lf 991351) (lf 8412580087702768582708)) (node (node (lf 99516339658901) (lf 138000521347120) (lf 99516339658901) (lf 99516339658901)) (lf 12953575611) (lf 3195163) (lf 8412580091001303466042)) (node (node (lf 1269911) (lf 101164197462024) (lf 1269911) (lf 1269911)) (lf 1941701) (lf 16643981323) (lf 136354072559706)) (node (node (lf 90068884478223274941366282) (lf 7969849206241004863510) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6778552356) (lf 94568469331996) (lf 1130500272888872972))) (node (node (node (lf 9739988966106397196292) (lf 1103486373316771876) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 105015642742935) (lf 2056379) (lf 981883682330198068)) (node (node (lf 1252030384766599174) (lf 1103500668712976446) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 1597507) (lf 3309867) (lf 1116994970223198266)) (node (node (lf 11476983971) (lf 7010429357724455305228) (lf 11476983971) (lf 11476983971)) (lf 48933972254741) (lf 94568200896536) (lf 1035953266137808996)) (node (node (lf 97318390292645) (lf 828759099465662500) (lf 97318390292645) (lf 97318390292645)) (lf 58830516477995) (lf 8412670146501176623132) (lf 1103473178103300116))) (node (node (node (lf 385035) (lf 134702523793446) (lf 385035) (lf 385035)) (lf 12953526453) (lf 2105537) (lf 8043645207327418089526)) (node (node (lf 119307280507029) (lf 134704670818392) (lf 119307280507029) (lf 119307280507029)) (lf 11953868501719538221060) (lf 3211615) (lf 1035933474525855808)) (node (node (lf 10847144907794593103878) (lf 855785093665898508) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 66526426767385) (lf 9150404799263056248856) (lf 1103472077786349576)) (node (node (lf 4228243495) (lf 828759099868315690) (lf 4228243495) (lf 4228243495)) (lf 61030076833839) (lf 7822257251347178405932) (lf 1130500273559961622)))) (node (node (node (node (lf 106663500726404) (lf 1130514567479771162) (lf 106663500726404) (lf 106663500726404)) (node (lf 12550840499) (lf 7969885257028256448574) (lf 12550840499) (lf 12550840499)) (lf 2056419) (lf 136350985551916)) (node (node (lf 14161207443) (lf 134702523875376) (lf 14161207443) (lf 14161207443)) (lf 1126004372998013082) (lf 3211535) (lf 981884781439172662)) (node (node (lf 18143888236565) (lf 828752500516749320) (lf 18143888236565) (lf 18143888236565)) (lf 48933166948361) (lf 954862082686615563) (lf 14227996756)) (node (node (lf 1515685) (lf 101165136347158) (lf 1515685) (lf 1515685)) (lf 6913040483) (lf 126454038577176) (lf 1130525561388253192))) (node (node (node (lf 11074117765) (lf 138002265882656) (lf 11074117765) (lf 11074117765)) (lf 1098979476296319124) (lf 974903) (lf 981883680853655604)) (node (node (lf 117110136348821) (lf 134703463465030) (lf 117110136348821) (lf 117110136348821)) (lf 1581121) (lf 3244321) (lf 9150449853951027707962)) (node (node (lf 1826967) (lf 7969876220142187741192) (lf 1826967) (lf 1826967)) (lf 129755929673868) (lf 6715317487938654404632) (lf 15435907174)) (node (node (lf 11544125602) (lf 891813891624452122) (lf 11544125602) (lf 11544125602)) (lf 1892455) (lf 8412526031313100505116) (lf 1130511268005314572))) (node (node (node (lf 106507) (lf 1103490771363348516) (lf 106507) (lf 106507)) (lf 9076626847213796245654) (lf 2105581) (lf 1116991671688364084)) (node (node (lf 18143619768341) (lf 1103490773510832196) (lf 18143619768341) (lf 18143619768341)) (lf 5570650179) (lf 3260721) (lf 116561118134336)) (node (node (lf 55528894341157) (lf 7969660049559096819724) (lf 55528894341157) (lf 55528894341157)) (lf 48384216432660) (lf 98966247473176) (lf 1117019159479009382)) (node (node (lf 792728653582860428) (lf 828755801064947750) (lf 792728653582860428) (lf 792728653582860428)) (lf 58830449360938) (lf 136349911810076) (lf 1130500273425743892))) (node (node (node (lf 1140957193) (lf 1103489671985922086) (lf 1140957193) (lf 1140957193)) (lf 16711622837) (lf 3252619) (lf 9150449851752004452406)) (node (node (lf 119307280490633) (lf 7969624018563054534664) (lf 119307280490633) (lf 119307280490633)) (lf 14295801989) (lf 3187075) (lf 1116998268758081600)) (node (node (lf 15503646887) (lf 7969849200743446724620) (lf 15503646887) (lf 15503646887)) (lf 136354006204568) (lf 837753100688637976) (lf 1130496974085505032)) (node (node (lf 35737416622125) (lf 855785096081817648) (lf 35737416622125) (lf 35737416622125)) (lf 925806) (lf 8412580083304722071596) (lf 1130511268676403222))))))
set_option maxRecDepth 524288 in
private def p16920 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec0d48485033e018c26d819703de115423e81c910ca28ec43083491519136e03d8a9d153e065c26d8a99068a0194546807a89a31bdc1f786f888fb054c0278457036e1344269847b08fa13642648a57040d2a8622b828104e20af2546c04f03de115c03e849d094211ec23f84d90996095c5468a4e89b7136c54e8197068a019403d81ef1542294c4168aa303521dfa551ca7f033e2132550ca9d08b62a840cf81e09543071c54e8a99032e0d14032807b08ae07140a68a71153f022404381a90ee9136e54e8a99032e0d14032813d00f6115c26d87f3038207140e3814d0fd2022453844db80ca07bc1ea81530352067c3b787ed010e072453681b707de134c26d8208953b001c09e8250953707243d74a99800e21e4003882b032e001c03d813d0fe20d1403281ef152f06a40cf877d14fe212a473c8850782239a54ac5010929292e525820895271154408881f078228ec40e4a9187de1d12546c245057a0afc1f7820c807f00fc0394a6d80c6013c0a98257036e132428084d294c7048403e806b1487127427f84928da300d403944ef88ae0fa4368400f8046001402d8177090e003c23d84eb0611121604480870ee9001626384cf08f6121424384ef000922ae250807c800b001402d44e1829a071212bc15302ed094622c84570846105c12f82d5057901ee0cb807b000e21d40fc813d0272205403088a1033e06a4521407b88aa0d141a488ad147622aa003c197151a138422c8457000e0b5415e824504ae050409c88a100c61fec0ca8a62800f07d40318a6d14a6115c0c2825103220af415f8141027a01ec52180070f561e943d78a7f0ecd290e41888510f0629fc3fb400780c6072c041800680f7115403d834506960d245218a8f947623aa546c4e114da294c53c4a8b895e0342544c05700020342105c20b00f92a1e0348207092a136e28084da950b29ec03e4a8389fa12ba37cc6fd07e61be253dc4af09fa1282531c787009a07bc0438835102e29ec0728093094628dc06844e18312298a105c4a5041612142704005800a0c22003c1ef08aa081c52684d9000e0134028847b0fe620042688a3b036e0f544014a8180c2018c409485590aa07244494a7589fe12b2531c1e5032e050409e813914f2018c0fa8a7510a21fb4407882710d602241a58a6301ca21540c8877894eb065c0f28a7903ea018c09e814114ea20c43fb88b3069629fc540878294c701345314a818322228253fc04d004e02140728a7d80ae292603e8a49090d29d60cb81e514f2054409c813d0282116c0f081c9032629d253dc7fb119201341a5807c94eb1fec0268a750666230a53cc193112529d60fa806308aa0d141ea8621036e134c23e849f00fa022440683831089217642e877906362182521c1f500c622b4432883f11e20724044834b1499079622b8a76832f116c22b81971486079453a81e114ef055c0e24a7583ca29544664a73877e0c3252ac4570592094415e41e5911e29cc45b8a75032e07940ec889d03e2018c0278457028223ec476807d094211fc2658a4f048a295253aca73116e211c22b80850f4604f453a8a5594aa0af253ac423082e068c12f4a73948621bc447814f032e071c09c882300c229cc5388089108d29ce476814111f529c60f5804f08ae01f452684a1057e11fc15e84cb048a05d2521c1e5032e071c22b81db03ba227445b806303d2050409e88fb1016211c476804d011201f4250847f0996290c4478a4d14af293c15f82450579290e0f2819703b6227403181dd116e07a40a088fb11da04f4405804d108e022403e849d08f613640e3820708ae0afc52182bc896b295c263425389fe131a0f2c7cd032e29b4423808100be116c25a889d03ca050409e813911f6202c411825301ca29c2129c04d11da094c03e81f10306223a538c1990f4529be28084b6896b1f340cb8a6d108e020402f81c708ae11540eb81c510de0074016813910460484034849308f612d40a0813d065a23ec40588f501260e0c0894a6d88b6115c0f18a6b83ce29a60aa81c494cf13fc2754a5f80fa128423f84ed060d065e0cb88cc8b6f12ec0a442538126013452f419794a6227422b88470b6e22dc16482bd048a094c128880b111e01340a981f1032e068c0ba886f0f46131c013808501ca299623d848700ad16de529889d0b6e07244378847033a1e8c025808903d2018c0a0813d027223ec405882311da0394531c09314c301f452fc4a108fe12bc0694a5d82ea296e25884fb099929660688057095a295e27f84868b6f16dc22a861694ab0b244664a5388ae07021ecc3a107b116de0a0813911f6208c42383830fca23d42db833302612946267807d090a1292527c15302e929361038a4b80fa1364524c4ff09391f9608e811f02421f943e68a47807a01ca476c455068e0d0c4768a3b11e9291621e846e887310e42244a4384a22332520c433043a08fa137c445085a11d41378452853f10fc238422b88ae0a7414f822b037d0eb600c801b0759093621f82af049928fe1508a3d82aa06fa51dc2eb065928e6219827704790a8622b82a0946f13ec2584a35843e08f2519c39908c528c623b8462945f0b8c1884a2d82ae06f2515c3e508c510de21b844887db0d3c1a8801e87d70fac1f6807c9453080c2014a2784320a9c1494a2582ae06020e8c20303a1) (ReplayFast.packedGroup 6 0x12c042814701a22a0c25f44d781d61fa20eec4d709f2126a01fc1dd007d07fe26b801109f2120a0dbc13702762024235880a835f06bc3f480f10edd06be07480e70ee9065e402884101ca1e6a0b9c217046502b622a8457015a065c0ff8173026e06bc45287fd009a20dc09d88db036e22540e281e5003a055443e832d10b207ac46a80650686149a0dbc8dd069607a4031808900fa127c45d850109a6064c0db815310f914a60c988ba8a4f29fc26ec8bb095306a43c544a790b2061445d4295838a22520d7c13708b206bc2538423082e116c131825d03ca061413681e1052d06be211841708b60afc14b820104c609740f281ae84030afc22b82950401129e169841188ae104214bc4570bf20aac300417383fe065c056829702e6204214bc81908b2115c0f28297094e17e4155860104da0b3a253c45b094d0a5e40c845b052e129e0f08185102d104614a86ba852f115c14b85f882e7065c0ff845902e60b4c40681ff1022013c0cb8815103207b405684570582022435d852f040e293415984dd09fa132c0bc83fb104507fe0cb8139110620520d7c18503c1065e05681af027202b40d78457032e0af41648816832f02b40d78423082e04f40cb81a504bd065e0a08821027a1f9c4068183031a07944078771032e204c540834b03ea29fa0d7c1af0846105c0ff88190822083c14a81a5095110460ff8819035e108c20b82ab056618042f7826d09510a5e15985ee852b0acc155867c83ff069409b81af0846105c12e81ff041e0a542f741ff8846105c12e81af03fe19f414ac2b3117507fe0d782ab117506be211841708ae17e410786bb035e0a5c09b81a504ba1eba0d7c139052902b60ff813903fe06bc0568295902e203422b8aa1034604f4208857e83ff06bc05681ff052d0806157866c83ff108c20b8457026e069412e866d03fe1bdc35d41ff88b20b420d7c0ad0846105c22b84a70c7204dc53d81ff114a08040d786ba8403116416941ff88ae11643188a7b026e108c20b845703fe06be15781af0cd907fe10081ff038e294c09b84570a52149c3fe8895052a07240e5887d10b21ef40a9819d151a06ec3c587e309aa2a5c07084fd0916015a53dc1370846105c22c8457059e097435d87af8cda1bde15788ba8c73205405684a708ae116436a82030c630b4c35d44a7838e115c52981391026205c550813d094e15fc40684118fce03943b8429991760a560c2818b10b20724452421b8dee2352056c423082e02b4152821b0532086410b87af026e0aac2088295030a29ec131867c852b04dc211841708b20a52208c423082e104453d8a3904ba18c2208c411084618e433e826704791ebe0e384570382204a254c18f04b5086e10d84a9033e205a254c80f0392205414bc1a5102d086e15982a5055604dc211841708b2086c14ac25d05a219f210dc13708b2086c33e81a505a5086e2118417035f064c13140ad852a0a5c10d8219042e06bc25480ad02721dc440b84a78346067440a81c9101d02b60e388190f1604dc3fe87af0f7a2a343f1883701be04dc3fe8a8d0fc6013406884ad096213fc27d84a7099a02b4527803110fa061c42c47af839a072c42c8199114912a63d78819106e04dc3fe808501ca2a5c02581c700ae121c24484ff0a02131c2548a4f10fa02b43de81cd039621640c188a4815b115422b8a8d0fc602b408e811b002601ca546c45508ae2a3254bc45508ae008c01287bd0fc62a3604b812b02351ebe0258063027204f40a087e71042203404280e501a212b425884ff09f6121c251807d068e0d0c3d7881e94f709b413b863094e30864159829494af085c14a48e790260f5440f489783d207ac4384251868e0d0c12847d58faa037c3f6488383fa00123dfc2170461136e26d8a9b0f651ebe22a8a3b0dee2004011879381ca015a3c7c6f7004601aa37cc4fd0995136e0e781cb109911fe25f847d89fa122a23dc455068a0d24128c8851476220a03dc04d00fa29ec06b4005800a001c26d8885032e01ec09e8251041221c403184551476220c1a487f103de2a5c4154005827a001c128819f0009082622b8455112d0016027847d09b604f40cb807b03de11540d480051476200c4328797029e021c01386f908fe08241f3847a88ff013c26e847f09161e4a37cc1c70392003e5298898800b06a426d819700f607bc002886510c21e3c1a483c10ef221840278333065e1ebc42e800e800b065c03d813d09b61be402781ef000e053c002879711ce021c013847b82ee131c23d84870f27015c072883e800b065c03d813d09b61be423e83f300f61e3c0a7804f032e07bc0bb84c708f6121c0028793004e015c072883c8f1f021c04183330ecd00160cb8349098e11ec249807b000a0ccc19787670f1e017c0e7802f00d90016263847b0926009c002831b06660cbc3df873f80be073c03646f9809e07bc40187ed0ede20040a7808706920f040bb800506360cbc3ff447d88fa136c03d8007032e115c22a841f082e1be451d83c90e7e21c444bc1c5003a0cb239fc4551476115c196801d038a225c1e0873e8df3115c44c8885038207140e3814d107e04e4044881f00c20504538834b11e111f6003813d08fa094237bc45514760ccc3e1447d80c6136c09e819700f607bc003845508fa22143f8882b14762a5c1a4888288fb)) (q (ReplayFast.packedGroup 6 0xb6c0c088d0852b115c0a6815305290946067800902860944468831f072e2362128c0091032024c07280850096034c25684ff097605240c0c12106721ef2045c2bf08ae008412282bd055e21f2010c0e5010a0024025808b0302204403085ef095a12c427f84fb090e128c23d807d0042212c01fc02700ad0086042804b00ae008401187b1007e01cc43a81db112d061601182508303060407280850012002c0fc8822830306dc0c080e5010a012c2f784ad09fe121c0c287b70046015a0dbc0e5010a07ac0054185809603942f784ad09fe121c04281850016015c0fc8027036d09460908068836f22740eb886e830b039404281f10015022e04580090262060602580e5030217bc25684ff090e0394042804b0016015c0f581f103f2009c3d786f71139060607280850012002c0f581f1102a1bdc409408b801204c408e80e5010a033c025881100c2024c2f784b1095e13ec27e84a309720444089808b06662212045c0610846105c1c1888b0282098c43e820105520c8403e400988aa115c09c813b001206dc0c0808b0c7221f4445882b0f2621344388a53038a071c00c801d02360cb408e888500ca0614160887514f61bdc27d87b1093201a20c2c0e50f2618e40a38527098218c427d87d909322a3403487b0811707940c28251153e022a128c06300be01940d8c7b306662262045c1e5030206dc09c804b01162254416808501ca094403e84a1036213f40008a8a84a307940fd889c836306dc0f2882d01ca0214185408b836e04e409b804b08aa115c128808b09ae039441a8837055a1f440f98023012e01f408d849d023a13fc249806903962182045c251030206dc09c804b0116000454b80d103e62a12045c251030206dc025845508ae06c408d808b14b1094603f825083eb012c53e41e983e607a445241b18272012c0d88251061601f40f981f511b90c2e0258a64855b1eac54687d084a3042c05680850f560ccc42c883e8363047408580ad009601fc12881b114f9094603f8181036e012c034849709fa12bc06a418583ca06040db813b0272012c46d88451136021403181f3030a01f424e84a109fe13f425d84af11060b04464818b1165061609d8455055a23c451d88eb069223ea0c0c1b7001204ec09c804b08aa0914128888b11b621140f2808501ca226c464806303e60614435802714fe015c24384ff09d60ab44788a3b065a23ac00e82d705ca060447183bf06360c2a156c34511f509460db80090272012c22a84570a5e18e443e882b01ca09443c9884d10e2294c0e281c70032007408d832d023a221403282ad0a02125403487b10dee21d416081ed14990ab624f84bd00fa0ab40a3484d80121e4c12881b71056039409c887d0c72012c03181f314f91e4e01180250f622a343ec425188aa0942297ca9f036e04e4025852f09d613fc243884d004e224c3c9883691272134013852f09d613fc24381e5036e012c449882d0f2702143c948938a5e13b427e84a10096014c03181f314e601f4042848510c3062c418485987aa211a426c52f09da13f425081390096224c0c2884d10b2209c03181f310c1224e29784ed09fa12840f2813911260624031885914e7012c0f9883510c3021403e485d85820832297c52f14e60624025805308aa219451d832d10c20b5c172885d060d21360f28893030a2132539c04b027209142978a7303ca2a2453c4a7388aa235451d832d11a6007416b8a7303012a2603181b703e629fc0c988348a5f07940db810b015a04e4032852f07aa225441681fb1126061453f884c8a5f14bc527c86f030a2332297c06503ca06dc09c88dd108e22740f98a7e89c30c6c184407788ae293c0ba84e10fe500260db8053001201dc0428485106101de03b813b026e012c22a8457153607dc00584d701ca1f444228a8d012e1eac08d805f023a123c26784f90a5d123e22b8a4f02ea1384416400b8096123c27c84cf02ea002c0018a58801301dc09d804b08ae2a6c0fb8a9d00122114072848f09f2133c527817509c2226a247c04b091e12cc5444a9d953607dc03b804b010a01fc3d58a8d0dee1f4441680e1011a293c52d80d080132a6c0fb807700962a7427d84a3099a05d4004807d153f0d2c4764a9d953601dc53d846b108d2a6e03b813900962a5c41b808501ca015c24384ff095a0352333c45508ae0aac3334a99907e28ec41e4a7b8962012c07280d494d320b40eb88269107012c22a845701ca03440a3808b110501de03b81b7826e04e40db87fc94cb299424e4a438dee1e923f1c45506860d1c4018a3b100101de09c804b08aa115c1248a97106e02140728057090e122427f8501093a12b424a87e300ee07ac0f888a5112a294c37b81c5038e1ef400c80691107047408d47e3827220dc072804b11061f8c04680d2910704e441b80850276236c025845508ae2a3404b87bd0236017c08e807d06860d1c3c788d49083229412487f6900b080435d47af88ae2144534889089e313c441141d782aa075a278c28f113913a627e84e889cf139c27846f788ae07640e0447b88f6223a33eca4300f918e6042882a8c63023c0468811026e1fc2300c891051e22920ebc45703ae070a26bc0e109ad06be23f8146832f06bc0cb45f988fa125a2f7c09301a115fe14781b48a5f129424d807d06860d1c3c7883e8a4f) (ReplayFast.packedGroup 6 0x13f414786bb09da0f540b14115821e211c02580090042043c00381e5022220dc5408115105a0f54245807d094213f427681638916012c22a83f3107e28ec196883d05ae0b94184831b1075055612582470819045654080ad105a0a3c08a84d30a02127c245807c822b115c0dc82030da9043e0108007021e0b04294410f8042001c22c82d3021e05540f2811100122a04025845508b6115c0c081631046227427881150d6a1aec0f18a4d06420ccc47a4163801200840f28a810096058a0c0c00900420794540804b11ba058e1f88a4c82ab00840f28155112a07242534155840600840f2800908ae055435d841109e205fc2684155804207941f4889d0392293a087c4590042001c16981e50012115422b815502c61bbc35e86fd03662274409889508d6043c08682b3113604fc3f980e50a4d058e0f282c1053222520aac02103ca001c088845905a60024025845b02c60b040aa881900ce048409881e30b71058e540845704161af437e83f909e223720aac2c111ba05541a2834904350556004802103ca2a040258a4a82a7127403e411585820a3c2fa411183d207b444a407788ae05340a9847a8043008409e807701af035c0fc81fb10f9035e44781f711b901de06b8021027a01dc004804b08ae06044478823108e237447d88ed00c201f424e84ff090e130c088889d038a07040a68155038e21bc013803f041a058c07883bf075e233447c845107a10446004882300c2012c476807d093e140426984b7051e054c0da81c70fca044408a8001070623d453183330f99060606b8021027a01dc00484550302222c46d8821030a226c1478197068a0d2454788f0832f061444d815300122084030804b08aa01f424f84a10a0213f426984ed03760f544788a3b065a23ac16b82e507821384471418580122084030804b08aa115c0e2801d029a0cb44788345041a0efc1e0831111d5060606b8021027a06140cb818104ae04f4235829484af0d2c0258061027a08341e0846b077e115c4698895038a007418b4197804204f4004846b1031061622c8021027a0614169834b0012018c0cb88111032203440a815305820b220c2c34b01ae00240258455030a02b440882571502204c473807d07aa28ec19684a11526207416b82e509fa206c27684e084af00240258457038a1bdc00e814d0f4e017c10683bf07820c4440e41858696035c010804b08ae018403e849d094213fc27e84870996065c0c2882b105a29a40e2803f0032123c06e824501b506161a580d70096018403e8197093a13fc2498021027a11ac0308457112a070437b81c7030a1ef20cbc34b01ae012c030807d094213f426584ed093e140427a849d09fe124c010813d08aa065c51d832d05ae0b941998291056a095c3e181210f1d0ad603088810f6200a4090806a84af012c1e082568523012c415883d10760f04270419780c20d2c22a845708d623541c183d50d9a0ca41488465032d033e22a8457019e20da06bc021027a01dc004845508ae0214043807f101a20dc422884710621eac37b8333105a033e41f828f07aa0e0c366402180ee0084004804b08ae1f9c3f8880900c2035c3f180cf0fe6071400e880b03f20ad4106808700fe290c3fb42b5877e0f0418b8800841b29440bb40cf8042202c01087f103e201dc40487e300121f9c030804b08aa115c067880307060f54366846505221fa4042807d093e140427a8329032f0b7c170840c819f00243f380610096115451d832d10020b5c17283c10ffe0c6c18484ed09fa128403e80850fd101de010813f02821ff43f480770ff60b040d287f680ef008409f87f101ae00243f3806102821ff40fb87e9010a108c20b82630096115403b8177032e1fdc40583c1100228ec401834500fa127424f84ff0a02124c26980cf0fe60a3c1ea81ba832f035c00487e700c21ff422c81fd05a6104440583f50591035e22b814d02a607143f940778096008409f81410ffa00243f387f10fd2021403b806103ee108c20b826308b2133c26384f909fe129426c80d710820b4c106841107d6202a06bc13f00421fa404280090fce01843f881410ffa07dc02584cf09f2129403e84cb09fa135424d80cf0fe6054c14781bb07f2202a067c009027e1f9c03087e9010a115c0e086f7038e06143d2407780c207dc22a845700ee133c26584f909fa1294271807d056a0a3c3f981c5003a0cb4401834510150086010847901ae065c15280cf0012050a245c455068a0d2454c4197832e122a24ac1c70381122e004880c81af035c0108836859307e4025808700fa127425084ff09fa1364265820d02ee0f9c1df84d081af0084004880d01ae20d4164800488f7071441640d788f2008422b82bd048a035c0fc884681af012c049848f099e13e425980d6832f09240fb80cf0096014c1cb81970bde12c427d84cd091d11e6010882a86170abc33242a9855e199a128c45508ae19dc15986b4830311ac43e402180420394042804b030212fc27e848b095e015c072804b0002034a0c0c08501ca052a01fc04b007d022e14782b48043115c15f8021048a0af40458249052a09440048819012601840728085009611541548059090e13fc23c801105ae0cb40c088d48553008c01487bd067223420c0c00910320184042804b00b2121c24584ff09fa11e425f80110292))) (q (q (ReplayFast.packedGroup 6 0x13fc0a9424389fe13ca120c4fb098108fe28084c480231204008407d810a012c03e423d8866090210dc4570539082e2188368840311541c541e988aa0e320f1c455071d075e22a8388838310bc1de41b988620db20d7c43106cd068e218836a833b10cc11f41978866090a0c8c4330479062e2168452830b115c151418388ae0a6a0c0c4331469051e175830e800f001c3cd4115800e1e5a088c0070efd043e003878a819f0f8423140ad81ea00c2045c0dd006101f60d780568063025406d400f87ca0782004c00f1186003c45d80090116003c0aa80650216108c20b813704ba02b422c82cf04a20c8401881e5030e044403e8111114220d4026808905822154526407d80ca04dc3f487f7030a0b040c140318012003c0458155034200c203bc05f0106073c0168068801f00240458077000e1e5c0c88885033a21940a788d5022a04dc401804d049205d426384ff09b2108c20b8263115a042c056845908ae0b4c41f80890582198410381b3038e003a03bc1a9030100c622c82d3026e033c211841704c60604032810b015a045412883210646061408788311056209c1248077091e133c27c84a5090601f404182ad011a00c2087c115026e033c0878a8d03160224160807d149a12740e384ff14a61b4425d811d028d043e08781d7032e0b0426d8a4c832f1edc4288891039a00b40364147828e037c3ea81c90fb5062e06788750fbe2144420814f14ba03420c2c1370fd21fdc3f68089058229340e381c914a61fca0c0c065021602b409b80070846105c22c878b0f061dbc0f6804d05a612143ba81810582294c0f281c704c62934190824a83070794138852c8303019409b80070f0612143b78775009a0b040c0876b011a037c09d879f068629820c0c0070efe1e0c22a845b08ae2a343b381e303960a5c2fe813b0bea0f5c0f4879e81a3023406f80d0806300c400841638036004c1814155800e1e1a045c007052a00240d3808a819f013402787f08117001c3d1813b05310026003800901161dc40c888168117022c29480088117116404582d30012079406788ad107e2264160828f0345043e04480810f6d033e004808b08b20b4c0ca81e5000e06043c1408b8012001c0878009000e033c004818d000e1e8c00381e50efe0a3c1ea845908ae1b540cb818b02fe0b44045410f831a1e2a067c18d0f2d00260048817000e06a43b8403b80760172004c009019d035e00384a8819f001c26e408b88ae0a3c164407b839e020c526400981ae04540308423082e116422b82d300f6221445688f5107e013c1608089001223c409f8263100610441248661051e0fe41f48899092a082a03dc45901ae0b4c0038457019e04fc03d81c101161dd40d488348117071c211841704c609441c2811500c2043c160808908220c840c183d302c61fc40aa808a8307223c0b1c04f1499043e211841704c6115c43a88b71082022c10082ab07d219ba045c251070a115c087841080f7108c20b826308b20b4c08a845702c601ec415882d108e1fa4124818280f7094403082c1011210441908271009a01f425184fb09ca022c1ea807b10e1022e447889d0492022a0b1c4570522180440240cf81ae033c10d410f87a6058c33040cf81ae033c1548185021e06e20c2c1851089043e01a845905a6043c0308089009e04541a2807d093a13fc25d82c100ba03740a5410f8112013c08a806111f62a7c1c1807d021e092c250824509fa132c0ce8175029e21ba067c45905a604c4067884708d62112067c45508ae0b04146846b019e1f22146c45511f61f341c181210b9d05de027817683af116c22b8a6b0381033e09085cf0b9a033c2e84181800e115c3d1877f0eea0f5414781808347115c3594185870606a4087c423082e116412d82cf04a1035e22b80d71032207c4088065009e07dc087882303ae1bdc0e08345101e1e9c0e3802d00da020440640d7851a035c00387970346230a06bc0d7030a075c37b81a700c2001c3be87a30eea1de43b3804f068a00b40408a62830b108c20b82b504c60612164c3d510090ad609f81a705510a360038294830b069c0c24183851e060a0c2c0070efe0a3c0c24163851a058a154c0070f460a66235879e80db19f4036428b8b8e0abc2e64185800e115c3be876f030a1e8a067c28d070a119c06741e988d20a2c0f44295834e1e2a138c27110150a46456889107aa22da0f4c381081904460f48111112109c61ea87f284af299c243425185520942125c2c104a1091e138825a843722dc23588b283ff0e8c1ed41bb8a0213d20dcc88b08d6223a0dac4550659065e1f7845709de1b4a0c2c24903070f54336418185821aea03dc06100f5058e233840c80170924005411583da07dc43a407b8126092403d40cf87a61032010c02300d9002623588f4800f0024003807f00421e9c19981148043001c0438085004220c40678a551069033e003808500fe1eac199883f019e0b6c19c883a819f001c042807f0f560ccc41f802103ca20b442383d5010e20c403a8009150220dc067828f108a04fc3f4809302c6060c41341638096009c0a881ff0375001e010818f000d045601081e50012043e05688e71045001e003802103262282003c10f0042001c41b8115004207940038111021e0024540804b08b2115c423848b00fa1284406882d05a6) (ReplayFast.packedGroup 6 0xd6c2f686a107ce0f3434e435b8bfa0d6c2028735055e0fd21adc35b0146116435e86568bfb1bbc37686390bf919b622b84f90cde0aee15d866c8cdf07a4392866f0e451a3e1a6872087cf0f9c1ec4649817e1b4a309c6490d1e173430943ab842617421d4c3a907551cb617c81a28e57057c11a8231014610241da81a289df02fc277471182ca05a400f463987d20f62249c6390cb91006121849287b3122c20081c90c8107460e883d888e30e4423846658312097a0e8c1d107aa19921dac2f3076907a608c822b03d21bf619a81308d0b057c1188409076519061d083da8c171a1430585cd0c811bde17a82e68dc302a424e46d5807a0322277c4ef0339027e04f80da8da7099c0ce46cd84fa114a337c6e107d219ba35ec3e90b6d1aee21e870688bf117c16a41c185f6070235ac33902691a8e1d183e707b511a61d183f308d22912345c7350cfa1cca123c447048d19f61f483fe8cef0fbc1ff422b828208aa337c5b70d1519b611281170435199e1f7866584061002330c15f08c91916310874b0b9a1a7a31cc5cd0d5918c635185cd0c4918060df82a08beb029409445ef8112133a2f2c2af0585175e1a68736848f05fc12345d182be08c2190c15f0641173e0af848a8b9b057c14c423384660d722e3c3c907a1076e0ed81d9035516fe05181728b73006c00b80c889f310b427c45b7887e1656157846e8aff0dc43844561854a11ba2a1c72d07de1ca22a0c3e907e61c42142c28505a114e61f483f30e5514be0238302819b10b406644ed841e079a180c4370e8d05be180816f038112e64ca899d08d6266a241c5e501561cc222ac3ef1489102e17a84828467102c11942e981020ba204ec0950139107e04084ec87d700b439f4161804e058214bc1f3052d0a56044829481a300ac25c404d809a0342010c07f00410796030845500ca207c51d881d00c6204c0f288111046107c20b83ea865b115422b811b00360cb4296c1390011146610f818284d302dc13443eb87820f2429a4381870214821c7c15f07650e061f083810a7614e40328063071d0e061f583e507021462291c379031514861f0852307021482294c42904bd149e2a1854106e2153a280c3ef07d21c3a27fca5b01a90eae1d5801e82af055c0df44fd87de11ba27dc215081913e6239846289db00ac27644f580be01944b844f3811211ea278c08d01a5002e0f58087001513be0cf823c858f080c16344e5810a1392154c2a9097d12e6092808100d5092e12584b889db049418340af8056020405744eb884a068a0dbc249036d139607282e100ad05d60a7817489c706cc51344e187de0abc52244dd810e07ac0a9847b090e000402b44db82be08d2067c42f019d135e1cd846289ab07dc00544d3804629f2268c9af01ca2722057c125015d133e0a7820c85cf0d341ac40af80d60b9c057435f85ea0d7a265c9a5124203944e044c79266039c48644c581be2432261c4c301ca03ac4c144c3931203844cf429f855e0a7a1f1c3e302da0f7e1ef8190841b07ac10644c1829e07e40bb4035806a017225bc4b70982152405485d6898302940558594896f15842df80a70c8912d622b846289671114139818a89630bd4257c3a1076109a61348a40895b0e7c1d844ab844602d411e44a9855e0b12253c1fd0801129649189e50636279a251c167032d128610c82b302b5127e0e78972893b0854119449b82be1efa24bc0ab0465123e09980a30465122e1d083b28247123c245898b024625a2247c48f137112562198462891f261c09289668917047c090895685270fcc522415b83660a4a0acc15902b610aa0b0c14f02c1121605c8196807300e402e448387420ed2240c203058509461c18250856b00cc15a447f811a024c4a5447b809a298223cc44504d6062a234c3db054a06b40c1446783660fa44fe4465873e0eca22dc20f05a9116613f819c88a702dc0ce441182ce06421fcc0bb04f20672066c47508c5031e0668013018d0fd61f4846e862f0bac18b43f188aa118a1f5c05f00c607560af81d487bf109c0e041d380be018c0e943dd843e08f21ebc07102690f4e13c8196877b0bf40d1424f842a0abc12743bb85fa07021c7c3e907b90e3608c820086db0184032836c871702fc11e41d38406074a1c4c0ab02510e1e2188462870301940318380870b083c167438187420f7a1b6c34d070d0dae12b805a86d300ac026808106d2034453a849286d30494034436787ca0cfa174c06905d20522194c2c100f90bbe17782ed08550c9e0a7803f096a05d2192c21d03210c8e53a85b686430e7c1da431180fe008c02b430d818a033404c819086130b641464307829201ac174ca9509790b9e125849685c311fc0a4401181a628dc00842df85c60c3a164c1530b6d0ad61ab80ae851310cc2168288813b006404e819d02e10ab600182a988fa015a151c3bb053b0b8c181429b85d20b9c2154299842a08c2130c083005a073c14c425984b21074130429980be2a1a03dc05f00f501b602f806c841b013c106429780c615fa14ac1ed10b9008602f802083e307c4536405b8096016a02bc04b00ad0166025805882eb013c0ba411380c2044a034c05f00d10a460328326851b0144183427180a20c320bcc04f02f1034e02680d281ab013406a425180ca0c92035c05f00d5092e27e84aa82a7)) (q (ReplayFast.packedGroup 6 0xc5c4ad4295836e25244a68085026e252c030813f12c219a44a881f7009e037434e869f12aa1144347895b068e054c26c81a512a60ffc14a41b7836e03944a641b78cd2254412481f7129a02140db83270d711af60cd894e8d73253c0cd89528d4304f44a680e5129105660ac81c4862f0d0c18b895c8cc7198c47e469f92be03c44a6469d929a03944a4813d12ae04fc23589608d1f0b7c187837f05da068a341c953034a255233cc1ed02a519ae177830e83e307240f8466983262552331c1a912a919260c88a41008603122f3c5e70cf20acc35b45e7855e0aac33445b58c920abc155866a8b67273448c80e9133d154607480ef01e2260229ec53d0aa216d405485b28aa3029405385e68a7b155429e80ab0aa11346268892c8bb3011406545c18082198a006c00d05190a861508139030515ae2a585d901521702277c4ef0ad5102e157840a84af06cc320405b8046095c02d45f9938e03944d644eb81c2265217ec2fd09d60eea2b6c35303c7078c0ebc13b03ad07860b381e08abb10bc209840f085a0f440c783c8804317e4010453f8aba15b4055853e8c47095c311467b834e0b520fcc1f903d622d2338c14f0cdf07ac0bb466d82820e72082c1050352041a331c42f08620a722e2c5dd015217122a2c55f0a8a02ac2c9465d85060e1232bc087007d12ae09d84aa84c30b040f6826087b70fa41ed43eb89922a541f5409b812e026c100465184ce0c920bcc1f702f1192635c82b30cf5016e03f805a89bf090426f44c7898e03c407289b28c8b191407880e51355191648580e712510c16028830502a518fe00c80c28c77008c27245fb82b206f2154c2a9029517a60118058887710ec340429b8bd205cc2fd422d803a006c116829a8c7300dc064463381b6004c02e44f78176065a1c9c04702e102c6202801f01620672089c393022629bc27b463187da06ba132c2651481189613283248c470d0416e828c8c43023c089461793d60924502410b8216295a20cc2810211097e213841904bd17f649183c1125d13c6218842b06c608f2142c4750509133606f84f086cf01c41b3416f87ca05ba1ddc3e107750fae04183ea84eb111423982750bf9000e266848d00ae000c0bb46138862183e1bf88c48c1700dc02e460983fa100a2fec37d031517ce111819c8bdb0dec1ce45d180820114096457f855611ba2b4ca6f091113be155856889bb011406444c58dbe0dc436d44c3898624642628904893f27dc24f89d48957050410d449393fe25dc0e789d8881b087c0ce4009826204d420680970272011400482e5003d123e247898d120e03944c2448f88b2244407589a288b3037c070891c881b007409c81b5836a002212dc25f027a096a127c43f049d0ed615582c4846b08d41da440b8556198a204ca0313ba07244fd40b38166007a202c2210446007a114c2270452007a1ecc04f09b90ed635f82b30cfd0e86255823d0442007a1c7c0bf032d0c2e05b819684d30aac1854235855e0aac33840998132026c215422b812e04c20f4c1d106de07a423b822b073907a621b81d106de07a411a84050e8d08d621b81d106de07a411a84050c3d08d611a81e9071e0e840e84235846a07a41128648846b074413483b5046a1d1a134c43703a207a4134861f07430dbc202426983d207441da8269071f173c1c7426984d20e841ec83750c7216821ecc6390e3d0ed60e8836f080a07a21d0c36f074209a41d5c7210b460dcc38643a188e611e20f4c43703d10e361b883770b250d6e30683750aad08d62bf871c83d308d40f4838d06b6181431686bd0be50d6e1c6838f0b9a18e4357434d8662118a0f4c473085a07a211ac1d1069a087c1ad86cd04690d6e219847303d108d639085a3046a0dcc384423586e61b6c38586bd0d0108c609b812e83a3112c1ec835b074207441d5862b0cba057c11a8231014610241da81b887570d6c1ec83ab044a0e3c08b82a1026206b403381d50c820fa431643ab86b60f641c683ab071d101623984b287b30744239843103d3045c0f443ab8c3e174410a869a874307441bc835b0e8e0de41c7848b02be187a1c7c65f0c7217aa1c6c4930c5507a622b81e886b707441a6c21f09dd074622581d085771c440c841e9857604c20e8c1d1069a07a215dc33b08c507a61128415042610a422b835b08ee118c1ec8747074207a415d868f08190d6e112821f04260d6c1c6838f07421d1a1c7c6310d1e07a4206438d88520e541c6435b8c76197432f86bd0c650d361c78225043e184c1ad83ab069a19121d5c45709f2084c214811903c60cd4247435b843e19421a6c34d06b50e3e112821f071e101420585ed075617f2205c4590c2e057c205815f05321a0a2fec2e705ea181a2f6c6f70c791166258863e871f087c30683a1071e190a202c45709f210a41ecc1190dfa078a1adc35905ea182a15bc3e90e6107460e882b68457045c11542bb8c4a18e43a942b78e8e1d241f483d90c3d07a621f869a83a307440f4871d0dee1c220f4c1d1056e07a437b870a856f07a425883e907b2181a0f4c71f07d20f6430641d183a207a439982b70c1e12c430442b78c721cd20f4c119056e086a0e8c2bb08ae13e40f485fd03a2188434f874f055e12020e8c45709f207a42fe866d06b607442e685b707d2188a0e8c5ed0d42057c1f481d086b7) (ReplayFast.packedGroup 6 0xc6416c8917128a09444a342d59282250c48a82db04a105be23a82d482db05b40b782bb8cfa1d22149c36505f20f62110c221057507860a783eb0cdd05be0b783d3079a0f3c0f087410e7618741f98641052606b40d982a50a321b2a12bc42705e105b6203847702da0dbc1ba84790c8e09ec22f818b0886068412b8541136a24dc074858684af095c1f1893684af0fa41f9874082db05b4386827702da0dfc1d883cb09b107ce1868a0a82db0f340b684190a0209ec1e781f30da61c1436082570c0d0f9e2c5855307ce16220b6c419079a0f3c13d816d03e61b4c24a84b10d2a1b2439c82b30525125613d81f30da61b0c13d83cd03e61c6c2bc860c88331c2c38f83cf09621cea203c4070e1a09e4203841909b20fa4466849489b31c84258873c88331d24203c2790b9211dc1be85db033210621f1c31f063a283c5178a168763198c50c430d92660c6c50942658dce09943a341f3841e1a8c358816703e60c321acc2f506b2101c1d842658e8a05be13d84750ce905b613d862504ca087422285f3012a199205cc16f02da0f8c0c880b909c507061d8840706b905be0b683e5047a05bc21381c082df05b411e84d9084e05ba271c2fb08090f66110819c8777036c26141858eb213843aa40ab81560f642cc415382a606121d2c61909c61b221c5c38b0ad90bf61dd83a505f9088621482208cbb0dec35e465188ea1972324c34f0e5916ce04385b28be70874324406783fa019a2f4c0890cf1131e52985fa88ff066c2e4445f806217cc06d41e18d6207821f6c1a508fd07ce01e803703e606aa0f0c20f0d4609dc06083ed14ee117c0f043ed82ce01740d5423b82ca05a411d83ec82ff05fc12d422184421b642638404803309f4202801881630d3c15d40198162006415d458384ee11621a8c0db00620d441054109827a042220cc5e9027a10622b8c571055e160a273c9ad01d224aa05ec38309cd02ce05e816902ca02ca05ec191032e02f420240b3816610140ce45ff843e06042ff8139147d17fe10f8181147a060a2b5c2210ad512862ff86f109421ada234c16b0ca10e9e1128468874b0e941d386d8875b0eb404c46d981821b6212ec22504ba086a36cc0b5003d1b4e10f8a3904ee05a451f840d0d9b025c06246bd8502116235cc2810b911ac610f8277082112a60a284a888e311c41ce46a384ee128a350c43b0e191a0e21b870c88b31a0c22c4673825e04dc083440b881619cc20582b30d611a7e4db893d01ca27421e9c0bb07a510ee21d844887db0fb41054645817e1032212c645138908c60d08230875f109421483ae8d3b00d409a468f82720cec098456b8ad608f212ec13704b9193610f827d0821188633481e88b9f173c303461787ca03322f6c43314550a5e21683d083bb0be40d74069805a07340a8806903ba0a5a059c0bd016517a613c8326892b0f8424a454d8a9a06722e4c47705a915a62b4823c8b8b153411e456d817e068a2b4c429034511fe038847e8acf185c4d94565817e153e0d1842903390fe6221818a87a70fe41e982230e220fe4214872c8a9b10a410544c58312171a0e4c1c912d90d5626286ea86a70d541a9801e854f1abc38082a70db113ae1f48a2289cf02742b4805689bf13ac49540e181c2134a1e4c087009607bc1a48a7c81570f642a680ab0ac90286050832b0809015e012808501d6015a1c5c429069e0d44388838a875f19ac1e4410d821a29c2151c0e71201011e02382a285170ebc14542078112081c26f814a875f0aac15985c883ef07dc2e280a7014a19320fbc59b0a9e02ac2b341f3831e29dc0ef415983ee07cc4ef411b883a1054211842902b10286050811a86570cac2b641e9875e07a20e8c3af03a1124623b85ec88b311dc1ce43ab80fe17a204ec11f0c41004e009809c81c7038c22c437586ea0eaa231c4e70922015a07ec0fd0c150b2e16584628a53106c294464788ea191a341c141064d09b6136832688d703740e543ff88d60ffa33ac60905a919a61f284b48cc7198c3b083f30ec5198e1f483ef0ebd17e62fc892a89a7017c025807f09a5125623b849486eb0e342c383750e05072e1b281ca8c97046430043259386269c072892284d709ac192464784f6176e0c8841d031516e607280e711fd0ad607682b483af075c08d41cb808a16e4181406780ce072c24f456b802a006406245638ad6176c05380ab0ac5176e2cb80a50c8d170e13486de84a30d0c12845b3809607ac53e457983661a8a177c2ef062513fe134867489df00740e140ff81fe182a26cc4050479131e17f81a289770514162447f87ca079a061c01b002e030a1ecc3d9014e02a42e143d98bb60294325432788ee0b4218bc4c70b6508c61188102852b115c1c3424981ba031c26141c5811207120bcc4ef055e0acc2bc404d8492013452d8178838b07bc45541b78582052a0a9c21b0389013e04280f100b100fe12484ff02f1000e331866912a2013c001895702720504350894d129625840428061007e256c0a98955034a0b7c4a9895903d600a453e41538696258a01fc00312ae04e44a58061129a02140a08961027a252423f86a10cd225441a380d307b228dc4a9848d007e1af2001c683052a253404282c102960a540db8949129a021409b894b00c204fc4b0866912a207dc02784bb0482054c0018347077e)))) (q (q (q (ReplayFast.packedGroup 6 0x74431480b7008101260378048816f1bd415786a8816b1bfc15786ac816305bc1b9873114521b8a020c75d09021bd2007c013033e010400785690c920bfc1d0400f802609fc13e837f001d0106009816d04fe09f40208437046a02dc3a4867d0dfe12ec2f1404182da004c0cf800f04fe09f41bf82370866030405a83a900820e6c334404188ae13c421a8041086e1d241ff8168808310dc3a4861f08060fd410186fe801f004c0c9819f034a05b413f827d02b617141ee83bf047a10a410980410236003a020c4370d4202c415e8041016602e40a381e2817310dc05c404185e60434195830300820dd44f88a0313ba07844bf415b8026064c0cf81a504fa09fc0b6815d02b61a8415e8437046a058400e830f01660cdc19c81e70c3e1d2451486ea82d31d2423683e90dfe0a7c356415b82da004c13f827d034a067c0c9815d086e056c179835d0e7905962d783e90b61058620c81dc82bb058415e86a10162057405983df061d05862b58237086608bc0b28169043605741ef83bf08f205ac0e3866907ca0e640f3803d06661b341ba830f099610941ec814f03d605dc26481bb047e058416a893e82d705a410d86010d9a00f40c0816b04f10606265845f084a073c1e9416b86e61a4c25486e282d30c341f1416588760e34225415b802608ec1ee843302b605f422b81af08360eba0aec3df0761056e06086308167056c059849482b7286c49c831d1439043614984af021902e6149810d09620aea05bc47f0b5d02ce18f8319127502c614585c302b6029c0bc401986a60802009c0b1003202cc0b28019002602dc1be867280270594009801902ba067409a842309f20cd419e83150171057600c816502da0af400f801b01b6182c08784f9023a0cec0ae4165802605b421b82bd05e1004e00c83cd0026087c3228181081a104422983cb02ca00c421b864b03420dd41bf83170b5a166c2d286f707c5057649589c7135a18ec4bb4013803205740ce80bf082206441e58453002605b415e83cd034206241ba837f0ace10dc15e8235062615da0aec01902d205740594169816e08c4185415d879a088c0b682bd0032036c0ae82e3078e15941ba837f0ace0af421b82350d5a13ac357415d879a0f2c213841d02ba13140cb415d80320f340b680bf057a0dfc17e40bb8a72150a05cc42904ad007e27f82b304d21aca00cc01f003219342ff4019803e02ec05c801f0176059c00c837d0441006600f80bb02ce13dc0b48019065605b421b810d046a128c05182bd0d420a4c50382b705ea0cc20adc5e70b860d8c1af40bb803e05a405d816b05f6006205dc01f017605b40ad81c106fa08840ae83710d2a12841d2818486e3136424583b707660fe417a839f0e5107060b6837082b70f340b6801f086e08d40ad80bb086e08d435081c102ba122c3a341c1832e0644051821303820aea1c7c47307390dc621b8663046a291410c4363846a0dc42e1435d895e1d1a05dc37b01750cc62eb835c817702ec2a641c185ea07020b4c1690909086621b86630df616dc355415b8d9e1aa43ad82190d9e056c31442bb85761852189c4e71409007e22c801e83bb077436c430d8ba60c3425d86dc861b10ec36e82af0d0d007e00f80b1843e10442ff401f803e02c40ce841d061a07ce239818a8163007c058816d057a07cc1e783cb086e08d43318375144507ce05883df02da007c1d8830d08e60f340c58313086a11c40bc840b03e60dcc2e1430d82da02c400f82bd05fb0dd421b84de85f328844fd83d514450aee397815b0d89007e058801f0822108c1bf84730bd9028621b8234803f05b415e82f9032e06740ae816502d605a42118223003e0aec06d83cd098605e417e80a105e613e41db833d0246152217ec427084610a41f384f885f30aec1e68031079e05b415e82f9081617e418642f9857600c41e7836f016205b415e82f9079e05b41b785e706b2170a17cc5f90b3a0d642c942f1846a198c50342bb81620dfa110c4730bb502c615d854d057602d40588221035d02c621480b084430be411042bb82da0dbc1bc82bb032e06742a7815d02d6088c17980db057a112c11a838f080d0aee15d816b05f90aee05a837905e21c4419582ba85e30de41b283630182064420283d10322108c2198437084e135c3a4833105e218241ad44df846a281226cc4650b69004e00980da843704dc09e821a892b24f418d8a1e88ff19f42d844598072017401b819687f31c3c22a8712871f137c4d6410d8bc21d34367810d0d510d6e1e381aa85270fe4356427b8e2a19f438b42798a4e0dcc1bb85dc84ef0d6c0b7c61506e6156a0b6c27902da069c0b7416d84ee09e40b684590b9206641c7830b06fd09e60b6827904f611fc13d83270322108c34784f884f3160c0b6827708ee09e41bf82930ac911e62d785ad0962166a1e9c3d30c55117e4b285b912d5110e21982370cd509e605b8278883310a41a786d90479101e1db85ac857710dc34d82bb07f3178c36b810d0ea10f9e18a833105e10c36186858c82db10dc0b6426588ea0fe20b6c2bf02da09921f1c43b0b2105be13d816e87630114181427984f20ec416843d987b224921efc01b002e03121ecc9f3063627d217dc3e105f60f7a1e9c615096218a21d8c13d02050096012802300050c361f3858e829702140a542d585aa) (ReplayFast.packedGroup 6 0x3600689c280b3248c022c1a713c100f60008991010200640e0400d866600344b78499048202040008991024a00640a440378002015c4c8400d8002264419980d112dd0006000801b008a0c3c4f34001808a279c01e89e5001a27ac00080b1063e248c01b800f0196013e0d7834f061d0126014804e808b00344f5803d0072279201ec0b105be279c19c896f001a27ac00c831d124606840d389c313a6278401681cf00920ba44f18121027226ea006c00d007a01644f2804506ca0a741f080be80b3016407f8923007a25bc011807f00320e5c4e189ed00b627a402e89bb00d6052c15f813913c60b0410889e080d7006425f847d06210176090818080b7051c0064059838e000407f8923007a25bc011800d003221dc1cd89c307ca0ba425a81211376051c187809705da075a01ec00110ee21e452383e509ad00364f380ff001a279401e80f700b6269a01ec001067225bc1b28045072e27b44e180190d9a031419789bb013627a409083830a8d00364e1839713da03fc491808502b6279c0288019063600a402c8487091a11f40068241134e052c07b813d0a0a278c15888aa800301ac4f2800112de270c08e801910ee21e401e8923005202140a484bf08fa016418f802f13d500f6000896f025626ec01e811d00ba03cc4d3809310ee21e4199833b13d228cc4f683830686044a035c00100d30ce44b7402f8676135a000c9c30002248c01789e510ee21e403489eb066e135a034c07f023a006416f89e7063a0b841d54001805e279403489a7023a006404589c3029212f454a84bf1506034c000806a805f00bc045c081138500be017811d01161264035408b823a006412081491385016e4918019067225bc19789e900b60d0416e807f09ea022c1388311090e0c1453a824301aa0a4422083a307ee0f0a045c92300fe008c00c846280d303cc01d405b8c460eaa01cc3190161006600c89c2806302540bf401981ba00644918031134e037c3058990806304dc00c892301ba00c44c889bb023e00e401a89d312de069c4f08261027a278a018c0dd0032182c491401981ba014c07583251322025400c803101b6039c18a403180a603c44f5819701d6264419280dd001e0254029817f13ca12940ad89e7005202141b583088033014c07889eb032e27b40758991064a025404280dd003225bc011805b04aa08740bf89e500d2022c4f3815b03ba02140908030811704dc4dd812103020742034c09502fe27940118053094a051c187813713d2030c4dd811d0301016e02980eb1322022c192403193c600c44f2804506ca032411c821f13a601a408d89de80630b6402d828c8033014c07889eb032e03ac4c88325010a012c06e8031026e26ec030813d13c600f44f68095044a089c10e822901920b5c00c8365037a277c0ac828f0d8e0e0c4f482eb13ce056c2528a5e837b076c0de41dd826e26ea0e8c14713d107060928323099906b616f89e6832f04fc19240b3816619420c8c4830cbd06162df83d683030b6c128840100d505fe1b284dc802b005431f417b93b628040e7897c816305fc0bd8707016210e438640b181620f3c38240b182f61c1c35d80b10d8206043858183855613f20c0c17b0d761b6c0c0817b0d761c1c23a870b07de11940af82830c0e15841c240b18e12173c0c186db0e1210dc3868651054a05ec38383f30161060e384817b0e0e0fcc35d81830b2a1a020c1c17b074e1c1a0c0c4490e1905fe007863c82f70f34341417787820d24106417582ce04d20b7c931126a0e0c48940ef839604d2076c0ef0621003653a8a67068e003406940e3891e15440b780e301da24220b7c5510546240a020c0410d3d043e22b82bd003e043a0b5c44503e505a61a58349142905860f5816082cf08ac31c416187d605d20aec2b904d9056e4f3834713d901ee0f5807a821b10dc0fb40ab81560fbc2b140e9826e04c206cc44501b1039e223825a81b311cc29140c18b7602942ad40bf828e0b7c19f4043808605c205cc0d9020502de113817b04b502d6040830680130cdc19c8009146102ce107800480430084188404983da0b04103400f809202cc007821d088e05fa059c00f0166111410e827f04b6062413540b3801e11a41e840b18d7611ba037c62b095e18a2024c267001d004e0df82a0801f003c009827f02da10dc02487010d5e198c2db404982da0124009827f086e08d4037404982da10dc009827f001e198c024821f01620a9405a82af03061aac0d681fe8163004c0b6827f00df003c22a8218809305b421b801304fe1bfc00786fb074619fc21f83e9043e11bc1528183035a0f6a007c3cb001d010602080f101ce243a020c91b01d22682007c01304fe0f4400981a90082059c00783ed00250106020800f002609f413f816d034a067c35a80bf07620b941bf8375006210dc02482bd09de08d417c84090c55012621b81e9016e16b2020c00f002601040b383ec8083003c020816d086e0e2c009827d04fe10cc0d2819f03260f7411e82bd0d4208d42148423083a17ec23c80b10092101403784d7067604d2037c3bf0166277450189f113f60bac17c81f08083003c009823702da10dc13f838b04fa069413d8041057a08d41bf810f00de02ca020c21b008210dc23c80b1016f0744212875d0dea080c314406f878a110a020c43706de)) (q (ReplayFast.packedGroup 6 0x12c00b889f010e10bc2188433000207ac023852f117e0cbc06a80111182008c0e3834100d900a63c280291196005c44f842d08620624000807301620c7c462814706fe230406e8345016501ce2178413081e10b42624053863602c200bc0d1034a02c406b831f0aba118405f85c1028e01cc1b38433041e10540ec82a1061e006c21880170196014c216807d01720af404b40738aba0c3c2178433002201ca06bc55d08c202fc2e081a51179035645e83390f7101f6216861280e7157416f80d5061e005c216843108c2069405f807300fa03741ba860e80fb0474419807d057e084206ac029004e216a069c4370b4503460d281a70f0903363fc878501ca20ca050c3f3014103263aa83e90ead02861f78758812f028445c4091887a0e7c27d85b7093a0abc12782c50bca02441fe83fb01be025a062c45709f100de2708036811318b4153849280cf127c03381c912e900ce06e817f077500c606280c9018a00cc13980890e3605ac01880b0811300cc13980d880bb16dc14f834b055e085416182c5053202f4126403380ba1b9434b82af001e193c16182c5011200ca02ec0c500ba03261e7873880bb003c327805d0d0a186a02ec0c505060172062c4370e85017e209842f0b8d00de02f80368067017c01940c380be05da060c05f079102f602f85ee8167017c2d940af80be17a2053c05f0389027602f81f48137017c267409780be13ca04ac05f0419024e02f88aa811f017c53f408d8986040c2d1408b8e0208d435f860508ce1bfa03fc3790091019e24f8067039a275a03cc45d05a60a22038c431085a0dfa02bc0eb024a0204170805680cb126c2bd4063854a0972030c33d026204d404b817e80bf10dc03c806100e2145c29b805f00c6003c28e81d5011d0186038807f00c2003c289406180fe01c428d807f00ca01c4030805f011a140c0a2808a811b01fc038853704ea14541e684e10a69022e052812680ff022c29b805f00c6074c0ea807e8117003c0e9852480cb01e4032850d00e214240e9851080e314dc032808b07ca13e2032c53701260234032805f00c601c43d982090f89024e032805f00c6023452981b0811b003c046408f879e14aa03fc3cf0a7501e629b804906fa0de40b6807900320194031808d0222082408a40798a6e05b403f808b00f214840664079811601e430b806100be0e24284408b865a079203fc53700920df41bc816d00c2017c28f808b0a0d01e6024816d06f20df4030805f00f2147c283807f011717d4287407f809205b41bc837d038e023a03cc1c7009205b41bc837d085a01e403f85210a1628c400c808a80ff017c03181d500fd023e00c808b011b0e0427c407f86da10b423b807e8117018c529811080ff14c429983e107e101e6030805f071204a4053855e80eb03042f5406b8f7e15ea024c2830091016e2af81730af5007629f801d0b9602a42de404980b6012400786528093012402d83cf0e75012602d804904de01ac02e84db0be1016e03a805b07de129a03ac47500b60fbc0c584350ac211d4167406b8092127202dc26500b609bc024849d0d2d01a626d875680bb11d422d405b84ca003c327404980b611d40c580a308360994024820b0e35012623a818b083a028c0ce826500b6193c05480490b3d016e23a805b03161074051819d0836082c23a8643079e1c7c38c8455054a0e14330860c80b711d40c5841d0146067402d86770ca5016e054804900b319dc2d0404988ea0a1433d8108808b02a4119403d8aae0f9401e804501660332022c473085a19a41e682bd04e6012201ec557007a194421684730cd20f34022804981b201242be8597042e125c0c2854a809310f42bd81830b0101160bc858108aa15cc29a8036807b155c239842d0cd219441398a2b02f2035a01bc5e5040a00ce10a85b7053e0a64126834b099d00c61b78358805f03dc018401d814e02943174019806a05d2008c01d002e05c2006c5fd126d00064e1800d0002264400c887710f2107c017896e801b27ac02c89e5001a27a40008991008a00cc4dd8065068600440248923026e016a019c08f023e0e0c15a824b0139004600889a7027a278c0fd89ee802301e400689e900b2279416d8001132200cc0328019011a13340088037124600f44b7805d00d2278202ec14d0332274c0a889df03b206fa01bca37091a00da02cc06b134e00044c884cd150612fc02e801900b201d40a44059808a01ac4d380011322023400689e90686019400c847b09e6021402c406b80d607744918001132200344f480bd008901ae0d6804500ba00344f4834300ca006402881a713c20224164806983de27ba02ec001132204940344045801a27a4022834513dd016e000899113d60d5c00c89a7020e023401a80af12dd01164f7805b12de00044c88125010201144f2805d13c607ec00689e900ca006416f89e700a20b2202dc04506722792022c05d13c607ec02d89eb001a27a403280491246011402889e705e601aa022c00d13d2019402d89eb00ba278c0fd804912460bcc022831913ce01ae4f1805b13d600040d381b913c20b3418a82c1079a0d52022c00d13d2019402d89eb00ba278c0fd8049124601ac044804480d700344f4806503f60b6c000899106ae00cc45584e905ed0126025831f010a2924024405d828227b202dc39713d9) (ReplayFast.packedGroup 6 0x1872038c0af0cd900f601f8626801300240384033807a00ca062c0c50065032606c8032818300242b840bf8012043a05ec16b006502e60048210803f002400f40b3801205e2058c37d006502be2398032814f113401940a5888a00ca036c00900d9028600486de813b002415e409980121bca04bc0090b09024e004863681231144019408d831600ca045c0090c0502262278032810f0de40194037823a00da042c2870065020603e8017017500be0bf81cb006611341dc802e80ff01bc3294079871e00ca01bc00f00f200dc03dc273006501e600480330dbe190c01b8275018e164c0528145131100de00486df0e3e1a2401b864280df01d40374073802e12b2013c43d0061002601980270011014e1e7803280a30144039403980f200e449d8097143d00e601c8053127901e650e89390132286a028c16f00a6014203ac3cd006501c601984b3003e048c0384051942a26fc1c18a10809b008c4cb40498122024a019c0870cfa0c02016c9370033283c0298a1680130f3c03f8283001e002400c85c9064e055403c804c804b014c4e584e51361008e482805313310026024807f079a0a0c007800908ee0afc0638023132e0e5c18a899b08b626641a3805100a6241436881a7034206540018993131e01ec000402380fe058c1418009001e031c02482bf00760ce44c4890500060204012815d00660aa2004c023001211dc0168283079a009c0078563087a0b440558560805b003c0048023021a1ae40fe84030111009e1be80488047028c09a812f00460ccc2964023814604d419d802c8013028c011807f01a6002404e807f026a197401a812f026e022a004c07f01460a04069800f0012009c0d18477084204d419d838680130a040cf8477014601fc069809b06c2003c19b83bd00120ce4276808d00ea1cac042409d801e009a04dc1b9073a00ec09f80e281330c74058405580aa02c204bc31f016102561b980b0812708043454091872a1a2a047c1190d15023621b873c804f10dc0134075886e01d2045c4370119022621b8190810f10dc3a44085886e195203ec0a1019100a622b8225005101e6347832680ef002c31c4073941a28241c189bc807b00f42ac40718a9212b42a5406d8dd201b41e6806f8cee00c2036c4370dd5002e00583ac80bf002c1a640098016002202ec00b05dd015e0058620809b002c165404b801608b2023c00b098d00fe0058a2a805f002c04c402d801628c2014c00b0855009e32a80a50bbd008e248813f06f6041200bc2f50161004e048805c8017004c011800b119606840ca885300020c540a383bf11820d1400b889f017a20ca011c00b081e10b40ca805e802706a4005c00b08ba19b4217842d07a200a41c8800b0026008c00b83bf005a214c419889f06b6232c013808503de05a409e80cd013900b600b8193007e00b4427882f116a21cc3fa834b03f2023a016c04b010e00b4412886d10921fac1a580a7012a0394156402d805a0d2c1a1888d11e6078419987ca805b021c016809b105100b6043809b111a1fbc0f7808e8053002c0098023002e10bc2168029028221a4458884307a2064c1df88890ce2094c243865701ca04f440340298282231a005c02d0016004e0118777002e1e0401483bf0ee6004c3bd81e1017a1d941998795072e0d0c3ce401383261e12005c02f005a00a41df80230026011c005810300e1002e00b845d05a6103c20a819304c60a2406e800b009a021c32b8487091a094c1208671105206dc43d404d802e228c4178873009a1fd2023c0a3002e103c20a8047078e0d6c131800b00f1011e058807101ba0404023831b117d011e00b80571152011c46f4057802e015c451882f116a1fd41a481fb011d015e0258657090e011c467883911ca0d240574047885e10c421981630672176408e865709122a5401380770f760ca43d44013885a00b4218837f016200bc013802d0052008c00b841501ba091c07d81ab06b605f400988bf0636229c06088e48027117400b82cf085a008c217841508c20bcc19c81e7086e055c009808900de28a4045402f805a00a4011843310ae02c4023885f0636216c197833910c61eb41a0806d0fd600bc3e98057104901b600b884f03da10bc21980e109a611ac3e94047802e213c04383c706b6212401f87eb09aa0394412403f885a10c407d837e805b00fc01483bf0046005c0588047005a1e6445788e90636238419c87c7118a07840c98886805b02c4011801700e61e043c4879103da014418c878d065e0ce43ca8765068200b404181cf00d901ce0588017085a10c4230831f063a237c454833903ce1f040e7802101ba09da023c77710be0c74433403f804602c401f877710ce0c7c16f885a807f00a41e38047016200a41df8017085e10c401f8781116a21cc18f84c1114e094c19c82e30762121c3da80ed0fb900fe0148461017e005c011835b01620ccc2e0803f10fe0c7c3bd403f877e053c33784c904a606ec24380730f1a1e243d0879505b60d141488437085a10c415b835706e61da40b2803f01ea1db2039c42d08620c7c32b88e506ee0dcc15b872e808f005c01483c7077e1e6445788d711ee221c025808703da13040f086f90f8e0ccc4778345012500a621782968017037400b810101f61da43ee87d70fc2002c3e74023833e062401488bd0f0a))) (q (q (ReplayFast.packedGroup 5 0x3c50781cb133900de112808f0c0100ce02b84db02be02a40354031806212b430c4027804601d401380530062006c052800f07de12b4049857f08de018c31a402380ea00340058053001e008c32c84ad0cb5008e03780b1015e003c011803d0066015c054829a804701bc05880af006e02a40118068806f16ac02b806480470c8439d40218016006c03a806f062a008c064800f0162031c4cb803b120a0e5c19c80030042130c09e84b88047003c03780b1003603240638053002e12dc0118035034e06840ca80490001003603a800d006200961f98a90801b02bc006400b803603240078643001602bc00d8075019202ec006c8cd007d002e00d80c9014201d403780b10016165c2cc86670aa9002e00d80c9006e012c306807500a2003402a8025001600be18a83390099002e00d815500a601d4064806f01620294007800b0da90096028800d005e02e4012402f8036029405b805300ea003c0218393062a0132012c05100ea06ac0338a2d004a011c00140258036055403780a5044a017406480b1001e031c01780e9004a0162028c06f016200d40d381a1032a000430580488097006c064806f0162014402f8035034e1c7c051801b019200dc050804b01be018410189a9026e04b42ea406180360324306405f80360324306800d80be006c06480a100a601d410189270336063c48f8315001a057c393405f8036032438f405180360324075871f009701d400d80c90142029416383b50c2217dc03184548093006c1228993000605844c74047931e073c4c940298036029412f85290052011a015c01b048a26bc4cb897906d2272200ec01b048a26d44ce89cf06d225f200dc06f0162007406d801b027a06d4037809f011204fc09b802b061e017c0438049019e058c028402b803a01bc07c8632803b01d418a801d00c2012c03780870162003c1248544803b01bc0588087001e012c030801d014e0004041806f016200ac4d840a7806a003c5128187031a019c0ef853c805700d44bd802b1396037c09280b48107158c1e085b700d90186007806f010e02c402580c7062a266403080350342069c0ca8003131e264c0008083029e030c4ce4061801e01bc04380b10096031c261855f093a15ba025c06f017a02fc04380cd00a6003c058802f014e130c030855f018a02cc2bd804b0606042c2e840cd80de01d405e8053010e016401880cd002e034633b871e819b01b439d84e10d29016603780b109a2016401840cb80de02c401a800f01dd02f603780b1006a021c007816700de02c434e406f817a01ba046c075006101be03780af011a105c029800f0d321cec32985cd007e) (ReplayFast.packedGroup 4 0x4600080d0801316ac00980968003002c002800306a2000400881af0852002403884ab022e050a004c011001200140078015001606bc2148001015e01e4336813b02a5004600080af066e0a52004c0af00160e74000800b041610a425540018006007c04e80190002021c03c813b05e602bc002807500a6026c19c812d001100060078087013a028c00880010082001402d4019810e027400c81b9000200e200cc08705be013a000c0fd000100460568000801b06a4000400b81220002002c0850001000e03d8001801e01bc058801b019201d4029800b000a00440638001001a06240c78993131e00bc00181cf0041004625b80730ac500360028001001a004405c81aa80230014000800f00de02c400d80c9018e003405280b700a601d41c98011061e0134055802c8003003c03780b100360324063800d00ea00d40d381a1032a0004024853d015605ea002c0530032032c002806f016200d430581370265001600d80c900ea01bc0588053032a06840d38035001a029400782590052001403380770036014c03a80c90056020400e40198016008c00b82f300a601d403e8937062a0062011c01b02aa0034005806f0162029405b80af00a601d41b78023004e00c41738033011a0fbc01b803b038602a44fc857b036616a201dc06f0162)) (q (ReplayFast.packedGroup 2 0x2e036801300fd0006000868c8013000439340078002014c001807f001602bc0068009000e19dc00886a70d22005c190803f0be1004633b800b001a002400380af00a601fc00880990b9a00fc0454011804a16da004c011012a0024008809500a6000c002807301821152004c0530006001403f80090ae9) (ReplayFast.packedGroup 1 0x3c0298075000a001c004806d00fe000c0098000800b000c002807f000e002c2d386e10d49002e002807f000e005c00580450ae5)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16920 : (runProg 6 (evenMask 217) (s16920,get4 s16920 0) p16920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h79 h80 h84 h94 h100 h104 h107 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u102 := (R (R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104) u120 120)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u119 := (R (R (R (R (R Z2875 u87 87) u103 103) u117 117) u120 120) u127 127)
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
  have u191 := (R Z3882 u208 208)
  have u38 := (R u102 Z1924 102)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s16920 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6208,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1196,(R (R Z7696 u28 28) u119 119),Z1196,Z1196⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z5243 u117 117)⟩,⟨⟨(R u7 Z336 7),Z6420,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u84 Z1437 84),Z3323,(R (R (R Z5445 u43 43) u100 100) u107 107)⟩,⟨⟨Z588,Z6731,Z588,Z588⟩,(R u102 Z1757 102),Z3868,(R Z5650 u120 120)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z7038 u80 80),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,Z2306,(R (R Z4829 u43 43) u107 107),Z5986⟩⟩,⟨⟨⟨Z35,Z6284,Z35,Z35⟩,⟨(R u121 Z1270 121),Z7783,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2959 121),(R Z5288 u117 117)⟩,⟨⟨(R u65 Z430 65),(R Z6496 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1498 u94 94),Z3385,(R Z5485 u120 120)⟩,⟨⟨Z654,Z6802,Z654,Z654⟩,Z1885,Z4291,(R (R Z5759 u43 43) u107 107)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z7193 u80 80),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u57 Z2512 57),(R (R (R Z4873 u43 43) u107 107) u120 120),(R Z6026 u119 119)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6336 u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1339 u94 94),(R u57 Z3033 57),(R (R Z5359 u100 100) u117 117)⟩,⟨⟨Z486,(R Z6546 u28 28),Z486,Z486⟩,Z1614,Z3472,(R (R (R Z5523 u43 43) u100 100) u107 107)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z6863,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,(R u7 Z1990 7),(R Z4739 u100 100),(R (R (R Z5808 u43 43) u107 107) u120 120)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z7407 u80 80),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,Z2632,Z4947,Z6074⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6376,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1392,(R u126 Z3204 126),Z5418⟩,⟨⟨Z548,Z6614,Z548,Z548⟩,(R u1 Z1678 1),Z3550,Z5609⟩,⟨⟨(R Z885 u20 20),Z6898,(R Z885 u20 20),(R Z885 u20 20)⟩,Z2164,Z4793,(R Z5866 u120 120)⟩,⟨⟨(R Z1124 u94 94),(R Z7578 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u126 (R u102 Z2815 102) 126),Z5045,Z6134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6224,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1205 u20 20),(R Z7742 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u57 Z2946 57),(R Z5250 u100 100)⟩,⟨⟨(R u7 Z342 7),Z6438,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1443,Z3352,(R (R Z5464 u43 43) u107 107)⟩,⟨⟨(R Z597 u80 80),(R Z6749 u80 80),(R Z597 u80 80),(R Z597 u80 80)⟩,Z1788,Z4055,(R (R (R (R Z5676 u43 43) u100 100) u107 107) u117 117)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z7072 u28 28) u80 80),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R Z2342 u110 110),(R Z4843 u100 100),Z5994⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6298 u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1277 121),(R u121 Z2963 121),Z5301⟩,⟨⟨Z456,Z6506,Z456,Z456⟩,Z1555,Z3413,Z5497⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6835,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,Z1897,(R Z4407 u117 117),(R Z5779 u117 117)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z7238 u28 28),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u121 Z2547 121),(R Z4890 u117 117),(R Z6042 u80 80)⟩⟩,⟨⟨⟨Z87,Z6350,Z87,Z87⟩,Z1358,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z5378 u117 117)⟩,⟨⟨Z490,(R Z6560 u28 28),Z490,Z490⟩,Z1637,Z3500,(R (R Z5553 u43 43) u107 107)⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z6884,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,(R u7 Z1996 7),Z4745,(R (R (R Z5814 u43 43) u107 107) u120 120)⟩,⟨⟨Z1077,(R (R Z7445 u28 28) u80 80),Z1077,Z1077⟩,(R Z2665 u119 119),Z4953,Z6092⟩⟩,⟨⟨⟨Z268,Z6390,Z268,Z268⟩,Z1423,(R u63 Z3230 63),Z5425⟩,⟨⟨Z555,Z6638,Z555,Z555⟩,(R u65 Z1695 65),Z3635,(R (R (R Z5622 u43 43) u107 107) u120 120)⟩,⟨⟨(R u84 Z904 84),(R Z6937 u80 80),(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z2185 u110 110),Z4799,Z5958⟩,⟨⟨(R u7 Z1132 7),(R Z7591 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u63 Z2827 63),(R Z5205 u120 120),(R Z6176 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6244,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u120 120),(R Z7748 u28 28),(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,(R u121 Z2950 121),Z5272⟩,⟨⟨(R u1 Z396 1),Z6452,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1464,Z3359,(R Z5470 u120 120)⟩,⟨⟨(R Z620 u15 15),Z6760,(R Z620 u15 15),(R Z620 u15 15)⟩,(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z4111 u120 120),(R (R Z5699 u100 100) u120 120)⟩,⟨⟨(R u84 Z1004 84),(R Z7097 u28 28),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2401,(R Z4847 u100 100),Z6002⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6308 u80 80),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u126 (R u121 Z2997 121) 126),(R Z5323 u117 117)⟩,⟨⟨Z469,Z6522,Z469,Z469⟩,(R u63 Z1562 63),Z3427,(R Z5509 u100 100)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z6842 u28 28),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,(R u104 (R u102 Z1953 102) 104),(R (R Z4591 u43 43) u107 107),(R Z5786 u120 120)⟩,⟨⟨Z1027,(R Z7250 u28 28),Z1027,Z1027⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4901 u120 120),Z6052⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6360,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1372,(R u116 Z3117 116),(R (R (R Z5386 u43 43) u107 107) u117 117)⟩,⟨⟨(R Z514 u15 15),Z6572,(R Z514 u15 15),(R Z514 u15 15)⟩,(R (R Z1655 u80 80) u94 94),Z3517,(R Z5577 u117 117)⟩,⟨⟨(R u1 Z817 1),Z6888,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2119 121),Z4768,(R Z5833 u117 117)⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z7457 u80 80),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R Z4987 u117 117),(R Z6112 u80 80)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z6404,(R u102 Z293 102),(R u102 Z293 102)⟩,(R u84 Z1428 84),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z5429⟩,⟨⟨Z564,Z6664,Z564,Z564⟩,Z1706,Z3651,(R Z5639 u117 117)⟩,⟨⟨Z915,Z6965,Z915,Z915⟩,Z2256,Z4807,Z5968⟩,⟨⟨(R u7 Z1141 7),Z7601,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u63 Z2833 63),(R Z5219 u120 120),Z6184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6260,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1248 57),(R (R Z7765 u28 28) u119 119),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2955 121),(R (R Z5279 u43 43) u107 107)⟩,⟨⟨(R u65 Z421 65),Z6472,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),Z3376,(R (R (R Z5478 u43 43) u107 107) u120 120)⟩,⟨⟨Z635,(R (R Z6783 u28 28) u80 80),Z635,Z635⟩,Z1820,(R Z4239 u117 117),(R (R Z5755 u43 43) u107 107)⟩,⟨⟨(R u84 Z1008 84),(R Z7130 u28 28),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u112 (R u104 Z2488 104) 112),(R Z4865 u120 120),Z6014⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6318 u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1322,(R u57 Z3020 57),(R Z5348 u117 117)⟩,⟨⟨Z480,(R Z6534 u28 28),Z480,Z480⟩,(R u79 Z1585 79),Z3445,Z5516⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z6848,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,(R u104 (R u102 Z1963 102) 104),(R Z4679 u117 117),(R (R Z5802 u43 43) u107 107)⟩,⟨⟨Z1047,(R Z7298 u80 80),Z1047,Z1047⟩,(R u116 Z2589 116),(R Z4934 u120 120),(R Z6062 u28 28)⟩⟩,⟨⟨⟨Z163,Z6368,Z163,Z163⟩,Z1388,(R u126 Z3195 126),(R Z5405 u120 120)⟩,⟨⟨(R u79 Z525 79),Z6588,(R u79 Z525 79),(R u79 Z525 79)⟩,(R u1 Z1663 1),Z3545,(R Z5584 u120 120)⟩,⟨⟨(R u65 Z854 65),Z6893,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z4781 u120 120),(R (R Z5857 u117 117) u120 120)⟩,⟨⟨Z1105,(R Z7522 u28 28),Z1105,Z1105⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z5016,Z6120⟩⟩,⟨⟨⟨(R u7 Z312 7),(R Z6412 u28 28),(R u7 Z312 7),(R u7 Z312 7)⟩,Z1432,Z3317,Z5437⟩,⟨⟨Z581,(R Z6700 u119 119),Z581,Z581⟩,(R u102 Z1743 102),Z3756,(R Z5644 u120 120)⟩,⟨⟨(R Z942 u20 20),(R Z6993 u28 28),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u112 Z2280 112),Z4813,Z5976⟩,⟨⟨(R u7 Z1148 7),(R (R Z7651 u28 28) u119 119),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u63 Z2839 63),(R Z5231 u117 117),(R Z6194 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6212,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1197,Z7701,Z1197,Z1197⟩,(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R Z5244 u120 120)⟩,⟨⟨(R u7 Z337 7),Z6424,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u84 Z1438 84),Z3325,(R Z5446 u100 100)⟩,⟨⟨(R Z593 u80 80),(R Z6733 u80 80),(R Z593 u80 80),(R Z593 u80 80)⟩,(R Z1762 u100 100),Z3983,(R (R (R Z5663 u43 43) u100 100) u107 107)⟩,⟨⟨(R u84 Z997 84),(R Z7043 u28 28),(R u84 Z997 84),(R u84 Z997 84)⟩,Z2310,Z4832,Z5988⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6292 u119 119),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1271 121),(R Z7793 u119 119),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2960 121),(R Z5289 u120 120)⟩,⟨⟨Z440,Z6498,Z440,Z440⟩,Z1499,Z3386,Z5486⟩,⟨⟨Z657,(R Z6808 u28 28),Z657,Z657⟩,Z1888,(R Z4299 u117 117),(R Z5764 u117 117)⟩,⟨⟨(R u84 Z1013 84),(R Z7198 u80 80),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u57 Z2518 57),(R (R Z4874 u43 43) u107 107),(R Z6028 u119 119)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6338 u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1340 u94 94),(R u121 Z3046 121),(R (R Z5373 u43 43) u107 107)⟩,⟨⟨Z487,(R Z6548 u28 28),Z487,Z487⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3488,(R (R Z5542 u43 43) u107 107)⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z6866,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,(R u7 Z1992 7),Z4741,(R (R Z5809 u43 43) u107 107)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z7413 u28 28) u80 80),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R (R Z2635 u52 52) u179 179),(R Z4949 u120 120),Z6076⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6378,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1393,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z5419 u100 100)⟩,⟨⟨Z550,Z6620,Z550,Z550⟩,(R u65 Z1689 65),Z3609,Z5615⟩,⟨⟨(R Z887 u20 20),(R Z6900 u119 119),(R Z887 u20 20),(R Z887 u20 20)⟩,Z2166,Z4794,(R (R Z5869 u117 117) u120 120)⟩,⟨⟨(R Z1126 u94 94),(R Z7588 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u126 Z2816 126),(R Z5052 u117 117),Z6136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6232 u119 119),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1206,(R Z7744 u28 28),Z1206,Z1206⟩,(R u57 Z2947 57),(R (R Z5254 u100 100) u117 117)⟩,⟨⟨Z387,Z6440,Z387,Z387⟩,Z1458,Z3353,Z5465⟩,⟨⟨Z599,Z6753,Z599,Z599⟩,(R Z1789 u43 43),Z4059,(R (R (R (R Z5677 u43 43) u100 100) u107 107) u120 120)⟩,⟨⟨(R u84 Z1001 84),(R Z7073 u80 80),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R Z2344 u110 110),(R Z4844 u100 100),Z5996⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6300 u80 80),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u121 Z1279 121),(R u121 Z2964 121),(R Z5308 u117 117)⟩,⟨⟨Z459,Z6508,Z459,Z459⟩,(R u63 Z1557 63),Z3415,Z5501⟩,⟨⟨Z683,(R Z6839 u28 28),Z683,Z683⟩,(R u102 Z1902 102),Z4447,(R Z5780 u120 120)⟩,⟨⟨(R u84 Z1017 84),Z7244,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u121 Z2548 121),(R Z4891 u120 120),(R Z6044 u80 80)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6352,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1360,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z5379 u120 120)⟩,⟨⟨Z491,(R (R Z6566 u28 28) u119 119),Z491,Z491⟩,Z1641,Z3501,(R (R (R Z5556 u43 43) u107 107) u120 120)⟩,⟨⟨(R (R Z783 u15 15) u48 48),Z6885,(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,(R u7 Z1997 7),Z4746,(R Z5824 u117 117)⟩,⟨⟨Z1079,(R (R Z7446 u28 28) u80 80),Z1079,Z1079⟩,(R u116 (R u84 Z2696 84) 116),Z4956,(R Z6098 u119 119)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z6392,(R Z269 u38 38),(R Z269 u38 38)⟩,Z1424,(R u63 Z3231 63),Z5426⟩,⟨⟨Z557,Z6644,Z557,Z557⟩,(R u65 Z1698 65),Z3642,(R (R Z5623 u43 43) u107 107)⟩,⟨⟨(R u84 Z905 84),(R Z6942 u80 80),(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z2187 u110 110),Z4800,Z5960⟩,⟨⟨(R u7 Z1135 7),(R Z7593 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2828,Z5206,Z6178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6248,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1235,(R Z7750 u28 28),Z1235,Z1235⟩,(R u121 Z2951 121),(R Z5273 u117 117)⟩,⟨⟨(R u1 Z398 1),(R Z6456 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),Z3372,Z5471⟩,⟨⟨(R Z621 u15 15),(R Z6769 u28 28),(R Z621 u15 15),(R Z621 u15 15)⟩,(R (R (R Z1815 u67 67) u100 100) u107 107),Z4191,(R (R (R Z5702 u100 100) u117 117) u120 120)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z7118 u28 28),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R (R (R Z2423 u15 15) u43 43) u48 48),(R (R Z4859 u43 43) u107 107),Z6004⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6310 u28 28) u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u126 (R u121 Z2998 121) 126),Z5325⟩,⟨⟨Z472,Z6524,Z472,Z472⟩,(R u63 Z1566 63),Z3428,(R (R Z5512 u43 43) u107 107)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z6844 u28 28),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u104 (R u102 Z1954 102) 104),(R (R Z4599 u43 43) u107 107),(R (R (R Z5792 u43 43) u107 107) u117 117)⟩,⟨⟨Z1032,(R Z7253 u28 28),Z1032,Z1032⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z4921,Z6056⟩⟩,⟨⟨⟨Z141,(R Z6362 u28 28),Z141,Z141⟩,Z1373,Z3120,(R (R (R Z5387 u43 43) u107 107) u120 120)⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z6576,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,(R (R Z1656 u80 80) u94 94),Z3519,(R Z5578 u120 120)⟩,⟨⟨(R u1 Z823 1),Z6890,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2126 121),(R Z4772 u100 100),(R Z5835 u120 120)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z7491 u28 28),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,Z2731,(R Z5000 u100 100),Z6114⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z6406,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u84 Z1429 84),(R u126 (R u112 Z3302 112) 126),(R Z5431 u100 100)⟩,⟨⟨Z574,(R Z6670 u119 119),Z574,Z574⟩,Z1712,Z3661,(R Z5640 u120 120)⟩,⟨⟨Z917,(R Z6972 u28 28),Z917,Z917⟩,Z2257,Z4808,(R Z5970 u80 80)⟩,⟨⟨(R u7 Z1143 7),Z7608,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u63 Z2836 63),Z5220,Z6188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6264,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1254 57),Z7769,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u121 Z2956 121),(R (R Z5280 u43 43) u107 107)⟩,⟨⟨(R u65 Z422 65),Z6484,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1495 u94 94),Z3378,(R (R Z5479 u43 43) u107 107)⟩,⟨⟨(R Z650 u69 69),(R Z6784 u80 80),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1822,(R Z4243 u120 120),(R (R Z5756 u43 43) u107 107)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z7134 u28 28),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u112 (R u104 Z2497 104) 112),Z4866,Z6016⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6320 u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1328,(R u57 Z3022 57),Z5350⟩,⟨⟨Z482,(R Z6536 u28 28),Z482,Z482⟩,(R u79 Z1591 79),Z3469,(R Z5517 u117 117)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z6849,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,(R u104 (R u102 Z1966 102) 104),(R Z4683 u120 120),(R (R (R Z5804 u43 43) u107 107) u120 120)⟩,⟨⟨Z1049,(R Z7322 u28 28),Z1049,Z1049⟩,(R u116 Z2602 116),Z4935,Z6066⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6370,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1389,(R u126 Z3197 126),(R Z5409 u120 120)⟩,⟨⟨(R (R Z543 u67 67) u107 107),Z6592,(R (R Z543 u67 67) u107 107),(R (R Z543 u67 67) u107 107)⟩,(R u1 Z1666 1),Z3546,(R (R (R Z5589 u43 43) u100 100) u107 107)⟩,⟨⟨(R u65 Z856 65),Z6894,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z4782,(R Z5858 u117 117)⟩,⟨⟨Z1108,(R (R Z7530 u28 28) u119 119),Z1108,Z1108⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z5018 u120 120),Z6124⟩⟩,⟨⟨⟨(R u7 Z313 7),Z6414,(R u7 Z313 7),(R u7 Z313 7)⟩,Z1433,Z3318,Z5438⟩,⟨⟨Z582,(R Z6708 u119 119),Z582,Z582⟩,(R u102 Z1744 102),Z3823,Z5645⟩,⟨⟨(R u84 Z945 84),(R Z6994 u28 28),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u112 Z2281 112),(R (R Z4817 u43 43) u107 107),Z5978⟩,⟨⟨(R u7 Z1149 7),Z7656,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u63 Z2842 63),(R Z5232 u120 120),(R Z6196 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6220,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1202,(R Z7737 u28 28),Z1202,Z1202⟩,(R u57 Z2940 57),Z5245⟩,⟨⟨(R u7 Z339 7),Z6428,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1439,Z3326,(R (R Z5450 u100 100) u117 117)⟩,⟨⟨(R Z594 u80 80),(R Z6738 u28 28),(R Z594 u80 80),(R Z594 u80 80)⟩,Z1771,(R Z4003 u100 100),(R (R (R Z5674 u43 43) u100 100) u107 107)⟩,⟨⟨(R u84 Z998 84),Z7049,(R u84 Z998 84),(R u84 Z998 84)⟩,Z2313,(R Z4835 u120 120),(R Z5990 u28 28)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6294 u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1274 121),(R u121 Z2961 121),Z5290⟩,⟨⟨Z452,Z6500,Z452,Z452⟩,Z1553,Z3388,Z5494⟩,⟨⟨Z663,Z6814,Z663,Z663⟩,(R Z1893 u38 38),(R Z4303 u120 120),(R Z5765 u120 120)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z7211,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u121 Z2541 121),Z4881,Z6036⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6340 u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1341,(R u121 Z3048 121),Z5376⟩,⟨⟨Z488,(R Z6554 u28 28),Z488,Z488⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3489,Z5549⟩,⟨⟨Z770,Z6870,Z770,Z770⟩,(R u7 Z1993 7),(R (R Z4742 u43 43) u107 107),(R (R (R (R Z5811 u43 43) u107 107) u117 117) u120 120)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z7440 u80 80),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,(R u116 Z2647 116),Z4950,Z6080⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6380,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1421,(R u63 Z3228 63),(R (R Z5422 u43 43) u107 107)⟩,⟨⟨Z551,(R Z6626 u119 119),Z551,Z551⟩,(R u65 Z1692 65),Z3610,(R (R Z5620 u43 43) u107 107)⟩,⟨⟨(R u84 Z892 84),Z6913,(R u84 Z892 84),(R u84 Z892 84)⟩,Z2177,(R Z4796 u120 120),Z5954⟩,⟨⟨(R Z1127 u94 94),(R Z7589 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u126 (R u102 Z2818 102) 126),(R Z5054 u120 120),(R Z6168 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6236 u80 80),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1207 u20 20),(R Z7745 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5268 u43 43) u107 107)⟩,⟨⟨(R u1 Z389 1),(R Z6446 u119 119),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1459,Z3355,Z5468⟩,⟨⟨Z609,(R Z6754 u28 28),Z609,Z609⟩,(R Z1791 u43 43),Z4071,(R (R (R Z5678 u43 43) u100 100) u107 107)⟩,⟨⟨(R u84 Z1002 84),(R Z7078 u80 80),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R Z2345 u110 110),(R (R Z4845 u100 100) u117 117),Z5998⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6304 u80 80),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1282,(R u126 (R u121 Z2992 121) 126),(R Z5310 u120 120)⟩,⟨⟨Z461,Z6512,Z461,Z461⟩,Z1558,Z3422,(R Z5504 u117 117)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z6840 u28 28),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z4453 u117 117),(R (R Z5783 u117 117) u120 120)⟩,⟨⟨Z1023,(R Z7248 u28 28),Z1023,Z1023⟩,(R Z2556 u117 117),Z4892,Z6046⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6356,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1363 u28 28) u155 155),(R u116 Z3105 116),Z5380⟩,⟨⟨Z492,(R (R Z6568 u28 28) u119 119),Z492,Z492⟩,(R (R Z1653 u80 80) u94 94),Z3503,(R Z5562 u117 117)⟩,⟨⟨Z811,(R Z6886 u80 80),Z811,Z811⟩,(R u57 Z2089 57),(R Z4748 u120 120),Z5826⟩,⟨⟨Z1082,(R (R Z7449 u28 28) u80 80),Z1082,Z1082⟩,(R u116 (R u84 Z2701 84) 116),Z4966,(R Z6100 u119 119)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z6398 u119 119),(R Z270 u38 38),(R Z270 u38 38)⟩,(R u84 Z1425 84),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z5427 u117 117)⟩,⟨⟨Z559,(R Z6652 u119 119),Z559,Z559⟩,(R u65 Z1700 65),Z3645,(R Z5628 u117 117)⟩,⟨⟨Z908,(R Z6949 u28 28),Z908,Z908⟩,(R Z2188 u110 110),Z4803,Z5962⟩,⟨⟨(R u7 Z1137 7),(R Z7594 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2829,Z5214,Z6180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6252,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1239 57),(R Z7751 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2953 121),Z5275⟩,⟨⟨(R u65 Z415 65),Z6460,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),Z3373,(R (R Z5475 u43 43) u107 107)⟩,⟨⟨(R Z623 u15 15),Z6772,(R Z623 u15 15),(R Z623 u15 15)⟩,(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),Z4195,(R (R Z5703 u100 100) u117 117)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z7128 u28 28),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u112 (R u79 Z2431 79) 112),Z4862,Z6006⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6312 u28 28) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z3018,Z5334⟩,⟨⟨Z476,(R Z6530 u119 119),Z476,Z476⟩,(R Z1574 u15 15),Z3441,Z5513⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z6845 u28 28),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,(R u102 Z1960 102),(R (R Z4603 u43 43) u107 107),(R (R (R Z5793 u43 43) u107 107) u120 120)⟩,⟨⟨Z1044,(R (R Z7256 u28 28) u119 119),Z1044,Z1044⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4927,Z6058⟩⟩,⟨⟨⟨Z156,(R Z6364 u28 28),Z156,Z156⟩,Z1379,(R u126 (R u121 Z3156 121) 126),(R (R Z5388 u43 43) u107 107)⟩,⟨⟨(R (R Z518 u15 15) u43 43),Z6580,(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,(R (R Z1658 u80 80) u94 94),Z3521,(R (R Z5581 u117 117) u120 120)⟩,⟨⟨(R u65 Z843 65),(R Z6891 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2128 121),Z4774,(R Z5853 u117 117)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z7502 u28 28),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,Z2735,(R (R Z5012 u43 43) u107 107),Z6116⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6408,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1430,(R u126 Z3303 126),(R (R Z5434 u43 43) u107 107)⟩,⟨⟨Z575,(R Z6672 u119 119),Z575,Z575⟩,Z1726,Z3663,Z5641⟩,⟨⟨(R Z938 u20 20),(R Z6982 u28 28),(R Z938 u20 20),(R Z938 u20 20)⟩,Z2258,(R Z4810 u120 120),(R Z5972 u80 80)⟩,⟨⟨(R u7 Z1145 7),Z7614,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2837,Z5222,Z6190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6268,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1265 121),Z7772,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 Z2957 121),(R (R (R Z5282 u43 43) u107 107) u120 120)⟩,⟨⟨(R u65 Z427 65),(R Z6492 u119 119),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1496 u94 94),Z3382,Z5483⟩,⟨⟨Z652,(R Z6789 u80 80),Z652,Z652⟩,Z1827,Z4263,(R (R (R Z5757 u43 43) u107 107) u117 117)⟩,⟨⟨(R u84 Z1010 84),(R (R Z7136 u28 28) u119 119),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u112 (R (R Z2503 u80 80) u110 110) 112),(R (R Z4870 u43 43) u107 107),Z6018⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6324 u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1336 u94 94),(R u63 (R u57 Z3029 57) 63),(R (R (R Z5354 u43 43) u100 100) u107 107)⟩,⟨⟨Z483,(R Z6538 u28 28),Z483,Z483⟩,(R (R Z1601 u87 87) u127 127),Z3470,(R Z5518 u120 120)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z6852,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,(R u102 Z1969 102),Z4734,(R (R Z5805 u43 43) u107 107)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z7354 u28 28),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2611,Z4937,Z6068⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z6372,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,Z1390,(R u126 Z3200 126),(R Z5413 u117 117)⟩,⟨⟨Z546,(R Z6600 u119 119),Z546,Z546⟩,(R u1 Z1672 1),Z3547,(R Z5596 u100 100)⟩,⟨⟨Z864,Z6895,Z864,Z864⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z4784,(R Z5860 u120 120)⟩,⟨⟨Z1114,Z7535,Z1114,Z1114⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z5019,Z6126⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z6416,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,(R u84 Z1434 84),Z3320,(R Z5439 u117 117)⟩,⟨⟨Z586,Z6713,Z586,Z586⟩,(R u102 Z1755 102),Z3854,(R (R Z5647 u117 117) u120 120)⟩,⟨⟨(R u84 Z947 84),(R (R Z7000 u28 28) u119 119),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u112 Z2287 112),Z4821,Z5980⟩,⟨⟨Z1182,(R Z7659 u119 119),Z1182,Z1182⟩,(R u63 Z2843 63),Z5239,Z6200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z6222,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1203 u20 20),(R (R Z7740 u28 28) u119 119),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u57 Z2945 57),(R (R (R Z5249 u43 43) u100 100) u107 107)⟩,⟨⟨(R u7 Z340 7),Z6434,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1440 84),Z3351,(R Z5452 u100 100)⟩,⟨⟨(R Z595 u80 80),Z6744,(R Z595 u80 80),(R Z595 u80 80)⟩,(R Z1787 u43 43),Z4011,(R (R (R Z5675 u43 43) u100 100) u107 107)⟩,⟨⟨(R u84 Z999 84),Z7059,(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z4840 u43 43) u100 100) u107 107),(R Z5992 u28 28)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6296 u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1276 121),(R u121 Z2962 121),(R Z5300 u120 120)⟩,⟨⟨Z453,Z6502,Z453,Z453⟩,Z1554,Z3412,(R Z5496 u120 120)⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z6829 u28 28),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,(R Z1894 u38 38),(R Z4405 u117 117),Z5774⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z7217 u28 28),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u121 Z2542 121),Z4889,Z6040⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6348 u80 80) u119 119),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1353,(R u121 Z3059 121),Z5377⟩,⟨⟨Z489,(R Z6558 u28 28),Z489,Z489⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3498,(R (R Z5551 u43 43) u107 107)⟩,⟨⟨(R Z779 u15 15),Z6878,(R Z779 u15 15),(R Z779 u15 15)⟩,(R u7 Z1995 7),Z4743,(R (R (R Z5812 u43 43) u107 107) u117 117)⟩,⟨⟨Z1076,(R (R Z7444 u28 28) u80 80),Z1076,Z1076⟩,(R u116 Z2649 116),Z4952,Z6086⟩⟩,⟨⟨⟨Z247,Z6386,Z247,Z247⟩,(R u84 Z1422 84),(R u63 Z3229 63),Z5423⟩,⟨⟨Z553,Z6632,Z553,Z553⟩,(R u65 Z1694 65),Z3613,(R (R (R Z5621 u43 43) u107 107) u117 117)⟩,⟨⟨(R u84 Z901 84),Z6923,(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z2183 u110 110),Z4797,Z5956⟩,⟨⟨(R Z1128 u94 94),(R Z7590 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2826,Z5198,Z6172⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6240,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1219 84),(R (R Z7747 u28 28) u119 119),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u121 Z2949 121),Z5269⟩,⟨⟨(R u1 Z392 1),(R Z6448 u119 119),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1461,Z3357,(R Z5469 u117 117)⟩,⟨⟨Z618,Z6755,Z618,Z618⟩,(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),Z4083,(R (R Z5698 u100 100) u117 117)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z7085 u28 28),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R Z2346 u110 110),(R (R Z4846 u100 100) u120 120),Z6000⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6306 u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1288,(R u126 (R u121 Z2996 121) 126),Z5317⟩,⟨⟨Z462,Z6518,Z462,Z462⟩,(R u63 Z1560 63),Z3425,(R Z5506 u120 120)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z6841 u28 28),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,(R u104 (R u102 Z1951 102) 104),(R Z4455 u117 117),(R Z5784 u117 117)⟩,⟨⟨Z1025,(R Z7249 u28 28),Z1025,Z1025⟩,Z2560,(R Z4899 u117 117),Z6048⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6358,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1364 u28 28) u155 155),(R u116 Z3114 116),(R (R Z5385 u43 43) u107 107)⟩,⟨⟨Z493,Z6570,Z493,Z493⟩,(R Z1654 u94 94),Z3505,Z5575⟩,⟨⟨(R u1 Z814 1),Z6887,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2117 121),Z4749,(R (R Z5832 u117 117) u120 120)⟩,⟨⟨Z1088,(R (R (R Z7452 u28 28) u80 80) u119 119),Z1088,Z1088⟩,(R u116 (R u84 Z2707 84) 116),Z4983,Z6102⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z6400 u119 119),(R u102 Z291 102),(R u102 Z291 102)⟩,Z1427,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z5428 u120 120)⟩,⟨⟨Z561,Z6658,Z561,Z561⟩,(R u65 Z1701 65),Z3649,(R Z5629 u120 120)⟩,⟨⟨Z909,(R Z6961 u28 28),Z909,Z909⟩,Z2242,(R (R Z4804 u43 43) u107 107),Z5964⟩,⟨⟨(R u7 Z1139 7),(R (R Z7596 u28 28) u119 119),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u63 Z2830 63),(R Z5218 u117 117),Z6182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6256 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1242 57),(R (R Z7753 u28 28) u119 119),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2954 121),(R (R Z5277 u43 43) u107 107)⟩,⟨⟨(R u65 Z418 65),Z6468,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1471 u30 30) u61 61) u157 157),Z3375,(R (R Z5476 u43 43) u107 107)⟩,⟨⟨(R u79 Z628 79),Z6775,(R u79 Z628 79),(R u79 Z628 79)⟩,(R (R (R Z1817 u67 67) u103 103) u107 107),Z4203,(R (R Z5705 u100 100) u120 120)⟩,⟨⟨(R u84 Z1007 84),(R Z7129 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u112 (R u104 Z2485 104) 112),Z4863,Z6008⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6316 u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1317,(R u63 (R u57 Z3019 57) 63),Z5346⟩,⟨⟨Z478,(R Z6532 u119 119),Z478,Z478⟩,(R u79 Z1582 79),Z3443,Z5515⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z6847 u28 28) u119 119),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,(R u104 (R u102 Z1962 102) 104),(R (R Z4615 u43 43) u107 107),(R (R Z5794 u43 43) u107 107)⟩,⟨⟨Z1046,Z7261,Z1046,Z1046⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z4928 u43 43) u107 107),Z6060⟩⟩,⟨⟨⟨(R Z162 u20 20),Z6366,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1384,(R u126 (R u121 Z3157 121) 126),(R Z5394 u120 120)⟩,⟨⟨(R (R Z519 u15 15) u43 43),Z6586,(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,Z1659,Z3524,(R Z5582 u117 117)⟩,⟨⟨(R u65 Z849 65),Z6892,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2151,(R (R Z4775 u43 43) u107 107),(R Z5854 u120 120)⟩,⟨⟨Z1103,(R Z7512 u28 28),Z1103,Z1103⟩,Z2738,Z5015,Z6118⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z6410 u28 28),(R u7 Z309 7),(R u7 Z309 7)⟩,(R u84 Z1431 84),(R u126 (R u112 Z3306 112) 126),Z5435⟩,⟨⟨Z576,(R Z6698 u119 119),Z576,Z576⟩,(R Z1734 u38 38),Z3752,(R Z5643 u117 117)⟩,⟨⟨(R Z940 u20 20),(R Z6992 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2262,Z4811,Z5974⟩,⟨⟨(R u7 Z1146 7),(R Z7633 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2838,Z5225,Z6192⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6272,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1268 121),Z7778,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2958 121),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨(R u65 Z428 65),(R Z6494 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1497 u94 94),Z3384,(R Z5484 u117 117)⟩,⟨⟨Z653,(R Z6796 u28 28),Z653,Z653⟩,Z1833,Z4275,(R (R (R Z5758 u43 43) u107 107) u120 120)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R (R Z7192 u28 28) u80 80),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u57 Z2509 57),(R (R Z4871 u43 43) u107 107),Z6020⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6328 u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1337 u94 94),(R u63 (R u57 Z3031 57) 63),(R Z5355 u100 100)⟩,⟨⟨Z485,(R Z6542 u28 28),Z485,Z485⟩,Z1606,Z3471,Z5519⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z6859,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,(R (R u102 Z1975 102) u110 110),Z4736,(R (R (R Z5807 u43 43) u107 107) u117 117)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z7355 u28 28),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,Z2613,Z4946,Z6072⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6374,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1391,(R u126 Z3201 126),(R Z5415 u120 120)⟩,⟨⟨Z547,Z6602,Z547,Z547⟩,(R u1 Z1677 1),Z3548,(R (R Z5608 u43 43) u107 107)⟩,⟨⟨Z882,Z6897,Z882,Z882⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z4790 u43 43) u107 107),(R Z5864 u117 117)⟩,⟨⟨(R Z1123 u94 94),(R Z7568 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z5027 u43 43) u107 107),Z6128⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6418,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1435 84),Z3322,Z5441⟩,⟨⟨Z587,Z6727,Z587,Z587⟩,(R u102 Z1756 102),Z3866,(R Z5648 u117 117)⟩,⟨⟨(R u84 Z952 84),Z7005,(R u84 Z952 84),(R u84 Z952 84)⟩,(R (R Z2292 u100 100) u107 107),(R Z4822 u117 117),Z5984⟩,⟨⟨Z1184,(R Z7688 u28 28),Z1184,Z1184⟩,(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),Z5241,Z6204⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16920 ok16920)
