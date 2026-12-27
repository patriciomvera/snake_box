import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s27830 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1035913683316555804) (lf 286725) (lf 286725)) (node (lf 99517145063557) (lf 136353669906516) (lf 99517145063557) (lf 99517145063557)) (node (lf 62128917192781) (lf 1130514570432561222) (lf 62128917192781) (lf 62128917192781)) (node (lf 3244321) (lf 7674728324857902694426) (lf 3244321) (lf 3244321))) (node (node (lf 80999653353768227677749252) (lf 9150395803058917769260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174653609) (lf 1103464381204840456) (lf 16174653609) (lf 16174653609)) (node (lf 53332690001951) (lf 8191047997842755108872) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375457) (lf 7969849217236121141290) (lf 3375457) (lf 3375457))) (node (node (lf 117110136283283) (lf 8486457135990288580660) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575901) (lf 138004279754772) (lf 4362575901) (lf 4362575901)) (node (lf 58830516477995) (lf 5682263784414951669772) (lf 58830516477995) (lf 58830516477995)) (lf 1080956278874701864)) (node (node (lf 6375612447) (lf 9150503900445091135552) (lf 6375612447) (lf 6375612447)) (node (lf 5973352457) (lf 1103496268921569316) (lf 5973352457) (lf 5973352457)) (node (lf 8121147495) (lf 8191210134026410508308) (lf 8121147495) (lf 8121147495)) (lf 1117019160754192486))) (node (node (node (lf 1597579) (lf 98967321215016) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 16107044950) (lf 2751782949) (lf 2751782949)) (node (lf 14295916739) (lf 1103500669920936016) (lf 14295916739) (lf 14295916739)) (node (lf 3473717) (lf 7674728328156437577760) (lf 3473717) (lf 3473717))) (node (node (lf 81605370723245044590002182) (lf 8855301941074556616748) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 483379) (lf 1130512367248523272) (lf 483379) (lf 483379)) (node (lf 123710025179345) (lf 8191093033839028895752) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309935) (lf 7969903271426765963326) (lf 3309935) (lf 3309935))) (node (node (lf 14563860629) (lf 1116991671688265780) (lf 14563860629) (lf 14563860629)) (node (lf 12953575585) (lf 1130512368188047382) (lf 12953575585) (lf 12953575585)) (node (lf 131957436235982) (lf 6272568601973985820684) (lf 131957436235982) (lf 131957436235982)) (lf 864790093830291508)) (node (node (lf 14966841503) (lf 1035933474257403968) (lf 14966841503) (lf 14966841503)) (node (lf 113263389532298) (lf 1130517866820010022) (lf 113263389532298) (lf 113263389532298)) (node (lf 1007707) (lf 7231844335302459260950) (lf 1007707) (lf 1007707)) (lf 9150341751067296202780))) (node (node (node (lf 13221568645) (lf 918826689671823400) (lf 13221568645) (lf 13221568645)) (node (lf 58827026571307) (lf 15033204832) (lf 58827026571307) (lf 58827026571307)) (node (lf 52232641470535) (lf 5460866824533992112136) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211591) (lf 7674728330355460833316) (lf 3211591) (lf 3211591))) (node (node (lf 5435957257) (lf 11543461932) (lf 5435957257) (lf 5435957257)) (node (lf 319511) (lf 1130488178260787212) (lf 319511) (lf 319511)) (node (lf 13134604253569890156580) (lf 7231979435594699227144) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3449251) (lf 8191291225207982391364) (lf 3449251) (lf 3449251))) (node (node (lf 50029725442067) (lf 1080969471201902650) (lf 50029725442067) (lf 50029725442067)) (node (lf 6778560579) (lf 1130514567479771162) (lf 6778560579) (lf 6778560579)) (node (lf 16175145169) (lf 7231862344203410636812) (lf 16175145169) (lf 16175145169)) (lf 1105978)) (node (node (lf 12953329821) (lf 1117004865827717196) (lf 12953329821) (lf 12953329821)) (node (lf 130306155323533) (lf 1103500667370799146) (lf 130306155323533) (lf 130306155323533)) (node (lf 3482023) (lf 1044939577221431318) (lf 3482023) (lf 3482023)) (lf 810733701544968220))) (node (node (node (lf 2751537157) (lf 92366091010088) (lf 2751537157) (lf 2751537157)) (node (lf 1351112876580175884) (lf 15435907174) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 6510288981) (lf 6124994647185017716744) (lf 6510288981) (lf 6510288981)) (node (lf 3375445) (lf 1044939578295173158) (lf 3375445) (lf 3375445))) (node (node (lf 5570256915) (lf 7822284277342989189172) (lf 5570256915) (lf 5570256915)) (node (lf 8120606761) (lf 134705744805900) (lf 8120606761) (lf 8120606761)) (node (lf 9076843046387410583718) (lf 8191246156226359771144) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 954848891969896476) (lf 1044949476315889738) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 15944730714125) (lf 737338) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 1130517866417356832) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023635) (lf 6124994653782087483412) (lf 2023635) (lf 2023635)) (lf 131950455947350)) (node (node (lf 11476983971) (lf 1117009263874228308) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 134705745215550) (lf 7449731143) (lf 7449731143)) (node (lf 3244303) (lf 8781623039076013375510) (lf 3244303) (lf 3244303)) (lf 918820093004709916)))) (node (node (node (node (lf 548899) (lf 131951865233436) (lf 548899) (lf 548899)) (node (lf 810740302977712260) (lf 737366) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 123709085573325) (lf 1130522267014070342) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260709) (lf 1044953871141240858) (lf 3260709) (lf 3260709))) (node (node (lf 112710479093893) (lf 94564040261676) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953395345) (lf 1103472077786349576) (lf 12953395345) (lf 12953395345)) (node (lf 123160269275294) (lf 7231844327605877866504) (lf 123160269275294) (lf 123160269275294)) (node (lf 3514795) (lf 1044953872214982698) (lf 3514795) (lf 3514795))) (node (node (lf 12147925125) (lf 1008905279020646452) (lf 12147925125) (lf 12147925125)) (node (lf 1564735) (lf 1130491477466808342) (lf 1564735) (lf 1564735)) (node (lf 16175177933) (lf 6272559594774731063308) (lf 16175177933) (lf 16175177933)) (lf 11274616843)) (node (node (lf 4228112407) (lf 954868680830386240) (lf 4228112407) (lf 4228112407)) (node (lf 50033081294923) (lf 134705745002532) (lf 50033081294923) (lf 50033081294923)) (node (lf 974951) (lf 7969876226739257507860) (lf 974951) (lf 974951)) (lf 1117024658043895920))) (node (node (node (lf 7158066364012550996100) (lf 92365688094760) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 15033172058) (lf 11342766245) (lf 11342766245)) (node (lf 12544308436063486623812) (lf 127557308473424) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3227961) (lf 1071984265401319456) (lf 3227961) (lf 3227961))) (node (node (lf 1695889) (lf 918828887755554860) (lf 1695889) (lf 1695889)) (node (lf 1482805) (lf 1130517864806744072) (lf 1482805) (lf 1482805)) (node (lf 123709958062288) (lf 7231871349203642138632) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457393) (lf 8191327250706466537534) (lf 3457393) (lf 3457393))) (node (node (lf 10805747849) (lf 126455917625396) (lf 10805747849) (lf 10805747849)) (node (lf 5033730115) (lf 1130525562327777302) (lf 5033730115) (lf 5033730115)) (node (lf 24696987758) (lf 6125012663782550487052) (lf 24696987758) (lf 24696987758)) (lf 112159514787898)) (node (node (lf 53330676293661) (lf 126456722931776) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535388921925) (lf 134705745018918) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007277) (lf 7674584207470803320854) (lf 2007277) (lf 2007277)) (lf 7084324429206577840156))) (node (node (node (lf 11074183301) (lf 8486457129393218813992) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 15033253984) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232641372183) (lf 7305541231908302716936) (lf 52232641372183) (lf 52232641372183)) (node (lf 3408201) (lf 7674737337554715590692) (lf 3408201) (lf 3408201))) (node (node (lf 1187981) (lf 1116987273641754668) (lf 1187981) (lf 1187981)) (node (lf 4228276247) (lf 1130494775330652172) (lf 4228276247) (lf 4228276247)) (node (lf 13208400242012121219142) (lf 1044939576281907208) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3219847) (lf 8781623064364780814404) (lf 3219847) (lf 3219847))) (node (node (lf 85231410240267290920763402) (lf 112157300195386) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6778560517) (lf 1130534358689366042) (lf 6778560517) (lf 6778560517)) (node (lf 974947) (lf 7231871351402665394188) (lf 974947) (lf 974947)) (lf 12885426187)) (node (node (lf 12953329809) (lf 112157300392012) (lf 12953329809) (lf 12953329809)) (node (lf 1062963875027697804) (lf 138004279935018) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3211529) (lf 7674728322658879438870) (lf 3211529) (lf 3211529)) (lf 864776894657544220))) (node (node (node (lf 756683911430455428) (lf 1080956277062664232) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11611185293) (lf 16107044970) (lf 11611185293) (lf 11611185293)) (node (lf 136904298930389) (lf 7305586267904576503816) (lf 136904298930389) (lf 136904298930389)) (node (lf 3490133) (lf 7969876236634862157862) (lf 3490133) (lf 3490133))) (node (node (lf 12013723795) (lf 864790091213045812) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115739) (lf 1130488178797658132) (lf 34638576115739) (lf 34638576115739)) (node (lf 132506789404841) (lf 1044946173351772168) (lf 132506789404841) (lf 132506789404841)) (lf 1116978478555529244)) (node (node (lf 88521223397525) (lf 15033172026) (lf 88521223397525) (lf 88521223397525)) (node (lf 126457193447558) (lf 134705744969760) (lf 126457193447558) (lf 126457193447558)) (node (lf 2056371) (lf 8191029990041315360788) (lf 2056371) (lf 2056371)) (lf 123154631229530)) (node (node (lf 15235113123) (lf 9150593983432754987092) (lf 15235113123) (lf 15235113123)) (node (lf 14966989007) (lf 1130512371275055172) (lf 14966989007) (lf 14966989007)) (node (lf 3227925) (lf 7674566195271317061658) (lf 3227925) (lf 3227925)) (lf 1080949679992782876)))) (node (node (node (node (lf 1204357) (lf 9150359772062875484200) (lf 1204357) (lf 1204357)) (node (lf 3154452519) (lf 15033172054) (lf 3154452519) (lf 3154452519)) (node (lf 1008921229322190992) (lf 1103512763877933126) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227943) (lf 7231871362397781671968) (lf 3227943) (lf 3227943))) (node (node (lf 7527046280383705464964) (lf 94565114003500) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564660367504) (lf 1103475376321282056) (lf 105564660367504) (lf 105564660367504)) (node (lf 14966964382) (lf 1044923083607244808) (lf 14966964382) (lf 14966964382)) (node (lf 3457381) (lf 7969876249829001691198) (lf 3457381) (lf 3457381))) (node (node (lf 117110136348821) (lf 1116991671688151092) (lf 117110136348821) (lf 117110136348821)) (node (lf 1573055) (lf 1130494776001740822) (lf 1573055) (lf 1573055)) (node (lf 1957999) (lf 7453151215494289850380) (lf 1957999) (lf 1957999)) (lf 94564040146951)) (node (node (lf 10805829783) (lf 105559827857472) (lf 10805829783) (lf 10805829783)) (node (lf 58829979639883) (lf 1103486373450989606) (lf 58829979639883) (lf 58829979639883)) (node (lf 1693419988264583256) (lf 8191246162823429537812) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 16644137080))) (node (node (node (lf 4630585349) (lf 864783493203755048) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402121) (lf 15435874394) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311307415701) (lf 134705745428568) (lf 119311307415701) (lf 119311307415701)) (node (lf 3522875) (lf 7453232293481722200100) (lf 3522875) (lf 3522875))) (node (node (lf 1695879) (lf 112161729380396) (lf 1695879) (lf 1695879)) (node (lf 93091568025196665124454420) (lf 138004279656456) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709555343520) (lf 7969741112153366380552) (lf 123709555343520) (lf 123709555343520)) (node (lf 3391859) (lf 7674737355146901635140) (lf 3391859) (lf 3391859))) (node (node (lf 87970997764232) (lf 131953475846196) (lf 87970997764232) (lf 87970997764232)) (node (lf 14161584323) (lf 1130491477735243802) (lf 14161584323) (lf 14161584323)) (node (lf 132507192107241) (lf 6125039685380314759180) (lf 132507192107241) (lf 132507192107241)) (lf 9328869434)) (node (node (lf 87046201075363972919820304) (lf 131954281152576) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1495239061920055308) (lf 1130507971483648042) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3219847) (lf 7674593214670058078230) (lf 3219847) (lf 3219847)) (lf 774704904525938716))) (node (node (node (lf 188423) (lf 116559507521576) (lf 188423) (lf 188423)) (node (lf 94569476931722) (lf 15435874404) (lf 94569476931722) (lf 94569476931722)) (node (lf 103367511405016791359471638) (lf 8781280757807751200776) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162443) (lf 8191327236412815376420) (lf 3162443) (lf 3162443))) (node (node (lf 14026940553) (lf 11543593004) (lf 14026940553) (lf 14026940553)) (node (lf 532533) (lf 1130511268005314572) (lf 532533) (lf 532533)) (node (lf 131407277777063) (lf 7674728314962298044424) (lf 131407277777063) (lf 131407277777063)) (node (lf 3441021) (lf 7969930297422576746566) (lf 3441021) (lf 3441021))) (node (node (lf 711654513434574986) (lf 1117009263874179130) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 116561924366530) (lf 1130496975696117792) (lf 116561924366530) (lf 116561924366530)) (node (lf 811091) (lf 7969849200743446724620) (lf 811091) (lf 811091)) (lf 116557292945492)) (node (node (lf 1335331) (lf 1035940071595622476) (lf 1335331) (lf 1335331)) (node (lf 5436465227) (lf 1103490773108179006) (lf 5436465227) (lf 5436465227)) (node (lf 3178765) (lf 7674737329858134196246) (lf 3178765) (lf 3178765)) (lf 85769020981276))) (node (node (node (lf 352267) (lf 126455112319016) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 138000118751274) (lf 3154468903) (lf 3154468903)) (node (lf 136354476007636) (lf 8191029983444245594120) (lf 136354476007636) (lf 136354476007636)) (node (lf 3424599) (lf 8191246172719034187814) (lf 3424599) (lf 3424599))) (node (node (lf 1220629) (lf 9150449850652492824628) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 1130496974890811412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117024664621465768) (lf 8781587002582412951560) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 92368036905000)) (node (node (lf 720662262378037388) (lf 15435874362) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5973270597) (lf 1130494776941264932) (lf 5973270597) (lf 5973270597)) (node (lf 991349) (lf 6125039689778361270292) (lf 991349) (lf 991349)) (lf 1138778)) (node (node (lf 55528894308389) (lf 1117009263874310228) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040714443) (lf 1103500669115629636) (lf 16040714443) (lf 16040714443)) (node (lf 3162395) (lf 7305658335394219212826) (lf 3162395) (lf 3162395)) (lf 85769021243420)))) (node (node (node (node (lf 1335431) (lf 810740297675210792) (lf 1335431) (lf 1335431)) (node (lf 1035920284480454790) (lf 15435874390) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1728595) (lf 1130525565817438282) (lf 1728595) (lf 1728595)) (node (lf 3195179) (lf 8781397864592202580000) (lf 3195179) (lf 3195179))) (node (node (lf 385041) (lf 7822284272944942678060) (lf 385041) (lf 385041)) (node (lf 131954281611408) (lf 1130507969201946632) (lf 131954281611408) (lf 131954281611408)) (node (lf 53332287299617) (lf 7305649318299359805448) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457383) (lf 7969885257028256448574) (lf 3457383) (lf 3457383))) (node (node (lf 10256777031044682629126) (lf 9150593965840568942644) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1581121) (lf 1130507970141470742) (lf 1581121) (lf 1581121)) (node (lf 132507192058063) (lf 1044916486805815308) (lf 132507192058063) (lf 132507192058063)) (lf 11543863340)) (node (node (lf 12819095707) (lf 12885639232) (lf 12819095707) (lf 12819095707)) (node (lf 99740291233317385855918090) (lf 1103490771497566246) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1121531563521933528) (lf 8191048005539336503318) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 756690505345335324))) (node (node (node (lf 4630814725) (lf 105564391079976) (lf 4630814725) (lf 4630814725)) (node (lf 15637749897) (lf 16643981402) (lf 15637749897) (lf 15637749897)) (node (lf 1098997070629994644) (lf 138004280361054) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3375425) (lf 1044926384021225508) (lf 3375425) (lf 3375425))) (node (node (lf 1140957193) (lf 94564040491052) (lf 1140957193) (lf 1140957193)) (node (lf 1098977826827436180) (lf 1103463281961631756) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15504007363) (lf 7231889363602151653384) (lf 15504007363) (lf 15504007363)) (node (lf 3252619) (lf 8781541999571487998020) (lf 3252619) (lf 3252619))) (node (node (lf 118757994446984) (lf 1008911876090232890) (lf 118757994446984) (lf 118757994446984)) (node (lf 15235342531) (lf 1130496975293464602) (lf 15235342531) (lf 15235342531)) (node (lf 16175194321) (lf 7674566187574735667212) (lf 16175194321) (lf 16175194321)) (lf 9328951354)) (node (node (lf 106113677910173) (lf 9150539935839179931724) (lf 106113677910173) (lf 106113677910173)) (node (lf 112713566560397) (lf 1130512369530224682) (lf 112713566560397) (lf 112713566560397)) (node (lf 3285391) (lf 8191120063133374562326) (lf 3285391) (lf 3285391)) (lf 810733698726395932))) (node (node (node (lf 1237127) (lf 1080956277062549544) (lf 1237127) (lf 1237127)) (node (lf 11476942986) (lf 16107044964) (lf 11476942986) (lf 11476942986)) (node (lf 66526426882133) (lf 8191020976244990836744) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490125) (lf 7231979452087373643814) (lf 3490125) (lf 3490125))) (node (node (lf 1204243) (lf 98961818337332) (lf 1204243) (lf 1204243)) (node (lf 991297) (lf 1103496267310956556) (lf 991297) (lf 991297)) (node (lf 131407143297191) (lf 8781532959386884407304) (lf 131407143297191) (lf 131407143297191)) (node (lf 3383707) (lf 1044953874094030918) (lf 3383707) (lf 3383707))) (node (node (lf 1286173) (lf 123151745499194) (lf 1286173) (lf 1286173)) (node (lf 954875284410613892) (lf 1130512368859136032) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2007267) (lf 1044942875085275148) (lf 2007267) (lf 2007267)) (lf 14228185172)) (node (node (lf 11208532131) (lf 1008922871206690900) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 1130517868430622782) (lf 5302214727) (lf 5302214727)) (node (lf 3293453) (lf 7969930271034297679894) (lf 3293453) (lf 3293453)) (lf 8265006121918684200988))) (node (node (node (lf 1400971) (lf 136350717116456) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 1103458883646619656) (lf 7449468967) (lf 7449468967)) (node (lf 12765696389844703002650) (lf 6125012661583527231496) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3440987) (lf 1044949473899970598) (lf 3440987) (lf 3440987))) (node (node (lf 10537312403) (lf 112162266251316) (lf 10537312403) (lf 10537312403)) (node (lf 4094124077) (lf 1130514567077117972) (lf 4094124077) (lf 4094124077)) (node (lf 136355549880488) (lf 1044957168468213768) (lf 136355549880488) (lf 136355549880488)) (lf 92368037249064)) (node (node (lf 87971467526284) (lf 16107044922) (lf 87971467526284) (lf 87971467526284)) (node (lf 5973270537) (lf 1130511269615927332) (lf 5973270537) (lf 5973270537)) (node (lf 2040053) (lf 1044926382947483668) (lf 2040053) (lf 2040053)) (lf 15033524320)) (node (node (lf 88255274414894044227608580) (lf 1080980466318524500) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8781650092566125297862) (lf 134705745264708) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3440925) (lf 7010528444612839030810) (lf 3440925) (lf 3440925)) (lf 1035913683048103964))))) (node (node (node (node (node (lf 548869) (lf 126454307012636) (lf 548869) (lf 548869)) (node (lf 99517413499013) (lf 6711623766) (lf 99517413499013) (lf 99517413499013)) (node (lf 7584096337) (lf 1103496271203270726) (lf 7584096337) (lf 7584096337)) (node (lf 3277089) (lf 1044942876024799258) (lf 3277089) (lf 3277089))) (node (node (lf 81000833945388945089052676) (lf 98967589650476) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953428113) (lf 1130485978969063432) (lf 12953428113) (lf 12953428113)) (node (lf 12913153249393756454942) (lf 1044919785072312328) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408225) (lf 8781505956480817807402) (lf 3408225) (lf 3408225))) (node (node (lf 10537312389) (lf 8855392017465150701620) (lf 10537312389) (lf 10537312389)) (node (lf 4094074925) (lf 1130534358286712852) (lf 4094074925) (lf 4094074925)) (node (lf 13355992209000575549514) (lf 5903624713299868942348) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 1116985075625295912)) (node (node (lf 2080595991) (lf 954868679890862144) (lf 2080595991) (lf 2080595991)) (node (lf 1477229061658427460) (lf 1130517866685792292) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 8121147479) (lf 8781505944386189901844) (lf 8121147479) (lf 8121147479)) (lf 15436144742))) (node (node (node (lf 1335443) (lf 864783491727310888) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 16643981398) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916691) (lf 1130522267685158992) (lf 14295916691) (lf 14295916691)) (node (lf 3522869) (lf 1044942876427452448) (lf 3522869) (lf 3522869))) (node (node (lf 1187979) (lf 9150449846254446313516) (lf 1187979) (lf 1187979)) (node (lf 417811) (lf 1103492968507588616) (lf 417811) (lf 417811)) (node (lf 123710025179297) (lf 1044925282630533128) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375473) (lf 7969930293024530235454) (lf 3375473) (lf 3375473))) (node (node (lf 10805764233) (lf 12080414772) (lf 10805764233) (lf 10805764233)) (node (lf 12953567392) (lf 1130514567211335702) (lf 12953567392) (lf 12953567392)) (node (lf 16040902862) (lf 7231799293808627335180) (lf 16040902862) (lf 16040902862)) (lf 12080701492)) (node (node (lf 8191210140627843104918) (lf 1116998268758032448) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112163810721930) (lf 1103500667102363686) (lf 112163810721930) (lf 112163810721930)) (node (lf 1007675) (lf 7305631311597431685142) (lf 1007675) (lf 1007675)) (lf 92369446043676))) (node (node (node (lf 10000375941) (lf 9150503887250951602216) (lf 10000375941) (lf 10000375941)) (node (lf 58826892337187) (lf 1035951066711900256) (lf 58826892337187) (lf 58826892337187)) (node (lf 52232641470487) (lf 5534653800828964536328) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227975) (lf 7969876235535350530084) (lf 3227975) (lf 3227975))) (node (node (lf 5436088337) (lf 9150593961442522431532) (lf 5436088337) (lf 5436088337)) (node (lf 974887) (lf 1130491476795719692) (lf 974887) (lf 974887)) (node (lf 1603345245796859940) (lf 7305766411889671651336) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3473785) (lf 1044949475913236548) (lf 3473785) (lf 3473785))) (node (node (lf 50031738724379) (lf 12885426234) (lf 50031738724379) (lf 50031738724379)) (node (lf 5704884293) (lf 1130517866014703642) (lf 5704884293) (lf 5704884293)) (node (lf 1085498367919587536) (lf 7305649320498383061004) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 475147)) (node (node (lf 15100813469) (lf 13690945612) (lf 15100813469) (lf 15100813469)) (node (lf 130305886822541) (lf 1130522265135022122) (lf 130305886822541) (lf 130305886822541)) (node (lf 3514795) (lf 8781505945485701529622) (lf 3514795) (lf 3514795)) (lf 8486313007608072929308))) (node (node (node (lf 2751602697) (lf 11275026472) (lf 2751602697) (lf 2751602697)) (node (lf 11611234469) (lf 131956831289446) (lf 11611234469) (lf 11611234469)) (node (lf 66526963769429) (lf 6272568599774962565128) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391829) (lf 8781505954281794551846) (lf 3391829) (lf 3391829))) (node (node (lf 10134659219) (lf 864790090273521716) (lf 10134659219) (lf 10134659219)) (node (lf 8120705065) (lf 138004279689228) (lf 8120705065) (lf 8120705065)) (node (lf 9076870068535266164902) (lf 1044943974328483848) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 85770967367708) (lf 1044953874765119568) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 18143888187405) (lf 123152013983802) (lf 18143888187405) (lf 18143888187405)) (node (lf 127007486173379) (lf 1103500666699710496) (lf 127007486173379) (lf 127007486173379)) (node (lf 2023603) (lf 7010438369321756573716) (lf 2023603) (lf 2023603)) (lf 136348502523990)) (node (node (lf 12013854883) (lf 14227816532) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 138004280098878) (lf 7449862223) (lf 7449862223)) (node (lf 3260687) (lf 1071984264730230806) (lf 3260687) (lf 3260687)) (lf 112160655638556)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136349911810076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 123152013983830) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 132506252353741) (lf 1130525565549002822) (lf 132506252353741) (lf 132506252353741)) (node (lf 3309861) (lf 6125057710773940551712) (lf 3309861) (lf 3309861))) (node (node (lf 112711552966797) (lf 1008900880973905964) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174817449) (lf 1130493675550572552) (lf 16174817449) (lf 16174817449)) (node (lf 15034212510) (lf 7305631303900850290696) (lf 15034212510) (lf 15034212510)) (node (lf 3375461) (lf 8781650071668893925418) (lf 3375461) (lf 3375461))) (node (node (lf 14295408773) (lf 98962758090804) (lf 14295408773) (lf 14295408773)) (node (lf 4362592315) (lf 1103472078725873686) (lf 4362592315) (lf 4362592315)) (node (lf 16175177901) (lf 7010429357724455305228) (lf 16175177901) (lf 16175177901)) (lf 11275427880)) (node (node (lf 6375596055) (lf 116561118134336) (lf 6375596055) (lf 6375596055)) (node (lf 50032947060803) (lf 138004279885860) (lf 50032947060803) (lf 50032947060803)) (node (lf 974935) (lf 8191237155624174780436) (lf 974935) (lf 974935)) (lf 1117024658312331376))) (node (node (node (lf 872488965) (lf 92366090747944) (lf 872488965) (lf 872488965)) (node (lf 128104447402149) (lf 136347495727194) (lf 128104447402149) (lf 128104447402149)) (node (lf 12544308436063486623764) (lf 138004280246352) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3277113) (lf 6272640672762163413028) (lf 3277113) (lf 3277113))) (node (node (lf 1302667) (lf 918828888695078956) (lf 1302667) (lf 1302667)) (node (lf 4094074917) (lf 1130522262853320712) (lf 4094074917) (lf 4094074917)) (node (lf 123709958062240) (lf 7305658325498614562824) (lf 123709958062240) (lf 123709958062240)) (node (lf 3482023) (lf 1044953873557159998) (lf 3482023) (lf 3482023))) (node (node (lf 14563942549) (lf 1116991671688314932) (lf 14563942549) (lf 14563942549)) (node (lf 5033746499) (lf 134705744887830) (lf 5033746499) (lf 5033746499)) (node (lf 202317723713616) (lf 6272586616372495335436) (lf 202317723713616) (lf 202317723713616)) (lf 116557292929082)) (node (node (lf 10625612834976808796176) (lf 1116998268758081600) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535388921869) (lf 138004279902246) (lf 44535388921869) (lf 44535388921869)) (node (lf 16779215084) (lf 7010510428015306260502) (lf 16779215084) (lf 16779215084)) (lf 7527046286976412385308))) (node (node (node (lf 13221666949) (lf 954855487093506088) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 131956428636256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 65427317907479) (lf 7674476113383164837896) (lf 65427317907479) (lf 65427317907479)) (node (lf 3424585) (lf 7969885242734605287460) (lf 3424585) (lf 3424585))) (node (node (lf 14026940557) (lf 11543543852) (lf 14026940557) (lf 14026940557)) (node (lf 4228177943) (lf 1130496974353940492) (lf 4228177943) (lf 4228177943)) (node (lf 13208400238163494748198) (lf 8781505937789120135176) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375485) (lf 1044957172494745668) (lf 3375485) (lf 3375485))) (node (node (lf 85232590831888008332066826) (lf 1117004865827602490) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042086981) (lf 1130493677161185312) (lf 55531042086981) (lf 55531042086981)) (node (lf 974931) (lf 7969741114352389636108) (lf 974931) (lf 974931)) (lf 112159514902604)) (node (node (lf 15100813457) (lf 1080976068271964236) (lf 15100813457) (lf 15100813457)) (node (lf 1062962225558880396) (lf 1130534359763107882) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3227913) (lf 7969876227838769135638) (lf 3227913) (lf 3227913)) (lf 954848888547131420))) (node (node (node (lf 1138699) (lf 1116985074618499112) (lf 1138699) (lf 1138699)) (node (lf 15906218149) (lf 16643981418) (lf 15906218149) (lf 15906218149)) (node (lf 15101272277) (lf 7453160220494521352200) (lf 15101272277) (lf 15101272277)) (node (lf 3539285) (lf 8191237165519779430438) (lf 3539285) (lf 3539285))) (node (node (lf 14161207443) (lf 8486367063997741006900) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 1130491477332590612) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904835915945) (lf 7969930263337716285448) (lf 136904835915945) (lf 136904835915945)) (lf 1116978478823964700)) (node (node (lf 88521223397517) (lf 136347495727162) (lf 88521223397517) (lf 88521223397517)) (node (lf 126457663250566) (lf 138004279853088) (lf 126457663250566) (lf 126457663250566)) (node (lf 1859763) (lf 6125012668180596998164) (lf 1859763) (lf 1859763)) (lf 7114276871)) (node (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (node (lf 16040730831) (lf 1103492972534120516) (lf 16040730831) (lf 16040730831)) (node (lf 3162391) (lf 7969714100451206758426) (lf 3162391) (lf 3162391)) (lf 1116978477548617756)))) (node (node (node (node (lf 1335429) (lf 94569274638376) (lf 1335429) (lf 1335429)) (node (lf 6912548903) (lf 7114358870) (lf 6912548903) (lf 6912548903)) (node (lf 1080978823360118928) (lf 1130534361642156102) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3309863) (lf 7453232291282698944544) (lf 3309863) (lf 3309863))) (node (node (lf 7527046286980976582794) (lf 1080958476085575724) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131954281644200) (lf 1130496974085505032) (lf 131954281644200) (lf 131954281644200)) (node (lf 1843297) (lf 6125057697579801018376) (lf 1843297) (lf 1843297)) (node (lf 3506533) (lf 1044942878440718398) (lf 3506533) (lf 3506533))) (node (node (lf 117110136283269) (lf 12080300084) (lf 117110136283269) (lf 117110136283269)) (node (lf 12886466718) (lf 1130496975025029142) (lf 12886466718) (lf 12886466718)) (node (lf 62129856929895) (lf 7674512144379207122956) (lf 62129856929895) (lf 62129856929895)) (lf 94567328858156)) (node (node (lf 12819112095) (lf 1116998268757917760) (lf 12819112095) (lf 12819112095)) (node (lf 58829979607107) (lf 1130507971215212582) (lf 58829979607107) (lf 58829979607107)) (node (lf 136905775456473) (lf 8191327227616722354196) (lf 136905775456473) (lf 136905775456473)) (lf 6346436651858344083484))) (node (node (node (lf 1409392645) (lf 8265006128515753967656) (lf 1409392645) (lf 1409392645)) (node (lf 11342749833) (lf 136347495776346) (lf 11342749833) (lf 11342749833)) (node (lf 1098997070630109380) (lf 127557845344344) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244351) (lf 7674593222366639472676) (lf 3244351) (lf 3244351))) (node (node (lf 1695903) (lf 954857685714108460) (lf 1695903) (lf 1695903)) (node (lf 99517816152213) (lf 1103512759717183496) (lf 99517816152213) (lf 99517816152213)) (node (lf 6913040483) (lf 8191102041038283653128) (lf 6913040483) (lf 6913040483)) (node (lf 3424627) (lf 7969885260326791331908) (lf 3424627) (lf 3424627))) (node (node (lf 972865490509791368) (lf 136351522422836) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 15235326147) (lf 1130493676758532122) (lf 15235326147) (lf 15235326147)) (node (lf 16175194349) (lf 7010483400919983849484) (lf 16175194349) (lf 16175194349)) (lf 123151745236999)) (node (node (lf 10625756967207516225552) (lf 136352327729216) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 114912724082885) (lf 1103489672254357546) (lf 114912724082885) (lf 114912724082885)) (node (lf 3227907) (lf 7969741119849947774998) (lf 3227907) (lf 3227907)) (lf 8486276978811053899804))) (node (node (node (lf 319495) (lf 1008898681950879784) (lf 319495) (lf 319495)) (node (lf 94569476931722) (lf 131948912394340) (lf 94569476931722) (lf 94569476931722)) (node (lf 1777753) (lf 5534689829625983565832) (lf 1777753) (lf 1777753)) (node (lf 3195211) (lf 1044953871812329508) (lf 3195211) (lf 3195211))) (node (node (lf 1319057) (lf 131952938975276) (lf 1319057) (lf 1319057)) (node (lf 434217) (lf 1103490769752735756) (lf 434217) (lf 434217)) (node (lf 135805324288199) (lf 7969876220142187741192) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473789) (lf 8191291226307494019142) (lf 3473789) (lf 3473789))) (node (node (lf 86871888846986) (lf 14227767354) (lf 86871888846986) (lf 86871888846986)) (node (lf 954875284410613892) (lf 1130507970812559392) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 111830139851395718072385586) (lf 8191210129628363997196) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1008922873824018516)) (node (node (lf 2617548835) (lf 126457528238156) (lf 2617548835) (lf 2617548835)) (node (lf 5436465223) (lf 1130512370872401982) (lf 5436465223) (lf 5436465223)) (node (lf 3195149) (lf 7969885235038023893014) (lf 3195149) (lf 3195149)) (lf 1116978477548388380))) (node (node (node (lf 614411) (lf 1116985074618548264) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 138002266234954) (lf 4228243499) (lf 4228243499)) (node (lf 52232909905947) (lf 8781325793804024987656) (lf 52232909905947) (lf 52232909905947)) (node (lf 3473751) (lf 1044946175365038118) (lf 3473751) (lf 3473751))) (node (node (lf 46732801187861) (lf 105565196386356) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178115550791936065562) (lf 1130507970007253012) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 131957033582760) (lf 8191327221019652587528) (lf 131957033582760) (lf 131957033582760)) (lf 92368305340456)) (node (node (lf 87971467575444) (lf 136347495776314) (lf 87971467575444) (lf 87971467575444)) (node (lf 4765294601) (lf 1130496975964553252) (lf 4765294601) (lf 4765294601)) (node (lf 958565) (lf 7010483405318030360596) (lf 958565) (lf 958565)) (lf 123154631311456)) (node (node (lf 55528894341157) (lf 14227898452) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972615) (lf 972885279906660420) (lf 14966972615) (lf 14966972615)) (node (lf 3195163) (lf 7969741122048971030554) (lf 3195163) (lf 3195163)) (lf 10469720092)))) (node (node (node (node (lf 1597575) (lf 8264952085320225423400) (lf 1597575) (lf 1597575)) (node (lf 126455112851590) (lf 131948912394326) (lf 126455112851590) (lf 126455112851590)) (node (lf 5839167571) (lf 134705745313866) (lf 5839167571) (lf 5839167571)) (node (lf 3244331) (lf 7231979448788838760480) (lf 3244331) (lf 3244331))) (node (node (lf 385035) (lf 864785693166534700) (lf 385035) (lf 385035)) (node (lf 1466419) (lf 1103489669972656136) (lf 1466419) (lf 1466419)) (node (lf 1585320401457315920) (lf 7453223270889304653832) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391851) (lf 8191246185913173721150) (lf 3391851) (lf 3391851))) (node (node (lf 86871553228934) (lf 123157382692916) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356260897) (lf 882787998591647766) (lf 35738356260897) (lf 35738356260897)) (node (lf 16108085478) (lf 8781316788803793485836) (lf 16108085478) (lf 16108085478)) (lf 98965375107124)) (node (node (lf 14966579355) (lf 8486511185782886891584) (lf 14966579355) (lf 14966579355)) (node (lf 99740291233317385788735498) (lf 1130512369261789222) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905574121688) (lf 6125039690877872898070) (lf 136905574121688) (lf 136905574121688)) (lf 8264898035527627112476))) (node (node (node (lf 9463472261) (lf 7822338313941447966760) (lf 9463472261) (lf 9463472261)) (node (lf 1044928033423917192) (lf 123152416669792) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 52232775721031) (lf 1130534363252768862) (lf 52232775721031) (lf 52232775721031)) (node (lf 3506497) (lf 8781397866791225835556) (lf 3506497) (lf 3506497))) (node (node (lf 2214731789) (lf 94564711579692) (lf 2214731789) (lf 2214731789)) (node (lf 134152566636692) (lf 666609718919331852) (lf 134152566636692) (lf 134152566636692)) (node (lf 15504007331) (lf 7674611221371986198536) (lf 15504007331) (lf 15504007331)) (node (lf 3375481) (lf 7674755369545411149892) (lf 3375481) (lf 3375481))) (node (node (lf 118757994430600) (lf 105559827677242) (lf 118757994430600) (lf 118757994430600)) (node (lf 15235375299) (lf 1130507970409906202) (lf 15235375299) (lf 15235375299)) (node (lf 132507057856721) (lf 7969714092754625363980) (lf 132507057856721) (lf 132507057856721)) (lf 131950724382778)) (node (node (lf 12953329823) (lf 116561923440716) (lf 12953329823) (lf 12953329823)) (node (lf 130305886871693) (lf 1130514568553513002) (lf 130305886871693) (lf 130305886871693)) (node (lf 3293443) (lf 7305766419586253045782) (lf 3293443) (lf 3293443)) (lf 7084360458003596869660))) (node (node (node (lf 1368199) (lf 1116985074618384424) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 16643981412) (lf 1417261) (lf 1417261)) (node (lf 6510288983) (lf 5682272789415183171592) (lf 6510288983) (lf 6510288983)) (node (lf 3539277) (lf 7305766428382346068006) (lf 3539277) (lf 3539277))) (node (node (lf 1543675923) (lf 1116991671687921716) (lf 1543675923) (lf 1543675923)) (node (lf 991273) (lf 1130517865075179532) (lf 991273) (lf 991273)) (node (lf 9076870068535266394310) (lf 7453376393276635529224) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 756690508365234204) (lf 8781623065464292442182) (lf 756690508365234204) (lf 756690508365234204))) (node (node (lf 18143888236565) (lf 6711623738) (lf 18143888236565) (lf 18143888236565)) (node (lf 116561924366468) (lf 1130514567882424352) (lf 116561924366468) (lf 116561924366468)) (node (lf 2007219) (lf 7674737324360576057356) (lf 2007219) (lf 2007219)) (lf 123154362794070)) (node (node (lf 11476967587) (lf 116555346788436) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 1103500668712976446) (lf 6375989323) (lf 6375989323)) (node (lf 3326221) (lf 8191291199919214952470) (lf 3326221) (lf 3326221)) (lf 864776897073512476))) (node (node (node (lf 1663115) (lf 7822230229749414133804) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 1130480481410842632) (lf 7449600047) (lf 7449600047)) (node (lf 1826911) (lf 7231817306008113594376) (lf 1826911) (lf 1826911)) (node (lf 3539291) (lf 1044953871946547238) (lf 3539291) (lf 3539291))) (node (node (lf 12147925139) (lf 954862082821095476) (lf 12147925139) (lf 12147925139)) (node (lf 4094124061) (lf 1130517865612050452) (lf 4094124061) (lf 4094124061)) (node (lf 61030076801099) (lf 8781650052977196253192) (lf 61030076801099) (lf 61030076801099)) (lf 1035920282332479528)) (node (node (lf 1302559) (lf 16643981370) (lf 1302559) (lf 1302559)) (node (lf 5973352517) (lf 1103490771363348516) (lf 5973352517) (lf 5973352517)) (node (lf 2007253) (lf 7010528441314304147476) (lf 2007253) (lf 2007253)) (lf 126452897726564)) (node (node (lf 99517145063587) (lf 1117009263874359380) (lf 99517145063587) (lf 99517145063587)) (node (lf 1712209) (lf 138004280148036) (lf 1712209) (lf 1712209)) (node (lf 3522845) (lf 7231979445490303877146) (lf 3522845) (lf 3522845)) (lf 1080949679992897564))))) (node (node (node (node (node (lf 286739) (lf 1116978477548781596) (lf 286739) (lf 286739)) (node (lf 810742502202319010) (lf 7114276950) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 7583965201) (lf 1130517868967493702) (lf 7583965201) (lf 7583965201)) (node (lf 3178789) (lf 7674755346455666966554) (lf 3178789) (lf 3178789))) (node (node (lf 81000834017446539126980612) (lf 864785690750566444) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174817453) (lf 1130488177992351752) (lf 16174817453) (lf 16174817453)) (node (lf 12913148743045081579550) (lf 8781343808202534502408) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3473761) (lf 1044943976610185258) (lf 3473761) (lf 3473761))) (node (node (lf 12147990677) (lf 9150539922645040398388) (lf 12147990677) (lf 12147990677)) (node (lf 4094074909) (lf 1130488178931875862) (lf 4094074909) (lf 4094074909)) (node (lf 13355992209000575549482) (lf 6051198665889813790732) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 1116985075893731368)) (node (node (lf 4228112411) (lf 954868680159297600) (lf 4228112411) (lf 4228112411)) (node (lf 1477229061658411016) (lf 1103500666968145956) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 991351) (lf 7305793440084505690132) (lf 991351) (lf 991351)) (lf 15436177510))) (node (node (node (lf 1597587) (lf 92365017006120) (lf 1597587) (lf 1597587)) (node (lf 2751782921) (lf 123152416637018) (lf 2751782921) (lf 2751782921)) (node (lf 1744981) (lf 1130525566220091472) (lf 1744981) (lf 1744981)) (node (lf 3178809) (lf 7674755349754201849888) (lf 3178809) (lf 3178809))) (node (node (lf 1187975) (lf 105564659515436) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 1130514566271811592) (lf 12148170915) (lf 12148170915)) (node (lf 123710025113761) (lf 8781388844198808289288) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408241) (lf 1044949475510583358) (lf 3408241) (lf 3408241))) (node (node (lf 14563942551) (lf 8855473082258443518004) (lf 14563942551) (lf 14563942551)) (node (lf 1597507) (lf 1103496267982045206) (lf 1597507) (lf 1597507)) (node (lf 1974385) (lf 7453160222693544607756) (lf 1974385) (lf 1974385)) (lf 12080021515)) (node (node (lf 1318945) (lf 12885721152) (lf 1318945) (lf 1318945)) (node (lf 113263322349706) (lf 1130522264866586662) (lf 113263322349706) (lf 113263322349706)) (node (lf 208915397509180) (lf 7231862349700968775702) (lf 208915397509180) (lf 208915397509180)) (lf 6641602571436743295004))) (node (node (node (lf 11074117765) (lf 954855485751328808) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 126458870415456) (lf 58827831877675) (lf 58827831877675)) (node (lf 47834326425623) (lf 6124949611188743929864) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260743) (lf 1044942876695887908) (lf 3260743) (lf 3260743))) (node (node (lf 9731940489) (lf 123156845821996) (lf 9731940489) (lf 9731940489)) (node (lf 974871) (lf 1103472078054785036) (lf 974871) (lf 974871)) (node (lf 1892455) (lf 7674701293364533772296) (lf 1892455) (lf 1892455)) (node (lf 3506553) (lf 8191327254005001420868) (lf 3506553) (lf 3506553))) (node (node (lf 50031738740763) (lf 954875276826345530) (lf 50031738740763) (lf 50031738740763)) (node (lf 6778626117) (lf 1130525562596212762) (lf 6778626117) (lf 6778626117)) (node (lf 974965) (lf 7674584201973245181964) (lf 974965) (lf 974965)) (lf 1138746)) (node (node (lf 106113677893777) (lf 9150593979034708475980) (lf 106113677893777) (lf 106113677893777)) (node (lf 1062963875027697860) (lf 1130525563669954602) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3383707) (lf 7305793441184017317910) (lf 3383707) (lf 3383707)) (lf 9150395794262824747036))) (node (node (node (lf 9740061023700435124228) (lf 1008898682622050344) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11611234445) (lf 136354877866086) (lf 11611234445) (lf 11611234445)) (node (lf 8120901717) (lf 7010438362724686807048) (lf 8120901717) (lf 8120901717)) (node (lf 3424597) (lf 7305793449980110340134) (lf 3424597) (lf 3424597))) (node (node (lf 10403094675) (lf 864790090541957172) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058732654632) (lf 1130534357749841932) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 9076870067985174806694) (lf 8781541966586139164680) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 85771235967004) (lf 1044957173300052048) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 33537050976269) (lf 123152416636986) (lf 33537050976269) (lf 33537050976269)) (node (lf 113263053914246) (lf 1103503965234642976) (lf 113263053914246) (lf 113263053914246)) (node (lf 2056419) (lf 7231799298206673846292) (lf 2056419) (lf 2056419)) (lf 1106006)) (node (node (lf 15235080355) (lf 1008922871475208276) (lf 15235080355) (lf 15235080355)) (node (lf 14027448523) (lf 1130534361105285182) (lf 14027448523) (lf 14027448523)) (node (lf 3293455) (lf 6125039693076896153626) (lf 3293455) (lf 3293455)) (lf 8855392004271011168284)))) (node (node (node (node (lf 1106053) (lf 774711500656181288) (lf 1106053) (lf 1106053)) (node (lf 810742502202318980) (lf 123152416637014) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 132505178579089) (lf 134705745281094) (lf 132505178579089) (lf 132505178579089)) (node (lf 3162407) (lf 7674584212968361459744) (lf 3162407) (lf 3162407))) (node (node (lf 6346382602072256233604) (lf 94564711350316) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174620817) (lf 1103473177297993736) (lf 16174620817) (lf 16174620817)) (node (lf 123160269275294) (lf 7674566185375712411656) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391845) (lf 7305793463174249873470) (lf 3391845) (lf 3391845))) (node (node (lf 14295670933) (lf 1035926877187522612) (lf 14295670933) (lf 14295670933)) (node (lf 4362592303) (lf 1130493676490096662) (lf 4362592303) (lf 4362592303)) (node (lf 15906480301) (lf 7231790286609372577804) (lf 15906480301) (lf 15906480301)) (lf 954857688331354156)) (node (node (lf 6375858207) (lf 105559156768832) (lf 6375858207) (lf 6375858207)) (node (lf 58829040083011) (lf 1130534359360454692) (lf 58829040083011) (lf 58829040083011)) (node (lf 16712130791) (lf 1044942875622146068) (lf 16712130791) (lf 16712130791)) (lf 16107266160))) (node (node (node (lf 1409359877) (lf 11274764328) (lf 1409359877) (lf 1409359877)) (node (lf 11342766217) (lf 819290) (lf 11342766217) (lf 11342766217)) (node (lf 12544308434414017740820) (lf 1130534362313244752) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3359035) (lf 7231871364596804927524) (lf 3359035) (lf 3359035))) (node (node (lf 1695883) (lf 918828889097732140) (lf 1695883) (lf 1695883)) (node (lf 4094074901) (lf 1130525561388253192) (lf 4094074901) (lf 4094074901)) (node (lf 123709957996704) (lf 7453232278088559411208) (lf 123709957996704) (lf 123709957996704)) (node (lf 3506545) (lf 8781623061066245931070) (lf 3506545) (lf 3506545))) (node (node (lf 14563844233) (lf 12080463924) (lf 14563844233) (lf 14563844233)) (node (lf 13356277955) (lf 138004279771158) (lf 13356277955) (lf 13356277955)) (node (lf 202317723713616) (lf 7010456379322219577356) (lf 202317723713616) (lf 202317723713616)) (lf 116557561364538)) (node (node (lf 10625756950164884652048) (lf 12885770304) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 42336231399437) (lf 1130534359494672422) (lf 42336231399437) (lf 42336231399437)) (node (lf 3187075) (lf 7231871356900223533078) (lf 3187075) (lf 3187075)) (lf 7822194192156302082076))) (node (node (node (lf 13221798021) (lf 8855392010868080934952) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 136354475212896) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 103367511432038939215151174) (lf 8190984947447971807240) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3457353) (lf 7969930278730879074340) (lf 3457353) (lf 3457353))) (node (node (lf 10805715081) (lf 8855473077860397006892) (lf 10805715081) (lf 10805715081)) (node (lf 7986470951) (lf 1130507969470382092) (lf 7986470951) (lf 7986470951)) (node (lf 128108608643271) (lf 7305793433487435923464) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391869) (lf 1071984267817238596) (lf 3391869) (lf 3391869))) (node (node (lf 85232590957989897477251082) (lf 13690830906) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111747289283) (lf 1103473178908606496) (lf 117111747289283) (lf 117111747289283)) (node (lf 1007715) (lf 1044926382410612748) (lf 1007715) (lf 1007715)) (lf 1008918476045942860)) (node (node (lf 15101075617) (lf 1117004865827799116) (lf 15101075617) (lf 15101075617)) (node (lf 1062963875027648652) (lf 882809988421550142) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3260681) (lf 8191237156723686408214) (lf 3260681) (lf 3260681)) (lf 1008892084880883740))) (node (node (node (lf 106507) (lf 11275108392) (lf 106507) (lf 106507)) (node (lf 15906218125) (lf 136355548954736) (lf 15906218125) (lf 15906218125)) (node (lf 16711885013) (lf 7674521149379438624776) (lf 16711885013) (lf 16711885013)) (node (lf 3359063) (lf 7674737338654227218470) (lf 3359063) (lf 3359063))) (node (node (lf 12013756563) (lf 864790091615698996) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 1130493676355878932) (lf 32439015923739) (lf 32439015923739)) (node (lf 136905372803241) (lf 8191291192222633558024) (lf 136905372803241) (lf 136905372803241)) (lf 10470121500)) (node (node (lf 86322065875085) (lf 819258) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035941177349128326) (lf 1130534359092019232) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1728691) (lf 7010456383720266088468) (lf 1728691) (lf 1728691)) (lf 9329000538)) (node (node (lf 29140078370853) (lf 116555346903124) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893198023) (lf 1103496271069052996) (lf 13893198023) (lf 13893198023)) (node (lf 3227927) (lf 6125057707475405668378) (lf 3227927) (lf 3227927)) (lf 10469687324)))) (node (node (node (node (lf 1597573) (lf 7527082322370501181480) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 136347495727190) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1080987069898670224) (lf 1130517869235929162) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3326247) (lf 7969741125347505913888) (lf 3326247) (lf 3326247))) (node (node (lf 7527046286980775231620) (lf 1116987273641410604) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131952939434128) (lf 855758703843328008) (lf 131952939434128) (lf 131952939434128)) (node (lf 53332690018385) (lf 6272631650169745866760) (lf 53332690018385) (lf 53332690018385)) (node (lf 3539301) (lf 8781532989073698357310) (lf 3539301) (lf 3539301))) (node (node (lf 7822230220957683957892) (lf 1116991671688183860) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12886466718) (lf 1103486372377247766) (lf 12886466718) (lf 12886466718)) (node (lf 62129856929839) (lf 7969660049559096819724) (lf 62129856929839) (lf 62129856929839)) (lf 1008900883859898412)) (node (node (lf 14966595743) (lf 12885606464) (lf 14966595743) (lf 14966595743)) (node (lf 99739700883462732043010058) (lf 1103489671985922086) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905708437736) (lf 8781650059574266019860) (lf 136905708437736) (lf 136905708437736)) (lf 756690503197851676))) (node (node (node (lf 2483134469) (lf 864783494143279144) (lf 2483134469) (lf 2483134469)) (node (lf 15637749925) (lf 868442) (lf 15637749925) (lf 15637749925)) (node (lf 1098997070630109332) (lf 1130534362850115672) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3277119) (lf 7969741127546529169444) (lf 3277119) (lf 3277119))) (node (node (lf 927828394321723526) (lf 9150539918246993887276) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 134152566751396) (lf 1130534357481406472) (lf 134152566751396) (lf 134152566751396)) (node (lf 7181475939) (lf 1044926382142177288) (lf 7181475939) (lf 7181475939)) (node (lf 3473779) (lf 8191246189211708604484) (lf 3473779) (lf 3473779))) (node (node (lf 118757994446996) (lf 954868679756480570) (lf 118757994446996) (lf 118757994446996)) (node (lf 13624729795) (lf 1130494776270176282) (lf 13624729795) (lf 13624729795)) (node (lf 132507192074449) (lf 7231844329804901122060) (lf 132507192074449) (lf 132507192074449)) (lf 123154631229498)) (node (node (lf 10625756967207516209168) (lf 954875277900152908) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 130306155323595) (lf 1130511270018580522) (lf 130306155323595) (lf 130306155323595)) (node (lf 3252619) (lf 8191102048734865047574) (lf 3252619) (lf 3252619)) (lf 774704904928591900))) (node (node (node (lf 581639) (lf 92365688324136) (lf 581639) (lf 581639)) (node (lf 11544125578) (lf 136347495776356) (lf 11544125578) (lf 11544125578)) (node (lf 53332287348821) (lf 7010429355525432049672) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260747) (lf 1044928583178731558) (lf 3260747) (lf 3260747))) (node (node (lf 14027071633) (lf 136350985551916) (lf 14027071633) (lf 14027071633)) (node (lf 991285) (lf 1130512367516958732) (lf 991285) (lf 991285)) (node (lf 128108608413863) (lf 8191237149027105013768) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506557) (lf 1044949476047454278) (lf 3506557) (lf 3506557))) (node (node (lf 85772310036618) (lf 136347495612474) (lf 85772310036618) (lf 85772310036618)) (node (lf 112163408068740) (lf 1130511269347491872) (lf 112163408068740) (lf 112163408068740)) (node (lf 2023669) (lf 8781505939988143390732) (lf 2023669) (lf 2023669)) (lf 1035944471588290644)) (node (node (lf 2885984291) (lf 1117004865827848268) (lf 2885984291) (lf 2885984291)) (node (lf 6376005711) (lf 1130514569895690302) (lf 6376005711) (lf 6376005711)) (node (lf 3244301) (lf 8191246163922941165590) (lf 3244301) (lf 3244301)) (lf 10469457948))) (node (node (node (lf 1155211) (lf 11275157544) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 138002668888144) (lf 7449468971) (lf 7449468971)) (node (lf 52232909840411) (lf 5903651732698609958920) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490135) (lf 7969930279830390702118) (lf 3490135) (lf 3490135))) (node (node (lf 10182836931262867980292) (lf 8486421107193269551156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362575931) (lf 1130511268542185492) (lf 4362575931) (lf 4362575931)) (node (lf 136355080093864) (lf 1044953869933281288) (lf 136355080093864) (lf 136355080093864)) (lf 954855489039663144)) (node (node (lf 87971467575436) (lf 868410) (lf 87971467575436) (lf 87971467575436)) (node (lf 5973352519) (lf 1130507971080994852) (lf 5973352519) (lf 5973352519)) (node (lf 958549) (lf 7305631310497920057364) (lf 958549) (lf 958549)) (lf 1117015861950873696)) (node (node (lf 88253503491431971867082756) (lf 1035944469642133588) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040714439) (lf 1130522266879852612) (lf 16040714439) (lf 16040714439)) (node (lf 3244315) (lf 8191102050933888303130) (lf 3244315) (lf 3244315)) (lf 9150593952646429409308)))) (node (node (node (node (lf 1204363) (lf 810740298614734888) (lf 1204363) (lf 1204363)) (node (lf 126455045701766) (lf 136347495776342) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107603027) (lf 138004280197194) (lf 6107603027) (lf 6107603027)) (node (lf 3309867) (lf 7969849211738563002400) (lf 3309867) (lf 3309867))) (node (node (lf 385055) (lf 8486367059599694495788) (lf 385055) (lf 385055)) (node (lf 434227) (lf 1130511267736879112) (lf 434227) (lf 434227)) (node (lf 1585320401457315872) (lf 7674584199774221926408) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3441003) (lf 1044943977952362558) (lf 3441003) (lf 3441003))) (node (node (lf 10805764245) (lf 1035926877187637300) (lf 10805764245) (lf 10805764245)) (node (lf 4362592289) (lf 1130511268676403222) (lf 4362592289) (lf 4362592289)) (node (lf 131957436235982) (lf 5903633720499123699724) (lf 131957436235982) (lf 131957436235982)) (lf 864790088797028359)) (node (node (lf 12819095703) (lf 9150593972437638709312) (lf 12819095703) (lf 12819095703)) (node (lf 927853687049044106) (lf 1130514568285077542) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056315) (lf 6272613643467817746454) (lf 2056315) (lf 2056315)) (lf 756690506016423964))) (node (node (node (lf 10000343173) (lf 918826688732299304) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1080987063388242016) (lf 1400875) (lf 1400875)) (node (lf 52232775720983) (lf 134706148212846) (lf 52232775720983) (lf 52232775720983)) (node (lf 3547567) (lf 7231979450987862016036) (lf 3547567) (lf 3547567))) (node (node (lf 5435957261) (lf 1116987273641639980) (lf 5435957261) (lf 5435957261)) (node (lf 516135) (lf 1130484879725854732) (lf 516135) (lf 516135)) (node (lf 1603345245797105732) (lf 1044928581165465608) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3408249) (lf 1044946177378304068) (lf 3408249) (lf 3408249))) (node (node (lf 1269787) (lf 1035933474257109050) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 1130511268944838682) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177961) (lf 1044923083875680268) (lf 16175177961) (lf 16175177961)) (lf 136348502523962)) (node (node (lf 15100813471) (lf 112156226535500) (lf 15100813471) (lf 15100813471)) (node (lf 130306155323589) (lf 1103496269324222506) (lf 130306155323589) (lf 130306155323589)) (node (lf 3318163) (lf 7969849206241004863510) (lf 3318163) (lf 3318163)) (lf 7822230220953321111580))) (node (node (node (lf 1630343) (lf 11274993704) (lf 1630343) (lf 1630343)) (node (lf 33538124898341) (lf 1080990361923174502) (lf 33538124898341) (lf 33538124898341)) (node (lf 66526963769431) (lf 5903633718300100444168) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178833) (lf 7969849215037097885734) (lf 3178833) (lf 3178833))) (node (node (lf 1812111379) (lf 12080070708) (lf 1812111379) (lf 1812111379)) (node (lf 4362510377) (lf 1103500665357533196) (lf 4362510377) (lf 4362510377)) (node (lf 9076870068535266394278) (lf 7674737322161552801800) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 774704907143184412) (lf 1071984267951456326) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 18143888236557) (lf 7114276922) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630279) (lf 1103496268653133856) (lf 1630279) (lf 1630279)) (node (lf 2056439) (lf 7674755338759085572108) (lf 2056439) (lf 2056439)) (lf 126452897726550)) (node (node (lf 12013838499) (lf 1117009263874195540) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 1130522266477199422) (lf 7449731147) (lf 7449731147)) (node (lf 3162383) (lf 8781587010278994346006) (lf 3162383) (lf 3162383)) (lf 864776897476165660))) (node (node (node (lf 1155085) (lf 810742496698466348) (lf 1155085) (lf 1155085)) (node (lf 12953428137) (lf 666607519896076296) (lf 12953428137) (lf 12953428137)) (node (lf 53332690034775) (lf 7305604282303086018568) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277151) (lf 1071984265803972646) (lf 3277151) (lf 3277151))) (node (node (lf 14295408787) (lf 8265096207105371308084) (lf 14295408787) (lf 14295408787)) (node (lf 4362575925) (lf 1130525562193559572) (lf 4362575925) (lf 4362575925)) (node (lf 61030076801067) (lf 1071984263790706696) (lf 61030076801067) (lf 61030076801067)) (lf 1035920282600914984)) (node (node (lf 2214846491) (lf 7822338327135587500096) (lf 2214846491) (lf 2214846491)) (node (lf 5436383241) (lf 1130512369127571492) (lf 5436383241) (lf 5436383241)) (node (lf 2007221) (lf 7231979442191768993812) (lf 2007221) (lf 2007221)) (lf 136348502524004)) (node (node (lf 99517413499043) (lf 14227947604) (lf 99517413499043) (lf 99517413499043)) (node (lf 6510223437) (lf 1103512763743715396) (lf 6510223437) (lf 6510223437)) (node (lf 3178785) (lf 7969849208440028119066) (lf 3178785) (lf 3178785)) (lf 1116978477548732444))))) (node (node (node (node (node (lf 548883) (lf 10469851164) (lf 548883) (lf 548883)) (node (lf 774711505958748292) (lf 136347495645270) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 101553901350691461298487312) (lf 1103500669249847366) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3195173) (lf 1044949473094664218) (lf 3195173) (lf 3195173))) (node (node (lf 112710479126669) (lf 954857684640153644) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174653585) (lf 1130491476527284232) (lf 16174653585) (lf 16174653585)) (node (lf 15034212558) (lf 6125039683181291503624) (lf 15034212558) (lf 15034212558)) (node (lf 3490145) (lf 1044949474168406058) (lf 3490145) (lf 3490145))) (node (node (lf 14295474325) (lf 116560312827956) (lf 14295474325) (lf 14295474325)) (node (lf 4094009373) (lf 1103469879702585366) (lf 4094009373) (lf 4094009373)) (node (lf 13355992207350703931434) (lf 6124985642184786214924) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 11275395112)) (node (node (lf 6375596059) (lf 8265096213702441074752) (lf 6375596059) (lf 6375596059)) (node (lf 1663051) (lf 1130525563267301412) (lf 1663051) (lf 1663051)) (node (lf 7986798679) (lf 7674728321559367811092) (lf 7986798679) (lf 7986798679)) (lf 1138794))) (node (node (node (lf 1597603) (lf 1008898681950650408) (lf 1597603) (lf 1597603)) (node (lf 2751766537) (lf 1117015860944044122) (lf 2751766537) (lf 2751766537)) (node (lf 46734814781461) (lf 134705745363024) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211577) (lf 8191291205416773091360) (lf 3211577) (lf 3211577))) (node (node (lf 1302673) (lf 7822338316140471222316) (lf 1302673) (lf 1302673)) (node (lf 12148170899) (lf 1103496267042521096) (lf 12148170899) (lf 12148170899)) (node (lf 123709622460577) (lf 6272640657369000624136) (lf 123709622460577) (lf 123709622460577)) (node (lf 3441009) (lf 8781587032269226901566) (lf 3441009) (lf 3441009))) (node (node (lf 14563860617) (lf 9150620987438333214772) (lf 14563860617) (lf 14563860617)) (node (lf 4765294659) (lf 1130517865746268182) (lf 4765294659) (lf 4765294659)) (node (lf 202317723713616) (lf 7674521151578461880332) (lf 202317723713616) (lf 202317723713616)) (lf 12080734260)) (node (node (lf 53328528777233) (lf 9150620994035402981440) (lf 53328528777233) (lf 53328528777233)) (node (lf 1679437) (lf 1130525563401519142) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 7305649325995941199894) (lf 2056429) (lf 2056429)) (lf 774704901707366428))) (node (node (node (lf 13221601413) (lf 954855486690852904) (lf 13221601413) (lf 13221601413)) (node (lf 58827831894059) (lf 1117015860944126048) (lf 58827831894059) (lf 58827831894059)) (node (lf 65427317907527) (lf 7231754255613330292744) (lf 65427317907527) (lf 65427317907527)) (node (lf 3342663) (lf 8781532974780047196196) (lf 3342663) (lf 3342663))) (node (node (lf 10805715085) (lf 1035922479141126188) (lf 10805715085) (lf 10805715085)) (node (lf 4228276263) (lf 1130493675819008012) (lf 4228276263) (lf 4228276263)) (node (lf 61029808136231) (lf 7969849198544423469064) (lf 61029808136231) (lf 61029808136231)) (node (lf 3187075) (lf 1044953873959813188) (lf 3187075) (lf 3187075))) (node (node (lf 50031738707987) (lf 112156897542202) (lf 50031738707987) (lf 50031738707987)) (node (lf 6778691653) (lf 138004279803930) (lf 6778691653) (lf 6778691653)) (node (lf 1007735) (lf 6272640659568023879692) (lf 1007735) (lf 1007735)) (lf 12886007872)) (node (node (lf 123708011454621) (lf 123158993305676) (lf 123708011454621) (lf 123708011454621)) (node (lf 936861435992506508) (lf 134705745051690) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3178761) (lf 7453367393773962166294) (lf 3178761) (lf 3178761)) (lf 98966515908636))) (node (node (node (lf 11342585993) (lf 123156577386536) (lf 11342585993) (lf 11342585993)) (node (lf 15906218155) (lf 1117024657037197418) (lf 15906218155) (lf 15906218155)) (node (lf 8120967257) (lf 7231799291609604079624) (lf 8120967257) (lf 8120967257)) (node (lf 3473749) (lf 7674728331454972461094) (lf 3473749) (lf 3473749))) (node (node (lf 10403111059) (lf 8265006135112823734324) (lf 10403111059) (lf 10403111059)) (node (lf 34638710399003) (lf 1130485979774369812) (lf 34638710399003) (lf 34638710399003)) (node (lf 136905372803303) (lf 7674755336560062316552) (lf 136905372803303) (lf 136905372803303)) (node (lf 1080949681536499740) (lf 8781650092559614853200) (lf 1080949681536499740) (lf 1080949681536499740))) (node (node (lf 10478020867438799912972) (lf 1117015860944044090) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1035941177349128326) (lf 1130525562998865952) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056403) (lf 7305586274501646270484) (lf 2056403) (lf 2056403)) (lf 1138774)) (node (node (lf 12013887651) (lf 1008922871877861460) (lf 12013887651) (lf 12013887651)) (node (lf 14027448519) (lf 1103490773510832196) (lf 14027448519) (lf 14027448519)) (node (lf 3195157) (lf 7010483408616565243930) (lf 3195157) (lf 3195157)) (lf 85768618557468)))) (node (node (node (node (lf 1138821) (lf 774711501998358568) (lf 1138821) (lf 1138821)) (node (lf 2751782947) (lf 1117015860944044118) (lf 2751782947) (lf 2751782947)) (node (lf 1080987069898670284) (lf 138004280164422) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3211559) (lf 6272640670563140157472) (lf 3211559) (lf 3211559))) (node (node (lf 7526974222789667537028) (lf 1035922479140782124) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174817425) (lf 1130494775062216712) (lf 16174817425) (lf 16174817425)) (node (lf 123160269275294) (lf 7969714090555602108424) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424613) (lf 7674728344649111994430) (lf 3424613) (lf 3424613))) (node (node (lf 99516339626117) (lf 1080962874132316212) (lf 99516339626117) (lf 99516339626117)) (node (lf 11732417495893935505438) (lf 1103473178237517846) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 131957301805228) (lf 7305577262904345001996) (lf 131957301805228) (lf 131957301805228)) (lf 94567060389932)) (node (node (lf 10805829787) (lf 1008911876090413120) (lf 10805829787) (lf 10805829787)) (node (lf 58829979623499) (lf 1130496976098770982) (lf 58829979623499) (lf 58829979623499)) (node (lf 2039929) (lf 7969885233938512265236) (lf 2039929) (lf 2039929)) (lf 16644104312))) (node (node (node (lf 2483101701) (lf 7822284270745919422504) (lf 2483101701) (lf 2483101701)) (node (lf 15637749927) (lf 126450951569498) (lf 15637749927) (lf 15637749927)) (node (lf 12544308436063486509076) (lf 1103503968992739416) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3440955) (lf 7305658340891777351716) (lf 3440955) (lf 3440955))) (node (node (lf 1302663) (lf 9150503889449974857772) (lf 1302663) (lf 1302663)) (node (lf 3557072917) (lf 134705744773128) (lf 3557072917) (lf 3557072917)) (node (lf 1013431976446263456) (lf 7674593206973476683784) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3359091) (lf 1071984267414585406) (lf 3359091) (lf 3359091))) (node (node (lf 14563942537) (lf 9150666023434607001652) (lf 14563942537) (lf 14563942537)) (node (lf 13624713411) (lf 1130534358420930582) (lf 13624713411) (lf 13624713411)) (node (lf 24696987728) (lf 7969687071156861091852) (lf 24696987728) (lf 24696987728)) (lf 9328836666)) (node (node (lf 10625756967207516225564) (lf 9150666030031676768320) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 44535388872717) (lf 855777395541000234) (lf 44535388872717) (lf 44535388872717)) (node (lf 3195139) (lf 7305658333195195957270) (lf 3195139) (lf 3195139)) (lf 774704903854850076))) (node (node (node (lf 73735) (lf 9150539916047970631720) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 126450951569508) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 103367511432038939215151126) (lf 1044912088490803208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3490121) (lf 8781587017975575740452) (lf 3490121) (lf 3490121))) (node (node (lf 1187977) (lf 126455380754476) (lf 1187977) (lf 1187977)) (node (lf 7986470935) (lf 1103489670241091596) (lf 7986470935) (lf 7986470935)) (node (lf 131407277777095) (lf 7453367386077380771848) (lf 131407277777095) (lf 131407277777095)) (node (lf 3416479) (lf 1044946177512521798) (lf 3416479) (lf 3416479))) (node (node (lf 85232590957989897410068490) (lf 116554944118842) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289221) (lf 1130494776672829472) (lf 117111747289221) (lf 117111747289221)) (node (lf 1007699) (lf 7231979437793722482700) (lf 1007699) (lf 1007699)) (lf 13691347020)) (node (node (lf 8265006124671624773776) (lf 13691027532) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1695823) (lf 1130511271360757822) (lf 1695823) (lf 1695823)) (node (lf 3293449) (lf 8781532967083465801750) (lf 3293449) (lf 3293449)) (lf 85768618328092))) (node (node (node (lf 221195) (lf 1035920280386322472) (lf 221195) (lf 221195)) (node (lf 1062944631225090188) (lf 137999850315814) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16711950553) (lf 7969669054559328321544) (lf 16711950553) (lf 16711950553)) (node (lf 3408215) (lf 7969885243834116915238) (lf 3408215) (lf 3408215))) (node (node (lf 14161240211) (lf 8855301945472603127860) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 1130494775867523092) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136355549880550) (lf 1044949471886704648) (lf 136355549880550) (lf 136355549880550)) (lf 810740300963545128)) (node (node (lf 88521223348365) (lf 126450951569466) (lf 88521223348365) (lf 88521223348365)) (node (lf 5436399685) (lf 1103473179177041956) (lf 5436399685) (lf 5436399685)) (node (lf 9224480056518695862450) (lf 7969687075554907602964) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1106010)) (node (node (lf 55528357437477) (lf 1080980466318475348) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966972619) (lf 936856482887630916) (lf 14966972619) (lf 14966972619)) (node (lf 3277079) (lf 6272640667264605274138) (lf 3277079) (lf 3277079)) (lf 1035913683048022044)))) (node (node (node (node (lf 1204359) (lf 7822230227550390878248) (lf 1204359) (lf 1204359)) (node (lf 92370185240710) (lf 819286) (lf 92370185240710) (lf 92370185240710)) (node (lf 1080987069898653840) (lf 1130522267282505802) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3162411) (lf 1044926383752790048) (lf 3162411) (lf 3162411))) (node (node (lf 253969) (lf 11543199788) (lf 253969) (lf 253969)) (node (lf 131954281644176) (lf 1103486371437723656) (lf 131954281644176) (lf 131954281644176)) (node (lf 53332689952801) (lf 7231862342004387381256) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359079) (lf 7674737351848366751806) (lf 3359079) (lf 3359079))) (node (node (lf 1237015) (lf 12080332852) (lf 1237015) (lf 1237015)) (node (lf 1564830) (lf 855766400827375638) (lf 1564830) (lf 1564830)) (node (lf 13503521126143398363182) (lf 8191020978444014092300) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1116987274648551468)) (node (node (lf 10671579287) (lf 1116998268757950528) (lf 10671579287) (lf 10671579287)) (node (lf 99740291179273090748661770) (lf 1130511269750145062) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905708437720) (lf 6125012669280108625942) (lf 136905708437720) (lf 136905708437720)) (lf 7527028272577902870556))) (node (node (node (lf 4630618117) (lf 9150449844055423057960) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 16107044954) (lf 128104447385737) (lf 128104447385737)) (node (lf 1098995421161226388) (lf 134705745477726) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3350935) (lf 8191102056431446442020) (lf 3350935) (lf 3350935))) (node (node (lf 1187857) (lf 116559775957036) (lf 1187857) (lf 1187857)) (node (lf 134152566751380) (lf 666609718516678668) (lf 134152566751380) (lf 134152566751380)) (node (lf 7181492323) (lf 8781397851398063046664) (lf 7181492323) (lf 7181492323)) (node (lf 3506547) (lf 1044943978355015748) (lf 3506547) (lf 3506547))) (node (node (lf 118757323341960) (lf 105559156588602) (lf 118757323341960) (lf 118757323341960)) (node (lf 14161600707) (lf 765696606900404250) (lf 14161600707) (lf 14161600707)) (node (lf 16175194345) (lf 7305631306099873546252) (lf 16175194345) (lf 16175194345)) (lf 9060515898)) (node (node (lf 10805829789) (lf 954875278302806092) (lf 10805829789) (lf 10805829789)) (node (lf 114912724082829) (lf 1103490771766001706) (lf 114912724082829) (lf 114912724082829)) (node (lf 3260675) (lf 1044926383081701398) (lf 3260675) (lf 3260675)) (lf 9150359765465805717532))) (node (node (node (lf 1122439) (lf 92366090977320) (lf 1122439) (lf 1122439)) (node (lf 94569476931722) (lf 868452) (lf 94569476931722) (lf 94569476931722)) (node (lf 5973401685) (lf 7305577260705321746440) (lf 5973401685) (lf 5973401685)) (node (lf 3457357) (lf 8781415882289246978086) (lf 3457357) (lf 3457357))) (node (node (lf 1712273) (lf 864790088797077556) (lf 1712273) (lf 1712273)) (node (lf 532521) (lf 1130514566540247052) (lf 532521) (lf 532521)) (node (lf 135805726941383) (lf 1044942874816839688) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539325) (lf 8191327255104513048646) (lf 3539325) (lf 3539325))) (node (node (lf 86871821664394) (lf 704570) (lf 86871821664394) (lf 86871821664394)) (node (lf 116561454579844) (lf 1103490771094913056) (lf 116561454579844) (lf 116561454579844)) (node (lf 2056437) (lf 7674728317161321299980) (lf 2056437) (lf 2056437)) (lf 1117009264881107028)) (node (node (lf 2886000675) (lf 136353133035596) (lf 2886000675) (lf 2886000675)) (node (lf 7449747535) (lf 936853183950094398) (lf 7449747535) (lf 7449747535)) (node (lf 3260685) (lf 7674755344256643710998) (lf 3260685) (lf 3260685)) (lf 7822284264148849655836))) (node (node (node (lf 1269899) (lf 131952670539816) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 138004682154094) (lf 4228243495) (lf 4228243495)) (node (lf 12765696389844703002698) (lf 6051225685288554807304) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3391835) (lf 8191291208715307974694) (lf 3391835) (lf 3391835))) (node (node (lf 10182981046450943836164) (lf 9150503893848021368884) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4094124085) (lf 1130512368053829652) (lf 4094124085) (lf 4094124085)) (node (lf 1117024664621465768) (lf 8781623031379431981064) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 92368037134376)) (node (node (lf 86321998758028) (lf 1117024657037197370) (lf 86321998758028) (lf 86321998758028)) (node (lf 5436399625) (lf 1103489671851704356) (lf 5436399625) (lf 5436399625)) (node (lf 958517) (lf 7969714097152671875092) (lf 958517) (lf 958517)) (lf 15033491552)) (node (node (lf 88255274414891845003001860) (lf 126458065109076) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16040845519) (lf 1130525565414785092) (lf 16040845519) (lf 16040845519)) (node (lf 3277083) (lf 1044926383350136858) (lf 3277083) (lf 3277083)) (lf 123155772080156)))) (node (node (node (node (lf 1335435) (lf 9150395800859894513704) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 868438) (lf 1384489) (lf 1384489)) (node (lf 6107619411) (lf 1130534361910591562) (lf 6107619411) (lf 6107619411)) (node (lf 3522861) (lf 7305793446681575456800) (lf 3522861) (lf 3522861))) (node (node (lf 647215) (lf 864785693569187884) (lf 647215) (lf 647215)) (node (lf 3959857203) (lf 1103490769484300296) (lf 3959857203) (lf 3959857203)) (node (lf 1585320401054597152) (lf 7969732104954111623176) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3285391) (lf 8781541996272953114686) (lf 3285391) (lf 3285391))) (node (node (lf 10134659209) (lf 1080962874132430900) (lf 10134659209) (lf 10134659209)) (node (lf 1441187619047702560) (lf 1103490770423824406) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16108085454) (lf 6051207673089068548108) (lf 16108085454) (lf 16108085454)) (lf 864790088797028363)) (node (node (lf 14966579351) (lf 123158187999296) (lf 14966579351) (lf 14966579351)) (node (lf 927853687049044106) (lf 1103496269055787046) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007723) (lf 7010483406417541988374) (lf 1007723) (lf 1007723)) (lf 756690506419077148))) (node (node (node (lf 11074084997) (lf 8265060171711282511912) (lf 11074084997) (lf 11074084997)) (node (lf 32438747504683) (lf 1117015860944076896) (lf 32438747504683) (lf 32438747504683)) (node (lf 48934106488855) (lf 138004683096174) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162439) (lf 7969849213937586257956) (lf 3162439) (lf 3162439))) (node (node (lf 2214731785) (lf 94565114265644) (lf 2214731785) (lf 2214731785)) (node (lf 516119) (lf 1130485979237498892) (lf 516119) (lf 516119)) (node (lf 1603345245797105700) (lf 8781415865796572561416) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3424633) (lf 7969930296323065118788) (lf 3424633) (lf 3424633))) (node (node (lf 32437539397651) (lf 105560230330426) (lf 32437539397651) (lf 32437539397651)) (node (lf 1613893) (lf 1130512368456482842) (lf 1613893) (lf 1613893)) (node (lf 16175177937) (lf 6125057699778824273932) (lf 16175177937) (lf 16175177937)) (lf 136348770959418)) (node (node (lf 10805813393) (lf 1117004865827684428) (lf 10805813393) (lf 10805813393)) (node (lf 114912724033677) (lf 1130517867088445482) (lf 114912724033677) (lf 114912724033677)) (node (lf 3416479) (lf 8191210135125922136086) (lf 3416479) (lf 3416479)) (lf 810733700605444124))) (node (node (node (lf 1122313) (lf 1008898681950912552) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 1117019159479009382) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120901719) (lf 6051207670890045292552) (lf 8120901719) (lf 8120901719)) (node (lf 3342673) (lf 8191210143922015158310) (lf 3342673) (lf 3342673))) (node (node (lf 1812127763) (lf 7527136372163099492404) (lf 1812127763) (lf 1812127763)) (node (lf 8120705077) (lf 1130525561656688652) (lf 8120705077) (lf 8120705077)) (node (lf 8781695141208057757862) (lf 7969885227341442498568) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 85771235573788) (lf 8191291228506517274698) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 33537319477275) (lf 136347495645242) (lf 33537319477275) (lf 33537319477275)) (node (lf 6912925767) (lf 936836691678330912) (lf 6912925767) (lf 6912925767)) (node (lf 2023651) (lf 1044949472155140108) (lf 2023651) (lf 2023651)) (lf 9329000534)) (node (node (lf 15235063971) (lf 14227783764) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 1130525565012131902) (lf 6375989319) (lf 6375989319)) (node (lf 3211535) (lf 1044953870872805398) (lf 3211535) (lf 3211535)) (lf 105563585773596))) (node (node (node (lf 42334217805837) (lf 810742497637990444) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611218065) (lf 1130484879457419272) (lf 11611218065) (lf 11611218065)) (node (lf 53332690001999) (lf 7674539163777948139528) (lf 53332690001999) (lf 53332690001999)) (node (lf 3318163) (lf 7231979454286396899370) (lf 3318163) (lf 3318163))) (node (node (lf 99516339626131) (lf 954862083760619572) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362575917) (lf 134705744871444) (lf 4362575917) (lf 4362575917)) (node (lf 61030076604459) (lf 5534689831825006821388) (lf 61030076604459) (lf 61030076604459)) (lf 92368305733672)) (node (node (lf 2214846487) (lf 918839882871832640) (lf 2214846487) (lf 2214846487)) (node (lf 5973254153) (lf 1130514568150859812) (lf 5973254153) (lf 5973254153)) (node (lf 2023543) (lf 7305766418486741418004) (lf 2023543) (lf 2023543)) (lf 1106020)) (node (node (lf 99517413531813) (lf 131955623329876) (lf 99517413531813) (lf 99517413531813)) (node (lf 7583965261) (lf 1130534361507938372) (lf 7583965261) (lf 7583965261)) (node (lf 3211553) (lf 8191210137324945391642) (lf 3211553) (lf 3211553)) (lf 10469802012))))))
set_option maxRecDepth 524288 in
private def p27830 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ba2575caeb1662058456146178d8e185a7dccbbb1e3a2ee27dbc3a11f4a0e9c7dac02b01053ece30085cb8d72172a7d8caa51e3a2a82035c06b00de01c459a8b8f03323dda7d4cfa900a2046418883190366124c2438ba7089211f45cd8a351e3a13fc5ce4faf973a3c745cd4fa981b2037c7d44fad8db218b27d5c32f07993ea62818b349f4f02cc18b4fa580f63c741d08ad5076e30127d1c43d14093e865ce84c718013e7e36485d29f3b0ddc5d04ef98aa6169477c86ae9f3730147c68c2485db154c176868a9f33077c25f46d18da216927cbc04501193e56038805303ae3df4125860f1f271b2430c4f9182462a927c7c0531ef93e361f984909f170d147894f8982fa057405080830ff3177436385d08f8701d401d808c8f671ecc3e181f30ff13bce0918ef29f0f00ec01e81769f0b2efc1ba812717853d461f28f509f070f741f08c009f0317840504f7f80a601545cd4f7d83ae08527a8c0751ea13dee1958f7988920d827bbcf39004609627bac4ff065611d41cd4f73805602e42dc4f719e3a302a7b7c0d901be140c59c4f6d967e3c745a04f07807e3c1a7b5c07b07ca02d27b4c05b00d13d9e2f686b90bc13d9627f8b229ec701bc0388b389ec301d40b78f4a96f31b1c2f545e780a2179a45fc051005e02fc2dcc065014216e42e345ad96f22a2c1b98b7c84833d6c02d85ad00ea090445f8311062e09f405981a10332085c61d8b49004e0e9460f847510c53d7e0ea8071077e0edc5ff8c1f00720ca40054f5d898a0d827aac319035522fe7aa8f5b00b62e342d688bf043e089c45c8ab49eb72eb418b819d05822cba7acc27d00d13d562d6826904812c0e18c83108c1b087c10b42c5858a1832444c11f160505ae0b587108b6b1b1c30645ad8b5a16c605583168b5b2b94120824716da02ec03685a70b5a2f2c13785b1062e02bc0d0819d033230ec5978b4902ba01447a488890b6a02841388bad0bef08a410b45b18b4e09042d6826f17962b941238b6d0176222403688bf0032008c0ec8503175a2d24029827102ba3d545728241048e2db40118503169205742d68bcb0b4e09bc0ec8bad04e2014c01380bb111201b405981a1033a0e9461d8b2f183e3d2406f84750bed16b65728241048e2db405d888900da096c1318259171a008c01380350a062d240ae80810ba216b42f885b1062602cc0d0819d074a30ec5978c1f01be11d40a545b18a062e34120824704b60c64572803516da02ec444806d1692057404085d30b6217fc0d548bf8482029c14183128483091c12046559e3a0ee41db8c1317fe0dbc61645f7829602842f986c90bbd091e0c988be8483091c7a98bcb00e22db44448317014e02ac0d0819d033230ec5978b491e921acc06f8241017602fc0618ae5156a30b401d8091074e0edc1df8c1f17fe11d4194814b072a17dc34f86548483014403885b5014208fc12089749eaf17f40d645b581be01442da4f55862602d418c83cf03563d3e0508f4d8b7217f2779c11f02e522e601d80688e2301dc0a946b39e9a057403a8ae48d3b16b42e380648bcf037c05085b58bba177c2f085ad0b6216d42fe85f30bda06b40a5847d0231140e0cc8f38858b1b1c2e340f5835603d42ff86c90bcd091e16283170e261c447a78f531796029c0d0819d0332064c61d8b2f1692037c1238c1f1e3a304c22488b885db1b6435742c5862e232c46884b5112e3d4c5e58a770b3a06840ce819918762cbc5a4847508e60bb416285031de61acc34e4f5380f209527a8c3b707411a6e367869a8b7b030c0d5420d8c2602842de85e4840b0814009820c9e9f22245b6817b117f0c84189488982f605f40bf8b49165e1ebe03b80e702ad16e636385dc848f2d245b68f4d1e9201bc23a88bf1112091c3d7814b02ea05cc2f985f7008602442d885b9074e177c32a839501420ca40618bff077e30b27a6c15902b605745818ae51e97010c0464f4987be0f6c7a3cc131e3a307a7a2c0af062d3d0e05383169e83016c79fc1d9042d3cf602b8f3a8d5314a42e0c5c10d513cee06780689e7301dc0ab41e583c607942b74efb88da3ca22e1c5c30d891b362bd85aa8b0316042c845bf8b7e1b3477d4f378b2215c479686bc9e6b06fc0bc45c58b8a1b2e36585a49e67161c1af844c9e631274797c6831e5b16fc36685a483bb077401446398b8a18e2795c2d510fd3ca62bc85968bf317e4332c6c10cc93c9e2bc84e70b1a1652359c6c10d653c962268f238cc219b636c866c9e430a3c05a45318a6216aa20bc1c5010e05d2207c40f0152105a78fc57508ae106c214425380f2076c1294f1d80f60fb419a83a49e3715f415a4f1986ea338a78bc69f0bdd3c5605680b100513c4e2b984c303bf169434786c10da107760ee81df0add3c461fb80b49e1f16342cc4f0d87a2101a2cdc5790b3512962528f0b87d21052784c057019e08cc0344f0780ae08dc034448b954a11d4556439d80f60cbc1ce4487891602cc2434f0580ae03440344f03832a1294780c3e909193bfe02b83e706cd0e761d983e507393bf61f383649df715c42d24ef98db21b2a128c1e104a13bde35e868d8d9e1a3277ac50d0b553bce2cf84b50aa53bc6210842300513bbe2d182a106160bd41774eed83c20872775c5a108fa107c23b498f88be119c4c745918ae21642774c35f0705) (q (ReplayFast.packedGroup 6 0x5745798acd0086405e1df808ea02302cc057848709422f7421f901117a5405605980af06ee0df45e98bcf20230cb41b2500b8be61b242ff9009835a124c2435003857e2e4a7e3c02f044e0192322c02b02ba02022f7ca3512ea050c40345d39796191c5c644d998323c741d28c0b065e0dcc5fb409ba006066c0cc809b057e2f7a186c0b307b20f746058c3b02db1364291409b8136063c0cc817b016602ac02785ef1f8e2e4c5a78faf02da19145c78fd504b2096c011802702aa0e940ac8b9d00e60c3436485d301023f2e7fd8ac8861b177c2ff80a1061a06aa322c09b1f5e400c0cc8b931f8e04f42cb817b0166013c03882730142178435c86430c8a2e7427f8bad0a4613147bd8b9b099e2eaa0b6c02b005a2b240b68aee8c8b026c05980ab1e3a0e945cd832f06e62e5a2f7c0b30bde0f8c1ef8f490c7f402429145ef9fea400c0cc900b0c7e190c32286c70d721a7c2e885e10bde40445d88fcb04ea2f947ff8be2a02709ec5e55011857e400a805d0030332013c80582bf1eb916b605980ab00be2dfc78e83a5065e16b27aec0b3015e02ac5ea8f1d074a2f4c013832508923d7410e500f8892255a805cff5200604f42cb8199201613fc806c2bf1761402e8018199009e402c806900f098a3dec80884d9057e2f4a808c2bf17c9403e05980af043a148c0ec8b8ca01b01cc7fa9003031e06640bd80b3201e148c0398ff5009e13147bd84d917a62d648068bb8a01f2f945b68bcb201b09cc45f500b815e013c10f821b098a3dec8048c1309aa30fa804c4d91ffe303a801c09b027a165c3d78b111fea2c4c8038b2309fe400c5975007816602ac78e83a51642401619783731639400e5968fff816613442914f7987c63d227aacb6b0a6e2db21c6cb5b1e3a2d62108cb510c8e2d2a107c5410529026e09e8597031e066c0cc817b016602ac027820f0596026c5a98bdf043e088c1088213017e2dd45f18647176201c41c683191eaa147c5f283e309fe02845ea85e11e3a0e9435c8bd3064a190c7bc4f558a6e15045f28bd907c6125c7a6c0a11e9a06ca1c6c647176202cc05380ab0b4e0a647f185370a822f9427f8bd507423eac1d2420f8f5e3d5455f802b03362ca47e28199163209dc0c78b09017e05ec0278fff0142177c36485af0bba1b1c2fe85c70ba204f42cb80a70156019410f820f071a05540ac81ab01020c64800c25b05210e363d7818f161202cc055802501b203941d2800b15ce2c8c1c6816301053d563d7819b16523f140cc8b1904ee063c58480bf02f6013c7ff80a10bba1b1c2fe85c702da2b9c0168065043e088c5868f551f2d3ffe038806d16263ff67fd8abe9f8b0f6c1ef8b231e3a2c8204dc18f033202ac02782cb1f8a2d4c05f80650b8e172436386c90bba17ac2e98fcb013609c45d88fd51ff6096412d8acd004602040ac81549f9706640c78b53017e066c5ef817b009e3f2c57980db023211245e98f1d17aa01cc1ed80a09f9706640c78b53017e066c5ef817b016602ac027816d01ca2b340aa806d02b202841ed83d507be3edc5ea4f5582b2063c3d7817b161a2c247aa8fca9fe714dc28d464783b63fca31bc6370c8d3fee03a826504a93fe629b851e9fef1fe40504fc7817e02e45a78fc715913fd603c8fdc9fe701e413182569fe33ecc0d54fef85d60522576c02b005a2bb47cb8abc9fdb029c1484feb8b9617527f4c2eb04913f9e20f847d08f13cee28c85650aba169c79d415380ee0a4405380c902a63ce407281789fcb01dc0088049008a05540ab818f02f13cee26d83e70a85197e02b803d1e75176e32f86370bb53f8e064826905213e5e03a80c904d23e5a7f0c1c102e53f7e0e684b09fbb078412c461d8c3a002c33f85ba9fb704741914fd38a72147a7e8c51109c9170e2e186689f97029c0c7829104d205e2476c4d5043519de36786768b2f23b42cb82db14d5165e3c38a3511da155c2b4855d05a6165c496846f056e287c2438a4901f6041423e815516891afe36086be9f932cec3d78b1891db08fc43a46638d9e198a468c3a517a918e618c863912e908fe11f88ed11a209f418848ed92ea23b459d88d104fa18e618589ac8c5b18e431648ed8f5e01dc7e489ad12ea0c2c58c85570ad2157416082d105b22e4c114822f056a3f4a11fc9751f9608fc3d78fcd16323f6c7e888ec9fb73f343d78fd985822c627ebcbd507ba2f927eac07704a923b67e68b9311da08a45ba48ed8f5e3f3403b825b11da3ce40c782551762097c566822d02da04c2476c5690aae07ac15a8fcd0aba039457982af11da0b641178fd38b2a24aa7e8cfcd00ee096c16083231726063c114816b04aa2dd4566825f17613f360cc8316847f3f2c12d8b3b1ea60c5c59c8f63033a08fc58282c116760c5c0c98b3103422d140ce8b0502f602cc1888b35051608a4116851f16662a1412083e3117d3f2e7e58fcd04523f3e15e8b349f9b15a45998f1b125a07cc52b4fcb86120c2c4d680771f930c8c0c781c102a53f1e0c7816a8f5f065c3d7416d80ee05b27e2c077005600b45668af302db03940b681549ec3031c7b045c58b8a18b27e1cb3909fe2d027e0c48b15093efe1f580b49f7b0ddc5df4fbb8656002a7d7c3df07b63eba3e1c0c50f853d2e072850295d7029c0558f4a95d32bac5748abd02b62b02574c16302ba) (ReplayFast.packedGroup 6 0x1ac0c8817b009e01bc80e9011204a08341ed83df07194096060853916c1404605581d103ae404234ec69d0bb9407605f806f20523edc05980610a46131428f817b009e40740e9820d07aa3fe429c8c2aa03b409480e5029a03a088c04d8061204e01ac0c885110166147c8128f54a04f3fe45a3502580c201ac0c885d90166147c29185650aba3fe429c84e1171612b46158f1d0c8e125c60e8bc908ea0bac4ac501d80c201ac0ce8f7c9ffb0f6c1ef8bd51e3a2f4a7dbc06100d606747a482771efb3fe45f14f49a03a018242fc15d092e1e6a030c06b033a0184108c21104f209ec5c94211975a09dc5f2406190be01ac0c8819d0bb2026c0bd80ab009e01845d68b4916da2f9461d8f4900de02842ee86c70b8e08445e5825903b640645c6421181362d24037817b009e3d2405085df0d9218642f980b3014e02ac17581d70492096c359814d08ea307c78e83a518260cbc1b98bfe80c3217c035819d0bb2026c0308ba717be2d141088bc505d63df41ee83e11ee33dc460c4f7d84222f140eb809b168a01bc0bd80b30156013c05085df0d92186412784ff09b1084604d8b4500de05ec05980af0156013c12c802703a2076c1d28b871832088c1ee820d098a131c1b38c0a80c30f8c42f809b016602ac0308597166a08447e18f1d074a2cfc322c32f059b0dcc59e4211813605ec05980af0156013c12c8ffb0c8e009c0e88ac1166601b4111820d098a131c1b38b3e80c30f8c42f806b032205ec027806f0142177436385c700c20b345a7901904210b361f1885f02f6013c03780a100c20b342f1869f0cfa177436385c70ba201ac0c8809b01563df47db8ffd08ea2eec12a8ffb04b6191456b4ffd90be01ac0c8817b0166029c05785650aba120c24984971ffa2ee45df836b082a150426e4ffd81363fec32381750fe6057480c8ac69f6f2e745c784751ff605d4564815d0fe53df61f1885f02f6013c03780a100c20b342f1869f0cfa177c364865300d606742b2855d0b3a0d742728f7d14de2e4c5ce847506560e6c4b08485146212dc17482e7088e110477c4f7d87c605ec027806f0142178435c86110bba1b1c2e880ab098e2e5c12c82551ff6191c0e8825b042a088c3228ac6972f2eec23a8a30859b02cc0558387074a009c1978259176a0dcc7dc406187c6217c0bd804f00de02842f1869f0c6a178435c86110bba1b1c2e8806b0322067405980ab0aca15741668f1d07420e9427283a71ffa0cbc1fd8f51204a2e5c0308ad502ba3eda5cbc06f172e2b24018815d01050186037804f098e3df403083731f122b42812cb59200f0dcc5aa4ffd80d606740c883e302f6013c03780a10bc61a7c31a82cd1e3a3ff45b0837716b13ff62ec806b032212b405580b3033a0f8c0bd804f00de02842f1869f0c6a0b3478e85dd0d8e17447fe82eb061e25c44b481a9092e3edc2638ba09ffb2f6418dc37717a50b360bd8613059a40945ea42cd8b3a0bac187896112ea0c6c23a847309fa2e7453982c7859a0b1c77c46138c262d4a7e2c4ff12b9217e0358191033a176404d80bf017203045988b5316ce2db45618b611ff63d445a8861396b60bac27f847512b901ae2ec806b013605ec055804f160a2c44594806f0c263f148038b1304b2009c0ed8b0d0446217c5978279204e083405c8ffca04f02cc05784c5098e0d9c590485f80d6026c58285d9165202ac05990071626096401383a5164611d458881db161a088c12a8fc50c2601bc0bd804f0a46147c2629029041a09dc58c82470a720a045848b27095a125c42f420d841a0852803c06b200e409c5975029818214e459350279ff22cb2803c06b0bb22ca404d8b05200e2c8c812c475204713fc51a4633844a08522ecc06b033e2c442ec821300d6067c58885d9165a3fe404d8b0503422c641118b0d0c8e2c4c175861300de09dc0ca8b09017e05ec02790230c6625c2811cb2f0aca1574127896f0c3213943648f1d0bbe2c8c1ee80a09ff302cc7fc46338aca157459784e509fe3c7459145d980d6067c0d08b19032a2c2418e806b033e2c44309809b160a01bc0d08b1904ee065458480bf02f602cc02785d9042a13142918b2f098e2c8478e8b2307ba02842ee85df0d8e1b242e8861920462c4c17584ff049d184e05581d103ae096458945d9833e01ac04d8b051622068458c827702f6184c33f86110d7218cc2ec902316260bac18750238136067c582806f032a2c2405f80ab04aa3fec12d8645157d40861ee83e10719407e27f8bb0a02309645a846cf832a06845a9406b858201aa358c6cf0d62154a801c1d705d63ebe12d82489f53150414c4aef86162582035c06b169e091c801406b813605ec05980ab009e069405f901103420b0459a806b174e3ebc188901d175a2bbc13e8fa9171e09647fd8647004e2b240ba8b71074a05741138b9d08ea1e627d4c06b04ea02842ee85e10d8e1ae42fe85ed1f512bbe7d7817b015609545c782750bce05640ad815d15de2bac564501d8166147c29b8baaa037096c5755019809e088c80ac02f00c9404616090029f6b037c037900b029117ae0d281170136068c80a8bd90bd62f3c1bf8bdd0942121a2f5c09b1676037c03781a5022e068c05f817b0166029c0279011023217ac36385d10bfa40640d6849308220e9c1df8fb51599406605380ab02b6))) (q (q (ReplayFast.packedGroup 6 0x3d8c0278143027e2c340d2819103263ff458c8bb117ca112413a8a0509fe3d72586c39b03423ffc1cd8241033a01847fa8aed15f709d457acb13178a2bc62248a0895db0e6c0ce806102b20004808809b1fea3d8c0bd804f014217742f086c70d72171c2f688d102ba29d459e844915be3e5c5c388bf844e22fa53ac04f157e3e5c7e38b0c91a305ec0278ffd1612191622481188737056400090111ffe026c0308ff51ec605ec0278bb117ca2d4c13a815b02ba02845798acd0bbe3e5c57586c916ea096c2d7861911a100068088fff013601847fa8f6302f602bc027844b0142177c2f186c90d3e17cc30c867d073611140008191032a2bb453a8af10292191400280dd01be0924573825b07663d84586825f157d2bc60308ff505d63ef2576c96105d62c4c5e28449090929d60ac809b00c23fd47b1901102f6013c7ff844b01421114000819503220e6c2ef86c90c3217cc05781430c8a29d457683b315e22bd42d6c25b0b592bd605980a70156169c0468093002a011c1d283c495e340ac8078abe95db01f40b0902b201e2b9a2d6c09b00c23fd47b18249049a07545c684ff0b592b46117854294eb1114000839b06f20ddc0958c228c8b2c4c8078bc4888b3ffc04d80b30156408432283a480031114000839b013601847fa8f63202205ec0278fff089602842ef86c90be60bac0a480df06f20ddc6118b270242037457d4567874e0e82000c09b00c23fd47b1901102f6013c7ff844b0142177c36486190be6029c05581590002159c57485f705d60dcc0a7800501ba092457a825b008e02322fbcb5102b62bc22b3c00102b20e6c04d80611fea3d8c808817b009e3ffc22580a10bbe1b2430c85f3014e02ac22282eb0bee053c2b3800515a2092412d808d06ee2b6a222c39b00c20ad67fa8fbc8003056404d80611fea3d8c808817b009e3ffc22580a10bbe1b2430c81430bee159c15a8001005e2bb45b98ac72036092215ac39b056a124c256819f088a40c40a0809b00c23fd47b1901102f6013c7ff844b0142178435c85ed02b640bc573841f14e911161cd82b5095a067c24980611fea026c7b18fff089640440bd804f0142177c36486190286178435c85f70ace05040ac85ed200e40b42228a7520630ddc5b04a758736026c0308ff51ec640440bd804f1ffe112c05085dd0d8e17f42ce815f03660ddc31c8c2d177e29d427e82c8856b121c15a502f82b62cf4573502d813601847fa8f6302f62cf4803cb13157e2c345758faf83aa3eba59ec04f0231159e0ae8b511696075412f8248856b3ffc808809b00c23fd47b1817b009e112c050839b028617dc0a081590bbe1b2430c85af061202cc05780ab0aae169c2b381a3167a056c0ae902d01c62b440909007056a10cc1a683a500520f240e88aeb0016096c195824917750ad607185570ad20ad408a502d95f62bf4809c49712d1401e05980a701560e840478ad708ea2b7a568c04b00860dcc5684b3d80c23fd47ff8309016602ac5b68b5116ce0dcc3098b55065e0e922fbc061015e0ece0ec85f68737026c0308ff51ec640440bd804f1ffe112c05085e30d3e19f42ef86c90ca617cc2ee86c70bfa16741d99021205a2f2c5388bbb06562cf45a8900720262ed45e28475073625840a5848509f60ba417380e1088e3be2809c0611fea05640ad8af10086404c58e502d9ffe0ecc810809b00c23fd47b1901102f6013c22580a10bbe1b2430c82eb205e092412d902ca05f3ffc04d80611fea3d8c808817b009e112c05085dd0d8e171c05781d1202a085a816cfff013601847fa8f63202205ec027844b0142177436385c706ba029c05785650aba405414a821b0a82136a80ac04f043e08a41179015171540ae5948afd15be037c0b08148a05325844ab847508922c8a810c0611fea026c80ec5971f862d2280bc4ff0735404e05380ab202d2ed604d80611fea2ce40bd8bb4a00f01847fa8b5101362ce40bd8acb02ea05743f98bc5176b067c5898fb5061606aa3f9c4750fe52cf60bd8191032a2c4c5e2844908ea1212225c27320250ece0308ff5016602ac1c383a107663d441d3844b163b0dcc5da444ba022026c0308ff51ec6013c139844b06e62cf456882eb00562c747c4819116a92c768078b1c8897401c0ca844aa00f401c1399011013601847fa8f63009e40840cf8b4517ee407456f502184e6404404d80611fea3d8c02782bf163a2afc582901d80623e22808cfff06ba01847fa809b02f60f841ef83d31eda2d245e58241187630b47a88be5032a067c57282eb16da2cbc0ae8fb49fff02cc28f853900c23ffc1bb8c2a9ffb1b3c5ef819316cd3ede27f897489b309cc17580070012053c1c9824e859f0f74167444b816602ac26c42cfa0420f8c7db42c9859e0b2477c444381be11d427d814f090a0ba422584431df13ede1f081951ee13e0e78e8c189ebb05ec7fe80a10bc21ae43218f5c91a301847fa8bb101363d8c05980ab009e00bc0ea800b04960c9427f88d09edb3e0c60983d9183d3d265ef819f163117662ee80a080d73d445ea40619e9201ac03085d9071b3fe461c406b9f6e02cc0308523098a01ac0c8809b02f602ac0279029071a2cc405f8f6d2022096401381d1074a08340398b40a0233d8c59c81d704193db61ed83df1ed90e368148fb70166018429184c50a3e) (ReplayFast.packedGroup 6 0x14541888285146d22fe31f806100020c3404f809b1fea3d8c0bd804f0142177c36485f30ca62bcc0ce8241117e052c00380df16422c4c78e9017164522fe59e8f1d161a026c0308ff51ec605ec02780a10bbe1b24329809f117e2d6c5ba9016917f3c740ac809b00c23fd47b1817b009e02842ef86c90ca6177436385c7013e057453a8b75202e2b5c7cb88bf16fd2dd605980af07112cf60ac8001013601847fa8f6302f62d64590815d15aa3e5c45f8b7c961b056404d80611fea3d8c0bd8b51162605745658f97117e2dca579c5e30d3e19f42ef86c90ca618642f98f6302f602cc05381a315e605340a5800715f60bac5e98be51e3a405c5ea4afb8bc61a7c33e85df0d92194c7dc8b51178a0e541d384830926125c2088bbe95e705ec05380ab02b209341648af917a62d4c78e815b02ba2f545798acd09fe010c1cc83a7011d2be6175896085932db45f286b305d6096c0a78005049109365a885f7178a120c0d48fdb1331027e000809b00c23fd47b1817b0166013c04f81910326065422285b307360c3417580a10bbe178c364869f0be618d431f824d1e3a0e442d682c901be0522164c2eb0b3a186c60c8a7308e625d418784fd06020b2230dc2eb1f6d16b6594847516450e4661d84751e8d093615f8b20813f0004030817b016616b40d0819f013e16cc1c8861b02be3c740b68fd705d62be47da824c95f32cbc1ee8b2282bf067c0d08001013601847fa8f6302f62d64805815e8c373fd45dc816d14ed16ce2d9827304ea2f4c0b68be48b673fd45d88bb902da112a1c8c09f0b5a067c0d08001013601847fa8f6302f602cc02780a10bbe1b242f9861902be3c740b682cf0722052400280df049e3d9459743918b5a027c16785dd0d8e17f40d0817b05d640245a942cf8bba1b1c2fe81a100c23fd45d88bb516a1057e5908bb917a6037c7f7409f82be18fc04f824d859e2db204fc0611fea000453b809f0282050c0ac809b1ec602cc05380af009e056c0ae824d07ae0f747d28af915ae30047cb8aeb16fe096c01781d50492186c35c85b300160e261928364849b057404f814102863d1c3598ae507a20e441c4825b04d230b44a4824d171a3d7c30d8ae78d7216ca53bcfb907ba2f2a0afc5ad034201847fa863f02be1b3e2258fbc82bf16b40d0819f0c7e050c0ac8001013601847fa8f6302f6029c055804f014217742ef85e10d8e1b2435c85fd0be6186432985ed11a225a478e815f16da1b3c5ad84d909fe0e5c12683a700fe096c0498ac282bf05040a18159033e0684000809b00c23fd47b1817b0b3a057c0ad815d15ce2cf420f8487092606cc53b8afb09fa13fc5ea8a7305912bee31c85ea94ef167453b8be51e8e18e428082c895cf2b9c55f8f97200d25a60ac8b5902b6057457b8ad51f2e2bac7d78b7c91a301847fa85e7a01a2c4a2d6c001013601847fa8f6302f6013c1cd830d11a2068c31f824104ea02842ee86c70bfa16b42f38b0316cd179e2d680611fea00041cd809b11a2068c31f824104ea0c347b1817b08ea25a478e8b5b0bce2c8a4b4c001013601847fa8f6302f62d642f38b208b5b026c0308ff51ec60004186817b009e0e6c46881a30c7e090413a80a10bbe1b2430c8159028616b457d8c0a8b5b050c0ac809b00c23fd47b18001061a05ec027839b11a2068c31f824104ea02842f086b90bda177c364861908ea25a478e8b5b02b6057457c8ad71f2e16b4575496988ea05040a1817b01662d645908c01167a05747d2847d07f612b44b448d180c200041868ff50736026c7b1817b009e067422282eb04e6028446885df0d9217cc30c8149000a092412d809b00c23fd47b1817b009e02842f1869f0c6a177436385c7014e0c3c18c901505210c360598afd1ef2302c1868f8295fb147c0b6853918160f5460248d182b201847fa800107360674222827305d6026c7b1817b009e02842ef85e30d921a7c30c86350c7e23446058c3b15f72d9c78e815b02ba306457e8adf09fe2bac12d824c91a3111413982eb08ea3d1c187831d16b23c74309463f80020184059863e888b2f4c5ef8f1d08ea2f521cdcfb908ea2f12000c001088904fe27f8bd480032bec09f896115f604fc5ba800102f60e6c46881a10d9e3ed458c48d195f62dd48088fff013601847fa8f6302f6013c4688f7501412bb606f8b1291a30e6c57d88d101be3d721cdcafb16ea3ffc0a0839b03423dd45764afb96ea00047ff80611fea06940c98ffd17622f945868b1908922f5427f8475140904fe09f8b75000240447ff809b00c23fd47b1817b009e401480d80a11f8e068c57d8240a0372dd4000809b00c23fd47b1817b0166029c2ee85df0d8e1b242fe85f30296037c58c8b0903422ca40d68493092e2c9c20a85411659401609f8b75000240447ff809b00c23fd47b1817b009e051c46880a11eea3f1e0d08fbd976209d45f24f7580c23fd404d80b30156068c1208275178a11d45dd83a5065e2c72468c00102f6177436385fd11a2402436748d18bc21ae42f685dd0d8e17f45ba8001013605ec0d188d116072c0c0d54f5d96ea02cc0558b2908ea2c8c80283a496eb00048088fff013601847fa8f6302f6013c08b819d1e922ec45f282750142177c3648653161a3dd45ea4b0d800202cc05583a506e60cbc5e7413f80023ffc04d80611fea)) (q (ReplayFast.packedGroup 6 0x144c26d897088e7307c2b2855d08e50c3604d8475183e3de40c3806f0d3a0c34476469d81723fec56b447389ca3e844b842c788ea3054060809b183e11cc7bc818700de0004027869d11da2eec13a80a10bbe178c364869f0c3218d4163805b0c7e0bac3a280b501a613f660a84ad20262d6a163c0010c7e2e740eb827514e6061c037859d05d60924127830f05fe13f416348ed809e01e47ee8259173a006401381d103b609e45bf8223041a13141b38fa08d3b11d460a80c10136307c7bc818700de000402780b101520fe41ae830d177609d405085e30d3e18d434e831708891a7623a8c1f04ea061c2d382eb061e0c6434e8a750a8608bc4764a75983a08bc14c469d88ea187615e8b9c861b02b404d8475183e3de40c3806f009e3f7412c8b9d03b609e45bf80a1044600bc34e409b9292026c612830d0a46026c1bb8c0b099e30e2309c28701690c3604d8c2507ea0ddc605414786ee2f6204dc9490002169c309809b00f60c3204dc6130a3e026c0a3847500022f5460a8313048e18742568b5b117f125c39a461d9e8a3c82309c14708ea0fc445f4147929200042d3814700f60fc4186c3a1074a006c3094147861a11d42d68c15028e0ddc600816d05962e72186c94900b200042d3861d0619234619780c907990c3623a8c15061a148c1bb8c01099e3072186c475028f30541fa83771801026e0a2814701360004186409b91a20fac000851f0136103603d83a1074a1034502c01b016923462d3809b00f60fc41d083a5065e0f3400d88d08137026c23a88be861b0c344b4c31717bd0c3603782eb178a01e47ee830d04b22e9c60c81d103b609dc5c38223005e25a44a48c2492d3013c06083d1041a028426285df0a461b241fa85af1f76302a4a4c3eb1fa5234600082c8917f000431fc31717a9187603d83f107420e94309c32f07670f34164c0c90169026e23a814500de0bac04d839b00f23f7412c81d103b60c3460082c907ce3f4a186c07904b2009c1f883a48593013c6008c15173a2dfc1fa80c107aa09dc1118523098a083204dc2eb013504fe03d80b481370d7404d83fb07d6027c164851e813f0fac2b2855d00f23f7428f85230a6a138204dc4750b4e018403d83f107420e94013832f079a01f41bb8259059d01861bb8c14800302cc04d8001017203040308ac116863d447e9902080c3000406080b900c202cc04f8193032a04fc7d2830d02be0ecc3098bdf183230ec1758fc48c270c344b083b30166018400080c1027e057c18680b91f4a027c0c9819105d62c645f28bd509fe184c7d18bdc8c27027c0c980b3000203041d982eb17b2029c25384150a822f8a1d9c0b300c204fc7fa80af17720dac26a8bc8861b000405c80c1016604fc7d2809f032a064c0c880611fea11141cd830d05d60ecc60c8613182e10f44ab4613827e027c0598001017203047d283b3182a029c25384150bd7150460e43b3827e027c0ca80b300c20004060815f07223fd41cd8193088a0bac27f81bb0c7224fa0afc51f02da14e4602413f813e06540c981910002030405c80611fea3ffc0af8af515f22f7c58c8be517b22b342248f51027e28120afc09f032a06440c98001018202e40308ff5059e0c3403582eb0bd6057c1d945eba01e2b7c7a88c24876740a460c415f80c23fd400080b90182027c0ca82cf032601ac1758191061a037c7ff809901363d8c195847518762b7c27f815f170e08a47cb81b91fc501ae5ef8bd9159a11d4035430d8b5a2afc7a88b26859f2f145658bbf08ea3d445dd42c98a722efa04fc001018202e405f80611fea2d445618b611ea22d6c04f8b6d09fe0b241848ffd08ea018c430822f16d50b2600080bf01722b0c0608b611ea22d6c0308ff516a2027c5b684ff16a60b24175832912ba2d541c583bf12910b2600080bf01722b0c0608b611ea22d6c0308ff516a2027c5b684ff0132026c7b180af16a6184c1758b67033e2c2406f815f07662d2a0afc04f005e075430e824e813f000405f80b3204a147a000c061013602cc000809f167e3c740b69020813f000404d80611fea3d8c0bd80b3009e027c0af8191032606542d9830d0142177c2f186c90d3e17cc30c86530cfa0b3c0b682c9029617ac57642c9859e3c7431f82c912d2037c0a782eb0ca3408c5ea42c9965e0b245f2463f8b3a29c45d88fb916262f145e580df029e28d417d8442859f2c845dc8bd30593037c175814e82bf027c000809b00c23fd47b1817b0166013c32881a1033e16cc31f82c902be3c7416785eb0be61b242ef88d1014117ae0a5814d01be0bac58c42cf8166018400081a10b66026c7fa8f6302f6013c53b82cf01410b2631f86510342027c00080b3117e0b242f58f1d11a32be47eb45eb98262d647b683d702ba3e92164c159117e18fc0598061000219440d085b3033e027c04d8ff51ec605ec053804f0142177c36485f30c32194c16488d11e3a25a406f814f05d617ac5a9496996322c8c26c901691a32f4c1758968917f19440d0819f11a1194604f8001013601847fa8f6302f602cc31f88bf0b660674120827516a22c4c7b78651029617cc36485ff160519460308ff5117e18fc05980010b66090413a8b511f720c3404f809b1ec6029c055804f02b217dc0ae8acb1f2e010c5758b73011e00bc11383a700ca171c36386510732) (ReplayFast.packedGroup 6 0x2b403783a707520eac5f48ad51ff6011c5dc900301212dae7e58b8e96ab159c5a5c4e5167b131c5184b1d959a3fec5d84b0d962204945d245f78162046c0c280ad00de008c06c80e304b2053c0a582eb0bed01ae0508f6702310186035800100c21242581c17d062e2d4a56bcf03048e2f6232ac07b074917ae000849080c30004030806b07e617ac18b8bd28bd70004030806b07d20ddc2f5406180d6000403080bf0182195456b8f031f1a2d6256bc47b1f352b0e1f483f3180919560358061017e02e40608ac300ea2bcc17580b700022b5c2468b0916063d441d08b610772128c32a4b0980b602d256bc06b07de2b5a561cadb1e062b0a581c35d0aca157435084e507163c0c5ad8b6d169e13fc189438b982a30b427f838a95e72bb47818b511ff62b0a576cadb1ff62efa575cbcb1ff62b92350c5650aba1a8256bc061018202e403583e907ee0ad460a8adb1ff62efc17584ff07160304031882b15a308bc615438b86ba15942ae838b17412b1e250865586f20dcc5fa406180d6000403083ef076701ec1d2832f00360e842d3839b076505062b2855d0a3e148c7c6865480c30504035800100c22b1c30d8f8d18012b1e030806b000218d42484a7782da147c29b8c0e940b147c29c89698a6e30aa31ac3f307ee304a030c14100d6000431a861b00c2123442fc37906ee305c2508c1480c3050431a861b00d60fa403046a18a3e148c32ac53709c118d603583770a2f000424882b587d20fdc616414180d605041f7807b074a009c12c83ef070e0ad47dc414180d6000428b865500d600040a08ff510be0b1e7fa86a0856b0004246837906ee0b1a0a0c63504f60614035896900f201bc02780a100d600043238ffb04aa096412d81d102823e3460085df0d9216bc2ee86c70ba201bc0278b7d15aa00bc15a414180de013c05085df0d9216bc2ee86c70ba228140178a75173a2b24195814094eb013c2638223041928162ef86c90b5e177436385d100de013c5bf8ac7065600ac0a0c141010125a600086a110bf3e345dc46a180020ddc5df869d87d2124231ac06b0a2e18d232acf8d1ed918d600086351f1a304a31ac00106f20ddc61a8c2d07d2128424645e58bba1b1c2e38bcb00f23f745d690190ba5145e000809a813f145c6008bb907a2027c602451786ba0f641e98bbb013e3052163cbbf09422f0a04dc3f7092101ae035809b049f3c74605837306ee2fdc1ce8c248137026c0358c3b1832093c05f80b916ce2b7c1238bdf1ff60b1a206cba7187615942ae8c0b07171394189c4c712dd093e0358c19000225a404d806b1876093c7fa82c78c362f12127c09b00d630ec1ee806f030a013c13d80a10bbe1b2430c8ba7058e2f1427f82eb03ae093a163c06b013630ec1ee806f030a013c13d82c701410c3e27d8ef8858f01e42ef86c90b5e177436385d100d601bc0278ffb04aa096456f825b03a200ac15ac63f01020e2c0a0c141001501ae04d8001058e0ad4206830f00d6026c7bc82b5058e103418783130acd0c3e0c3806f05d63c7418785170182000403d805b016e02d41f284c5185608bc10c882d03b2089c5c145178aca15744b884db045e018c416430f84e608f47bc804f0142179433f86a10bc61a7c31a805b1e3a00042d3839b0caa25d418783190a2e1314289821b15a225e228bc05b0aca15742d3851712e2149426d869d045e032479f826f05251956000839b1e3a304c1bb8c2c881b0b1c000840d0caa01ae05f80b9018201ac1cd824716c1195604d8f79056a10342b382c706273c74000839b0caa0c4c1bb8bd3048e2d642569012862701bc0c38275009e02840a185dd0d8e17f4000837717a60c4c123849716b10e6e03d839a8cab00042f5c31717b10c4e5e98313048e0c640d88b58881b026c16382b505d617ac4ba855d1e3a159427289710a2625e43a0807b0002169c32a83a1074a02d420688d08cab157478e856509ca25c41f28655098e3e7232ac2bd173517ae15e8bac87370f9406b82cf940a0e9215ac001056a0b3c7fa831717610b3e1cd809b056a159c163807b027a0004167825504b2009c0ed83a507ca17ac108827906262dc45d0827d1ff6091c56484ad02ea2d3c113885e8bd701ec12c802707460e9c1d283e504aa096c78e8f79030e01bc02780a10bba1b1c2e885ea8acf09045f2439b856a2ec4186c001062d0ad616382cf061a3fd41cd82b5073a2c72167c07b000202dc05c80c1059e096400c80b507ca3fec56d430d81360c2410882c71e3a01ec7bc818700de013c05085dd0d8e1744186856704aa096412d8027074a0e8c1f283a70bd73fec2f5863f805602122f5cadb06ee2b522b3c09b1ef201bc0c383090422013c05085dd0d8e17442ae82c71e3a1594272807b07362e3c263897102860ddc5df82cf07ca00ac2b38082861b01ec0378bcb04aa096412d802703b60e8c5c683a70caa00bc0428ae4858f0b1c23a8001061a17ac31f8a7397760bac3a2874101ae02d22f5c09b08ea307c1868bbb04ea0b1c7bc818700de013c2b2855d01520f9c53980a1017e02e45ad8ad7048e2f54175897508e617ac4bc851312e2136c1178295105a09a41138b7e94e7026c23a830d17760b1c000863f0bc61a7c31a8c1f04ea061c175830f06320f9c23980a9183e17ac34ec9750aca157414c8979045e)))) (q (q (ReplayFast.packedGroup 6 0x111e5df830f81ae1362174c2e715f22f641f38bd2858f0b1c61683e718250b9e5df83e717710b1e1f583f51809093e186844300063fd4030806f0002013c1748a050d9e02842ef86c90ca60c3c173824f091a0ecc163885f1586145a173c06f009e000c7fa844305d2281436782e685d3110c0018ff500de013c17484410d9e02842ef86c90ca6110c22080031fea01840378ac7049e0fa41f782b515863052220c3f707d63092174c44300063fd4030806f0002013c24186cf0142177c364865305d20c3e5d88bd90ace0e6c5618bd485d301bc02782e78142018457c85e30d3e19f422180031fea0184000859d0bca2efc53884850736258451a844708822eec17482e7061d120e1f58bd915f22efa221c0010886120c0c28b03048e12440c3448380020c5c2414a77892e1da2241c443000600041bb848314ee2b545ef8f8d17a52b567fa8061000212442d9cc0b178a30ec78e82eb1f8a3062241c06f009e110c00183770b6602847fa806115ca120c56a4ae5888629dc001424f80c201bc61d8bc5049e2b0c60c44838886000c02d806100022b942f1869f0cfa000c7fa806112c2120c175849716a11d2e1d5874a95cb034c26c444380020c5c2214ac38656405a221c377088606140c383f317a5110e1bb80031fea2b0c030844315ab2ec45e985671e3a1942221c0031fea2b0c367806f009e02842f1869f0cfa177c36485f306ee0184586844315f21fce5e283f31771110e7fa806f0b3a258451a848305d60b9c24b84951f7229c42218b510fe62f0a563cff5058e2f12561c0031fea01841fa837717a62be45dc4187830a061c5ef47f3824a2c4a2f5c3fb034a125c2568a28829b2d4c1398b508007000418b8003029a2f6406b8061000217ac7e985670fe62f4c02e8f1d12d32f54476c0b500f2407c3b647f38ace2b8c5c945eb800605345ec8b9300c215942ae83e707d62d545e9414d80060184000814d079e17ac0a087f3073b3e341e78001091a3db4602839d09422fa41bf8c088fe70f3c000848d06ba0f847b68c2d073a2b1a2f5c3cf0bd63de461d83e107ba3e0c16445eb879e1a8428f8f1d0a7230941ed8c14829b053400185eb00c215942ae83e907e60fdc15a8ac316962e820a6c00300c200044b4814d1742035c3b784d98ee202d20a6c18500de013c0018969140a0844050806115aa0d740a68af91e3a0d7402e818500de00043f984d911da3ee23f9cc25178a035c30844d980ba01840008771016a04f406b80c901a62bb45b0817502ba1fca0a6c18500de013c05085df0d92194c30c85f300c230b42f28f4701ae0bac0eb84d9072a1cc40a68249074e01fc0ac825b01262b9256ac061000215942ae84e505922cf456a4969830a000c030806f009e25a410880a10bba1b1c2e38b7516fa0f9c5d0896105d62efc323901917052dd60c2806f009e02842f1869f0cfa01842b2855d06ba13945ba8ba7090a0d7c5184b7580c22cf40c2806f009e028456ac06115f217924b4c185000601840378001009e0fc41f583f5182a30945d08c0504ee02842ef85e10d921ae42f9864300123dec5938379171a308a004c4c512d2146a001c0030012000456a849095c715942ae835d16952b561f9831a8c671b2432940038012000400183cf07a60f5c1e881411e8d000e004800100061242308c07901690e6603d83a087130bac398400380120fcc1fb821100060ddc5cd400380de061402780a10bbe1b2432986190bba1b1c2e883ef07e602b403083770c6a30045ba8399072a13fc0018ad480130184037804f06ee1844537800917be2f4c0c3805d1e3a2f5457182110ace02842ef86c90ca60e243194ae38a3e14dc5f14a6f87aa0f447b84009830a18441bb806100de00040278009042202842f1869f0cfa0b2402e82bd174e1dc42418497169e034c05a42c98aca157460984e51462258451a876f0a260bac51b86131771002600086a10a3e148c02e8f1d0a6e1314309800917560614030806f0002013c13b80a10bbe1b243298c1d17920e541d582eb15c61cc4164400980122eaa309c0790c260952004c009030a01bc0278277014208342ef82230d9230745c585f30c3213643238bc88c230ddc030806f009e02b41e7861117be2f4c0c38f1d07ea2f541088567014217742ef86c70d9217443298633000629bc8118bb094df3fec12a8acd04b60eac0424633a02e0e545d883ab1ff62b32308c3cf06ee0184037804f030a2dfc10880a10bbe178c364869f0ca619f45be8f1d0c222be41fd85a70c66120c1fe839513863ee47fd83c88c6730645e283951ff60eac56f461186ee013c0308b7f079e01bc0c2821101422df42ef86c90be6178c34f867d1e3a29bc2f086b90c2202c4192800906d213143194b8d824a17da586c5df0d9218642f9818500de3d1c2f284d9171929be0c283cf00de16745378ba7173a2eb44b08a3509060b9c24b849508862c345a74b8d8bbe1b2432985f3030a0f3c05480ad00c201bc7a385e5072a0bac1d383a9075605345ff8ae502b2011c0474b7d815a01842b2855d1736304c2728961146a28c41758513177228dc323825505022df4111886296ff06141e780ad00de0fc41fa8c01173609dc05085dd0bbe1b1c36485d10be618643298b75072a000c26c8ad597723fec12a8ad504b602125bac2770152) (q (ReplayFast.packedGroup 6 0x4549812312922efc0008a93019e2ce45dd805900c62d44061816b013602d42568bc508ea29da031c06304e609c45c9406380c62ec20b5c3f51efe0fdc1e78f63014205ac191818d1f9e2cea0c6c3f70002063413f8a99050f08e45f1427f82be1874106c475057a2e9a0c6c3cf07ea3dfc05085df0d9218642f983f701520a64148853704b606341758be2831b092400281d7029e2e7423a8ba682d7177c36485f317622eec59c8bc5028f11d42fb40b787de05aa004c3f70d410006186800080070a1c59740018006165c0008009031a2cec2b3807702ae009405b84ff17aa3c741d28bd307ca051a05bc0b7031b002400085a7031a08347fa816b05920a341fd807b07420e944688b08841b06340018001056a083403d8f1d074a2cfc0128156841b0ad40048211031a00040b580030b2e00040278b3f16922cd45a0828d00ba01cc1ee80790c8e3fec12a86131f1a2ccc56080b500c2074c11180b904fe08342898876856b06340018001056a01ec1d28025065e3ce416642b580120634000837702d615742b2835d09ca000c0008b4316922cd414680d7098e01e43c180b4851b000c80e418d8006165c000818d056a3fd414682c705ce13fc1e88c0107ce3052146c0b100123fd416480ad0002055c011821d0aca15741ae828c8593000c2cb800116862d241cd8fc2856b000c0c682b5015a002400082c907661ebc0ab802304b20e741e8cf1d073630121d9cb4307ce2cfa15ac0ad0006165c00083e9056a0fbc5a18c1502ae13fc0118259177d0b262ae80090aca0d74272818d00060004164839b185a2d0c5d08c25098e1ebc593844914310b26001806100120844056800105921ebc0ab802304b20e72164c3cf015a000c2cb8b49166a2d047e180730c8e3fec12c8b331582074405c8a74831b02c40568009000600042b2855d06ee063403083b31fea112c1648157004608741e88f1d05190f467fa800307f6165c1fc84d5179230fc27f8c1c8767000c1bb818d00c2002410883b2831b02b40018597000218d47c683ef031a13fc60043b3815a000416487af02ae008c12c839d1e3a2e6c1658b20873b000c2cb8017063613fc1c9c24f17390c6e59782cb17590b2606083cf015a000c2cb804f167e2d2478e8fc31682191c7fd825500e62ccc560825b014200bc1d587f901090a3626d822f042d0a1e27f8b12849f0b2c59140d99796131c5c74017971e0b2c5894009800600044a480171292000c00080d9059203640048949000605041bb824f0a3e000c000805b02da2c247908b3f01a60a341438152849f036428f800900021a8402e8f2102bd05062d3807700ea01ec56083c90e962d0206cc0091292000c06c8377168611043d78af1164d036600183f700c20fd41e780b1015a252406c804f031a2cfc03882730f5e028459085dd0d8e171c12782cb1735018e13b8b8e8013252400180010012005e59d8bd900ee1c440ab801701ca05041fa831a8013252406c80030002002403182c9968605ae03b871102ae005c0728141859202d2031c94901b20024001800106ee018c0b68b3f00ee1c440ab8b0901ca0b22031c94901b2002400185970b4e1a8478e806300ee01d45a083c9071e1d3a031c94901b200243508f1d00ba0ddc28f853700c609cc03880030002013c0a080b500c229bc06980a10bba1b1c32e8c1d0a6e14944a480d90a22000c2cb838f1e1a30e424b8f5481b3000c00080bf017203045b08adb02d62d0a004c00307ee01841fa83cf016202b4031827300e22524000804f014217742f086c70d72171c2f68009049e0ddc5a184410f5e055c06c8b26849f000c000804f167e055c01180e515ee00b4306806481b30364322400980c601c4139800307ee01841e7804f0142177c36485af07ea0fc40568949049e0ddc0048c14849f01c400185970002013c59f8b9b1802055c0eb839301b20394005802d15ed018e4a480030002018c7fa8bbf167201dc388815701ca093c58482c981923cd2127c003167201dc1fa8377031902de001800116762ec403b8f7680c7000403186a10a46147c02e84cf0c262f22031c24f000602b41f883f707ea02dc0c6806300c209dc004424f81720304576400980e60f3c001804f0142178435c864306ee2d0c22080090f5e3dec593418d8006000459f8f77177102de0018001166a3ddc5c74063800600045a08f77177501860c4818d16521ebc5a24003861a02dc030800301720304031824f05922b342b38f510ca10c3e5c985670aca15742728bd3098e28ba164c06115f202de0008061000602e406080bf15e62c7405b805b1fea2d4422382e915ea2f140928a0908762f0a05bc00301722dac0318aeb0002018405b830f15c60b2402e84d8861f018400180b90182018c12785650aba0f9c2728b3d16f9093e5ec8af915d9018e4a48003018202e40308bd915da0bac127806315a22092031c0630005093e5ec82bd1741057e577899880070184000800300b63fd412783cf07a20f4c0af839d0ace0f7418783b2873b3de40308001073a16ca1e9c3d1079e0d741ec83b307363f4c7b643b3876630521e8c3cf07a60f5c1e88f4702da0ecc600424f8002110c12781851606091c56b8186849f000418b824f0886000c7fa805b00c20004174815f09062be4223448397b2159c06b839b12d1) (ReplayFast.packedGroup 6 0x18c0ca809b0282005c175831b09fe18e4191893e82bf09241c584dd1dfd05060038ff9183a001c7fc8141056a0b2c5964141800e05040c884750646057a0a0c19f0719002625680011f822ab45548a87092e2562001c00700062f54004814082930b045c94009972602cc350856717a6131c2ae856509ca045c0c88f4916a611d418784ff17622c747fd815d02ea1fba001c00700062e7412780b30d42307c7d0855d0aca13940c8847314620bac0a18bbb10063fec0ba40038012001c05986a10aba15942728f7f00de02ac04d8063032a000c11e864704aa096412d81d102922e6c5888b4f16d62dc419580df02ba00d405d800b062602020a4c00105962a0c1268b2c800715742b284e5049209340018baa80c7026c00381a300c606ec0af409b800e06440cf8323041a057a004c55d000e02cc350856509ca00245ce8c1f1f42093c60a8191033e2d6c2568c19092e2912004c00701661a842ae856509ca002404d8195029201f47fd831b0006186c5b540038596000c1758b12829315742b284e50b4e0f240ba831b07122e845648b4f075605743f1409b8012001c05986a10292026c7fd82bf0619002600380b30d4208447b68f7f00de06440cf81490136191c191815f08ea2e1c6128b671ff6002456f409b81362f12004c3ab017a00d47c440078002001c03c825900122a141c58b468013001c03c82590002002454c806187162f8a004c06f0012001c03c82590032095412d8ffb0c8e06140308f8d059a0ba413f838b183a0c341658baa8717033c00c8013051906362b2855d03190ba6000809f15490b3606b83e7016909fe0308f8d02460c8c13f409f80022ad41ee8a8f00a60b32030c009000e01e412c8019013e018417383931ff601e412a825b04b215742b284e51efe074411e82e9056a0e262d383c905962c9c55f8b210756131c4e942e980de2cbc6168aeb0ba6304c06f838880c3027c1c9800700f2096400c86471ff6095412d800900de061403080cf013e004c031839080c33db47bf8001154a0b3403082e781ae0fa405a409f800e01e4173825880c315742b284e500022a3c55a8aa11f822cf2004c00700f209640048b3b166a0b9c0a34009800e01841fa83f70b4e3fec4a483c900f2096411e800917aa2f6458e8bdf17a60b9c1d58475163211244de406180f2096400c86130a3d002603780611292001c03c825504b609647fd8647047a3dfc04f82e905ce0e4c00486a101523dfc0378ffb129201e412c81d10032004c12a825b0c8e0c3406f838b08ea0e467ac815e871730946058b8715be0e261958035075602f4042800b06272b9c2ea430d8b4e0f242d68b27157e0eac4e142e980020b3455242e78046006408d42cd80022a3c5548a8b14f609dc01a83ab017a05167fb8084800f15942ae800700c240740c2818717aa2e4c5d885671f1a13fc2728bd3061e131c0a2896e80c30b9c59d82cd00c10b9e0c382cd9f1a0022003c007058e0502164c00115320d7402e844500d200f401d8f8715d21fc2163c2bd056b0afc588400385962c84597800306250a3611c80688493000454782cb15050636034823909b9051e1658b0482833f645c9406388ea16b41658ba6800f001c0a0901d028e048c0038141203a018c0c68f8d06ba051c067805904922f5422288ed0acd09267c6835d203a0bac124861b1ee229cc27e424985d63e341ae80cf00b20e4439880b4831b15742b284e5028e06341248bd4831b0bac239849102930bac7db818d1875018e0a08007028e048c031861d17a9018e2ae81410aca3d8c0038147051a3e3427283e908f6018c0a4824997262f4c2b384c709fe0c3c4b781431de620020a4c2eb02920e2c7cd414985d63dfc30d83cf01522eb45b681d7018602842ef86c90be61864124825b0d66052406e8888851b0a341ae83e7056a2f5460c82eb09f90ad625682b517be186c61d42b588ea0ba457c8b530ace125c27f8a24851b0a345ea82eb08e50a361468bdf18760bac27f840c851b11d457c830f09fe159a126c23902d715042794147800215942ae8a8f15322a9455a82eb09fe25747e08f8d09ca0c4c5504141800e0164000814101a6051c35080b51f1a048c54280011f820e2454c4147828200040a381231509051e1fb8141000205ac0a38123155905ae0008f90828f0504003812308ea000457c8a988283252402c80630002169c0a3859716822a145a18b31019e030c0b586a1016a3e3403a8141095a2d141e4838f092e1d320a3c007028e1a842918f8d099e30e44a48f8d095a0d7402c8001049a3f042228475019e0bac60a8b5b117e02d2126c9491f1a12b402c800112c20bac54c8bd916a6033c24b87690169051e4a4800700c60fdc0b58147049a06345b380c30881093660a80c316b50636175847512c1051e5ec80c316a503660008a8701862aa2003c0011526048c003409b8aca15745dc84e501b22e5a003cbbb01362f2c1ee8b8f00a6000454980cf167201640318f6316a2051c00380a101762b2c03a80b4800f12442f1869f0cfa177c36485f317960f740008a93019e2e3c5e28475049a052c571800715f5051e5a88bbb17960f745c7805300c615942ae81470142030c5df82e707d20f9c06c8bc509ca2e5a0a3c0011526051c5e287f307d23e120a3c5df0d9217cc0a38bb08137))) (q (q (ReplayFast.packedGroup 6 0x193a21ac6ab0d3110ce3558656881b1aac32643f98d561a421c9c6d907250f6636c869687a719fc30543d18d3e18aa1d9c69f0c050e36364838c874b1b2430343a38dae16921d0c6d50b490e7e36985a4873b1adc2a9439b8d6a154a1c9c6af0aa5002e2dd800a872316dc005438d8b5e002a0a6c0bf009e05321c5c5a11fcd0e262bc8f0e86db017477e436b81aa129204ac0750129024603a8090857315f415c421780b6085a1b4c07b073d0d9e03d83a2843b016c10e421980b6086210dc05b0435096603c825884a301e4128425780f2095a1b2c57b0869046e02c811a811f01d4047408d80ea0232049c07501250d662bd8438863715ec21943138af610da15bc57d056d0aee2be82ba861f15e42ca430d8af216620a8c07702a1055603b815485d301741b442c980ba0daa163c05d06c9005e1c38016856b00047d8428781a23c1a13fc05b1dd909560008ab4849f0004556424980022aaa11fc001155108460008aa4841b000455041a380022a720c6c0011525061e0008a8e830b0004543416d80022a0a0abc00114fd054e0008a84829f000454c414d9fe201920a3c0270415027e253841480d301741b6406181aa104a00bc0031f9a000c12380611ff605d400b85ef0b2d005e0018f431e8a0c5c059831100c23d4c142851f015609640098073048e05ec0ce81a10c8e3fec12d8069031a090400b809e80d300040a38a82802f000c18b831100c23d4c0558259002609f41238ffb02ea191c0d0819d00023f041c78017129a01a459a82c1160901a60a1815280c3018451a806102da165a030c003062e06840ce80b306223d147a18157029a00ec0a78061203a147c1458068829f000c18b819d02ae02cc18885650aba053c0018317033a055c0a6803b1e8a3d0c034406188ea0e34030414d80060c5c0a69027203905360018317033a055c05983110aca15740b6814d029f0a2c11c851f029d0536001824702ea05b418b819d02ae02cc1888f43029a13fc7ad851f050a06120a6c14d16a106164b08245118105b60018317034206742d6847505822e9a0abc00115060b04547415388ea0e3c5d38b8704421e5a0a7c4dd0482027e04f8a36829b2e3c565815d0f3208845e48f0716e5051e0008a85150e3f045458a7b01be00d40ae80bb0102052c2e886c70be1005e2d38f050791000e001813d002e053410f823f045a051a0a6c01700b6000c03b814d031e055c0118216829b005c7fa805b000604f42d3832302a6165c79f821704de051c00980c900d1051e00b8ff500022a94549814709fe2ad2030c06117890526012801106ad005e0018017027a05247e4414180ae01a200bc0030f5e0b1a002c03f1e11000e00280031fea40740a08b46800b000c002814f00022a640a6822d00b603342d38ff5002e22e4137414f8006016c002816d1fea06140c3822d029a169c00b826f0076034c0344017845a034c02d82950522053c00b418780022a9430d8ab4830b00140018ff500022a4c09185e6802f08b4069805b0376085c10d801f002e3cec584416d800600140a3822d00b6053c11680d31ed1057e0138358829b08b47a0414780022ac40a0c4d11fe5026e0ec8206800b000c02d80010aca1574002809b153208b40a6809b17aa000c7fa8bb1000a159c27f80011532033c1168b5300b622e40a0409b800a000c02d80010aca157404d8aa5045a051c0a6c185029a150426d821900263c120a3c09b00022a94001800502bd026e0018005028e08b402d816d030a033c116809b0a8205320c2c0cf00d2005477e409b80b615942ae84db013608620b6c003000a051c0afc5a7029a150c067822d00b6086c00b814f8026085a0a6c0cf045a0c8c14c41479fea000455a861b15250016001800507ee147c29b8009028b033c050c22d00c7016c04d821680130004558400580063fd47b1805b0002061c0028a9917aa2ec45a98bdf045a033c1ed84750012159c36784ff0ed60b245e98ac30ca61b242ef80a1017622e4566400997be2d4c4a485eb17b100160018ff5000a2d6c5dd82eb06460c744a1400580063fd4002832300122d9c5e282eb063a018a004c47515f22d4418e8998800b061c0018ff51ec6155c2ae89490012033c0a2814702be0534116832305220a6412d85370b2a053c00280c316a22d9c175847512be24dc1718824829f2d846128bbf08ea0bac18e8936800b02842ef86c90c3217cc61c847517920bac7f48005029d0536139814d178a2efc23a85ea82bf0f3c1ec8afc828f12b402a8bb9181630145ac82eb092e1cca0a2c3f502d900260008a9305d6002204fc5131461018e49b893f08ea018627f8c3a802f13a403440078bc60282001c0070156029c059817b00062cec5a08b3500e6014c13b9027203a2d243238ffb04aa09641ee8b331582096c0098035002e051405d8b310322051a00bc001150a0e9c1d58b431e0a0a042094003800e02ac00080171532000c5d8806104b1000e00b80630ace001c5c98bd5000613fc04f8fd882832f645ea85a7159a0f240ba83ab02ba1f8204fc0011532029c0c8819f050e0b2204dc01300d1018e00b8f7d000d005e30e81410006001c05585650aba026c00b8259004e057c00380ab002e0964013825504b63fec323855d0282000c037817b016602bc2b2809f071613741b34017800e) (ReplayFast.packedGroup 6 0x1a418b86ed0b261c043c386f30a26395a380cdab1cc6396c72e8513087e1d7a379c07705d61a443b38d97087e37c2376c07900ee39546fb82eb1cc113c614284f08cf70a143c644f189e60c3a23cc2f3050a13c4179828508f2007c10b82f3050a1d3433d82db0dfa02b437f851d0a26378c1608e7c8dbf1344353467b803e085c0b280ab00f201dc3c08705042639546fb82eb062e398223cc78b05b61c020b2c2f302ca1c6c13e82d30de5059617982850e760594078810d0e5a1ce441287350e5e1a2433383f90b8211e40f58347098511e603a807904de1434394852e82cb0bcc00f82b70576158c0f581ff042e1bcc0b28efb05b61cfa0b2c2f3050a1cec39c867b0dbe1d3405680a300ea0084007872d104a1cd41ab841508060d1c6c38bef08f20594789467b80ea01dc0e08170875715b478d42f38e8a0eac17987190eda1bb433d80ab0ee2050c18b8713048a1e1a389c07900ee37bc15e8df88dcb01ec03a8021001e2302179c2f30f210eae17983ab0f211b766d282c11c5911e669182c11a910eae23c876687530eac69383a91a450eae1d583ad1b9111e63b484788bb305f42ec467b803e087433d84898b1a0c3a23cc74d015a02ac00f8077091211e42c6821d0dca1b743b881430dd91c366df82c11cbd11e6794846d08f11b766cc82c11be911e63a68479061e19ec05680ab09121b74372c77908fa1dc236ec74d01561b7416082bf062e397a36ec07900ee36646dc82450dc919ee00f821709d6087223cc0ad0156122415080770e2a1b74386871305f6050c20e847d08f2366415f87970cf523061ab83c690bf11bc7944773839a04d2179c71910be1d343b486ed0ee6091415082f90ae201d403c82ef05e61de415f8d2102ba07346ce477390be20943b948bf839a0c8a45cc34b09790e761ce8889888210a242fc7190b0a0be42b885a31e5a1af423385908ed301d403b8768908f1af42c84825815607343fcc317064518861fc86208e531004394476d80ea01dc3fc46e58eda1b923fcc1c702e911de1c784768fe7107421547f19e4610aa335c4730cd51716015806485e7168c03c807705e62cdc2e246a98d520e7a3f7c39f0fc70fe425e47e183de1a3a177c5a305f20bba295c39f0b8214aa3b6c1430ed912fe25a84be8e6301d403b86d98e621b646b981611a651cc63988de68f33001415d479789060bc23b5cdfd1c3a05746a84769838205d23a7c1c106451d3600e80ab0235170e2e1842a8c7b18f4368474b8c9e10a2399c5710b221af43468f2d0a9a12fa398cd6d02c634b236cc15b02ba342a36bc1611a751b56114809a8da7076411482188adf211c1a2883a85df091417741e983ce07a42b740df87ba0cac263836080d7037c03546cf9c3605746fd407380e60f6c24246cb8446074c0fa46c982120aea363c3f505911b062a083e708251ae62e086c2872b11d41ca439789fe0e5a35bcfeb01011ad663984ff18d501ae028806a8d6702a428f46af8152086400981408d570fcc164466987da19a2350c8dd0606225a34fc3050fa919760e6865c8d3317ac25846978f960c0449a4691857e36ca347c4b3097d1a2620d845508551a1e1ec868a8cff041415b467d8ac619d608682b68ce3158c15b40e581ca0542334c33500d1197625884ab0bd60c8a32cc31b0ac23ca21adc1eb1e350d461a8801506b5195e1cf86538b8214ba328c0cb01210d4e1dc832f06a5193e22083a08c9b198c34684bd0aa210a2325c663085119162be85aa8c87071c191463f8d06126a31ec6650855111e22383a28c73044415c4635820e0d92318c6cb053e3eb4179462b82220aea20bc417016a01d40ba45e1835617840404629808e023a311c3991f56195230fc57d0411187629c83eb0a39039e0cb80e702a1186e28683ca841f08d4107429185220a5c29b823a8c33179c14a461381da0542305c0cf0082182a0b4c0e5031e05a40a8460d840a081c15282b686730ce419b856e8c1708e40a0460787ea01a2301c059033a02d22fdc00f028117de1e886088be714dc14a45f18a7e16aa2f7c541082917b6067803b028117ae0d082e68bd3068478845e78a1216aa2f2c0e30235178e0ce80591f7d06b60d680830bc33e7c2ff45df807e05022eec33306ad1766015815d02990bbe2e282ee8bab3ecc0d645d387e60b1a2e8c3af01050e4608c8f17072116ee29d85aa8b6f0cb416345b3804e0d522d7c5790b5516b62428f568b4b032c1df80908b3b0cb41ab433386660cc42b7459981aa10420a3c015028d16560388fe88acf0f6c7bd428d80ba0a32166c05d0599155e036863e8aa709c47ca452380023f0228bc3811e31122e000848a80cb013c03245078b3e141a282c59f0a0911de2d08476898315cc260408580da0212125c0710495052e037814a810301b4040439780e60e5a1b0c05506c1085602982148233014408c439580e60e52041c06d01050ac62bb82b0885f15d4217442d8aea10b2215c57508550bbe2d182ee88f3168423c42f38b460bca178c5a305e110a62ba8428898715cc26144bd8ae612f225fc573097d13f6360867089b31b0432544d18d821a3a252c6b90c51123635c85e8890b1b1c2ec44838c7a18c2239c63d0c45112e31e861e888f18f42fd44458d121a1a221c6890ce91106344866888731a2432c44378d12)) (q (ReplayFast.packedGroup 6 0x5cc0bb80c70121057e009815e9627152c3a549d98b3e2cb2478cb1311e20bfc440498788ce261a47ec8fd1232118448248fd88ce119447e483785a20b4c41b467993b21184233867893b327642328b4093b3276422f89e89683115c507467988b6277231fc67906c90e2e1c5847d0c7d2cfe28f84da966f0e3c59b4ad195a223c259ec8f305fe220a59dc19302e50b8e17188f280ef01dc03a817696730bf418188a4966f0ff476f441988320c6a59ac2d513392cce27084dd16630fd41634b2f89d60c3a596c5a114690e262758388965307cc1818f12964f1b7c2974b2382560c8a33cc5611df513f622684fd0cf12c867608ed306e633b258ec5090b5d2bd61a28af496330b444cf4b1385fa0c0c451499d85a22672588c04301920232586c2d1132d2c1616c88f296070c1418187b095fb041c1894afb9dee164232ec46b0cb92be620d8095868e0252444c8890d252bde20d8a0687430c0c1d04af587fa3b02579c34716ed2bc60e184ac95df0d2c326481d85b6207204ac0950cce10a2171c2e310412b7e56f8692902707c44094aed853a16241c9474b8aea1d2a04ac3f90e250116022809495d7158c1874ae989da0c3a573c4b50b3e1fba572c30711052b8e25a870a8c4318841584adf888210ba1b4c3e506d12b6e56d846114192b6e22a8a488c9f193c2174ad7883618f256ac34b0e712b4616b881e959b241c4c582df14012b2e2cf84b51f312b262c684e4958f16142c84ac388fa3cc2560c5710ae6248231fc6770c7d23ae16c88ea91d30b644744abf85b2239a55ac1b701691a7e17b869e956311043494aad81aa1052223c3f10a3d059e2238166955712cc3f74aa988062582552c58d09b52a8602683568c6315dc31847f18fe204e254ec28301692a6628989f695270d7c2644a8f81e61a22545c3471e3d2a1e16384e4950b15dc079863c9507269416f8a5a94ff0734256492f880614ba477c45b13b51e5e47782d9125d12661a384c0892b1e5c24a849916c918c617b85a30c611e5e5b18497185d1e2e0cf811a8c3f160c3c545f58b52187a07bc3fb0be9037606e80f6871b014c1c647918f221e5a365c02f0d95174605e85d08d83035c360420f81ae083a2cac2730b29159e02a856683b701340ed4a7b83420c52146c0cf0519155e05c85568e2305540128711016619540cc800281df066c07740938192024a53bc46b095129d62bb85a305ee0e7a539c1cd095529c60e384ac94df11a47944a2f89d61222512c02300220822502c1d9043125361148f408fe3179409d478b88361e2a34bc69705ea0bec3eb478b8f1611643f8478b88b2106c22846d7929a1b5c6f5477181ae034c25745f586ee17d235bc0cf0531145e35b8cef0a2e33d235bc78b0ee1178601586b689e313c426140ef81de3ce20edc23504c6076c10344bb897600a204ec32d06d9026604e809902ba097c01a85e08c0f133c30346b781721adc032475b817e01923a9c04701191d463ad875308ba1d423adc46308b21d6a397c4c70e5d274e1b78cec937b1074214496f883a192a4b4c6631e3d2586797849e92bb02ec2f0494d82c6056c6974949868e115c75945f59d6e0df476a438d80e2075c1c640f78066058407b448d891a17d249bc50d011923b66448c8d06de322a468cce319ae0dbc67748c186de31b2412c2451ddd10de21b83828f2f3adc1bf8ed88f230dcc1bc8ec68f1b300c1be8be68f170de41bb8ee28f0f131c39a478584e23e3a3c0c17f03651dee058805b00ae006c32a8779802e08422eac5d520311dc676a83811db110de21b86c489c714f427c44df89c6157c26f475f82fe3792035c18300d51d560f984c28df712cc79984bd0d1a19ba2f7c6fb08da17ba39fc4b3097917be2f787550ebe17bc02e805b06ee0df439f8e648ebf017402c801b001a0b041ab837706fa37123aac755016202bc02b801b001a123c1ab8cd48eab17bc05880af00ba015c1b7848f19c11cfe00d800d06ad1bee37d85ef00ba015c3aa8cf306ee3b5a39cc41b08511bee2f7875506ea1d7a2f7c05b00b2015c3aa85ef18e20b0465945ef8e7e3ca439f8755016202942c6859b0bde1bec27684150e711bee37b86fb06be1d7a2f7c0b1014a016c11285ef1ced1d5605880af091d1cfe3aa8771016202bc02d848f0ef21cfc2a08e768e7f1dc43aa80af0162123c3bc84ed0a82017402b8ced1da6089439f4779898a02c4052805d00b610542908e771da6131c77347558ee202c4057846d091e02c4052805b00b2006c0068739082a139c3aa877b06ae0d1c73582c11b991ce602d80590e711dc605780b1091e1d7c187858d0f060d7c3b2475f80ba016c02c8dd5058239c23a6c35f18d11d1614282068e7f0d7c37b473b8e0218fa340c66d0d011ce673b82c11bb5187e30f826e8e6b074c397c2790429052e06e816102951cb60f282168e530294051832f009600a238dc57d1de904ce02c8057039a04ca38cc05b0432007c05a4715868e1c4e25a84bc8e170d1425e47058a360902380c4610de70d1c32644278aa2109c26046ed8d4a14ba2fcc3070bf119ee0ba81730086024221cc4390d2517e603f8433873e10cc1d8451d82ce17e4216447988f21c2a278c68d0d4a14a223cc78504260bcc23c84f105e60a14056851d02ca11e433d801f042e1d34055802100f2) (ReplayFast.packedGroup 6 0x1e670d8b0b055a0abc03c8c2f142d0c2669981b480f315e42bd89dd16f22c2c03c8e1b01e215e43f5899302e60c8c09e830912aa306431786650af228541a389bd140d2de61688b0a96df15642aa857909f213bc11784e482332abc08c8c26962b068418b4b0f84fa17b2585c57d1225205e24b81810365155e7f5855685c3139427742df850a0bca16ec403121d04661bb8c0c80f315e42be82dd122201e416d881880f3087c2bc857d05ba244403c82df024a04bc6138b2b155e00b406080650b8e2de408c82d917c20c8447142df9c3630c216ec57905aa2cb40e087ea80f315e403c8321102e2c3c58582dd05be0b82585c2af046a08bc58582c116dd2c3e2bc857d161d205e03c83210af215f40928817161f2444512c2d911c5205e70d85790afa0abc5c2823505c501e670d857d00f204940c88817055e2e1411a8a250235205e5ed85790afa244416d82bd103208bc5d140798af215f440b891105b601e41178818902f15e416a807905a608bc42d407980f22e441608b148beb14dc27c4079857e0af4587407585b6205a00fc01f00f2003c03a85f505e510e61d884390985395e2a084f89c93071c25542ed85da12f2716c37f07022fb2314c3bf0c5104660c481188fd715e42be87ea95cf0d145734e1b8af215ec5118dfd88ca277a4f4c1bd034212aa3f5c9110af215ec4ee80f30fd51fd63fa80f313d11d463a887629bf715ec2ce4df9838204ea6fac72d09c9078e7a0821703c63c6a6f8c57303bd0d9e1c783671d7537ae64e83791c9116ce00985b29bcf089c59384c280a3013c028805518d137560c1817d18b906c624b81b0818b00ec0624bc5978a0cbc0014dc38e2a119457d4db98e72106c7924477883e11da6dac3f70a3d36ce20583c49b4b058c0ad8d289b3b0bac4a84d9987ce0b226bbc4ed0b3535c62ba8f2c9ad735ac6834d6f9a2a35bc0ae8d769ad735ac0ae8d709ae7009408d481190d6207c0f98810924307b40f789209adb02d400f82169a9300841aa4d3b805600d46514d339f660192697c5ab077a17c4696c0d7082534ae0f98c2e9a4f029c05984129a4711ac09d40eb81d6046a690c46b0961319e0088c66991701c40378d2a98d714243594c67804a0d5260ac2c11829239e16b82d311cd30fe0f08216987727cc2358a4098730b6416a88de986b2ee401480fb056d30be2b987330a92151c7cc46df8a4e1b7c25e4c2d821a0aea5d5cafb09850bc67d682f0934f2eac16982d711e5249e4d382d1124d05460c7815083cb079410c4c1d80b2015c60e4c2b8b46309617d8f369847198c3244c0f981e0b543914c1f8d8a1642607c76f181d30760e081070261306614f82f705e1305e060849e982b0afc72d4c1380ba016c02c8dc31b56131c6dd4c0f8bde1e3a605c2bf057a36d2604c0f3085d30162c28b648d0f1a1c2654c0185360e4a560c23b04fa082a2e1c5c30b211dd63a8875708aa1dd230dc08b0c3517562bb8ac083bb02fc2ea403f807e07725ffc5731e592fde0ff8f1a97eb046c15382b697df07ac2614be988d60d925f3c5a305f63cb2539c46b14e52f96059851e8f231e4467a40c5818a024259ac12f02f12afe59a8abe97c7071c0bc4bdf88463ce257bcaf7136505c60c9817097bb09641374ba188ca2e825e9c07b17a52f6678e84de968f029c5a345d1806e17425eacf4b06452f4e197802897970be417b88828233036c08c4bad975a275a125c4ff04952f2601380231e72140c0598bc58caa000a5e1c56d056d2eee205865096ff2eec46a406b889201aa57bc30b12f527865bf8af713c1250e17c82ff12852efe416830b107120c63c5813085bb216c16e899285c30b844184bbb94d609144bd40ff81fe00a25dcc2a5054e00a22d2c0470b492ed60cf813897633a2475582eb1c111dbe3bb876f08fa1d925d6c34314012ad608282ba930f11944c3448f832a123a0dfc1bf15692eae41082d110712b4616d8826906f0ff456842e385c620da568c34308c23afa41bc83715a10b8e16a82e2974f0b4447d4ba588ca117c4ed4ba188be260a1dac3b50b55141e6e48c6706ee37121c3c7af02e508f611e83870a0d2e760f981f110212e6e0e184b0972f158c7944b93865a0ba2167c3f1059d2e3e16a8916971b2db478d498d883a106c4c64a938a262a4a5c5c98b05a2241a5c3c50f0b552e0e21a867296ff107420f89dc84bb144c12e48e985aa23a25bec1071fc112ee25c84ba88330cfc20c4b7588be24225b9c34d06252dc6013820696db07ec100802896d70b544984b3d85aa2082582c2d516092ce659c8b3c96cf24cc16889b291ef23dc4c04b0d85aa242a4cec99d1231239616c82d511c9228e45182d1110124ae168892a91ef0b4447b4505961a245212ec5730d5214a4352868d0d3612fc12e850496cb164477b84be96c31a3433184bf16c210aa409c1f3102502260448178859f01ec167473b88c21cea5b1c8cb0606248a409c81311052d8607881eb05712d6e024809a96b315cc5734505896a141239dc4030e752d562308094959715cc5654b539562130a5a8c2d110652d1e05984108d032d1c24d449d8d02127235cc6b90a5d2d3e5a3849e96970fbc1cc4b4987ca0e625a3c4450d5905de063804702ed2d161a1874a8d470f643514b438b3e29aa5a0c3431e3d2cb61688992818f))))) (q (q (q (ReplayFast.packedGroup 6 0x1e143078f9302ce065c09f8d10832f045c68281db1a1205ac3c2860f1f26059c0cb80df00ba346400380b50dfa133c68d84ff0dfd059e0eb827100e2065c0b38d1301be018c620804f079e0fcc1f683f5057a345c6888d1b1a160334125900083b7059c6898d1900c631040ed8ee6822f059c68980df00ba05ac0318c41000e045a0cbc1671a26037c02e816b1a32018c6208007043e08d41178d051a0e045e08b85c70b6a088c39a8d091a360fd4308411780c6310408b901882cf037c02e816b1a32018c6208007157a2ae41ea854107ce346c30884151a1209d40cb8d0703ae059c10f8235042a34142da802f0b8e1d6c68184a71a2a0dfc1ef4167800e346406f83e7032e341c0b38fa8832f08bc26a871882cf34642a080df07ce2ae455e826707aa346c003805d0c22342413a816b052a075c0318c41043e08d410a8d050b6a00bc2e3875b057a059a06fc16b1a32018c6208abd1572343c06f828d07aa150468d81e11a0e09e4133820f052a341410f802f03a608540cb85b51a06171c3ad42679dea104a0f0c0df1a32001c02d822f1ad9065e0318c4106f210542538d1481bf05ac68780df1a32018c6208abd032e078414a853d0c8a089c1028d0483c3018c6208ceb04d63bf20cbcd0f00c6310477b816b01be0f3c05880ad1a32018c6208007157a0f542a082e707ca346c14a8d171a22065c0178d0504d616bc27c419784b615040cb8d0704ce34140f08d0909fe154a0cbc2eb0b8e185c0cb42eb86560bac1b086411f26065e10b8c3f032d0bae0318c41089233fc193875b1a05099e12d8abd0e6a074c3078f9309f203342d782671a11037e05880ad1a32018c6208007043e08d41178d051a0e00bc1758d1b0e6a18542da86370b8e1d6c68183771a260b9c1f28d171a22159c73b80de85d7018c1e98c4082d7018c620816b1a0e0bac68784c71a360f4e1ea8ef685d713141758d991a250bae0318c41098a0df45c98d0c82cf059c685427387a6173a0b5c4c51a3208bc139816b1a2509ce26280a104e5059e1908d0280c7346411c816719fe033c0a0801500c6343c357859480c7018c1754167824e34540b380631a25059e305837b1a19028668c822f0142059a04fc0d50a6a0fac04f43d59a320fac55e8ab907aa018c2678c411a1e0dcc1efcd2f1a190f5668c83eb0a6a1482193c43b1ce101ce0c08072863b035c7df406b87be01aa175cec11a250a36689827385d6343a050c02705d1018e06b8239000e015c2fd8fbf1a36050400a860b1a1a0a1c68280a11a0e074c031836d1a1d018e0318d1707c20dc43978d150c2a049c31b8cff08920c9a050c0d70141092e18c81170642340c0c08f4f102d065e68481d1019b09d4125406387d203440318d15094210542a08d1880c734640318d0f0c1639aa031c5d3002a0a3468c400780c6341c0038d17033e068467f82cb1a15001e1398d13090a31040668d03092e0f5408b80631a0e014c0bd85cb19fe06740cb8d0b1a0209dc037800707660c722e5c0630b2b0b04683448584e6344c2428d0f01660df42db8d0c863b0c740d941178182030c08b448584e6344c175c3771da63102139cd1904e6310455e8ab9014e08e42a082951dea349a139c0631a0e09cc685819d058233fa139cd1900c6341c0bd80b3014e09dc1398cff032e067c0c88d011a2e340c03780bf0a820c7417585fd0366124c20a42eb80c6341c029817b00e6121468883e307be346c68783350c0d09ce03182cb1a0d0786131820e83b314e420a419383d209620c7c0b3014e105208bcd03019a3102031ce63022e018c6204117831e045c0c88d03017e013c0cf8d17032e34040ce8d0b03b205ec05380650b8e172c30b8217187e074468482730b2a0f8c1ea825b052a346c29c8d12831f00bc7a08d04822f018c08b416789aa086208bc167022e33fa0b3c2171a06064c685818f1a02076405980af01562adc55d81e11a120bac0df81bb0f2a208c180816680c7029c03141d9843e085c00980a70282310410b81d91df93c0e1318294822f069408b81309dff067408d4efd844e341240bc0c1102d398e1178d18819b34647318239019a04bc6b781411a2a343400a837b06da344a731ce631a1d088e0ea82710446085277cc0cf1882035c77bc3771a250f8610f80d10bbe0f82357c4d50d5e01a2779c057019e02d2776c0d71dce344a139c07104e63e02773c37d1a193b4e68c8ec186de182c6864e77887633fc738c1251a2939ae1b88d0c9cc7182c686812f06e23452675cabd157216aa1f0c2211a090c9e263832707c20d82669cceb19a60ddc75f4ceb86de0dcc6754a839506248a4b8c9a9061625c2452c9a5061625b244bc8a50616225a72dc4b309952b165c08b77075e2b1271cc4f50a850b1680c82c50e690d4e023857b06a5386e14082850af215f41714dfb809604526b7c041028134ce0238dfa996f0cbc1ab4c0b9c72089c65a470d98161c32631c9530616262a4abc95706162652617c37706de335a60cc46f090d2f8610e8bdb8026009c1ab4077822201da5d1c10500ed2e4620d845908551b5e36b8d6e96f3158c2b584da9617058469846718ce20c3a2fdc0a30bf51ad635a8c6295f7329c27f8cb68017002c1e981f4940f09f417949dd83fe2ad24c9c50b0b5d1fae2c1862f95f61c4a156c0c9011d) (q (ReplayFast.packedGroup 6 0x1e9c19f81eb08ce161416d8bab105117e601486f10e7910e608682bb009a1f340b28675054e101c21c85f90e6e00a2378c2db0de117e608682bb009a0cfc33a85631df615b45b989470b6e22344b583fd0f9e15c42fc85a112b510e608682bb009a0cfc3e681650cea158c77d81eb054e15b420387df112a1cf40148b730b6e252c3e983fd00fe10e23efc10d0fbe0aea2dbc10d018e07040bc87af0b6d1f7e19f81eb08ce16145d547cd821a19d42b18efb057607ac2b689670fbe161419f896310262eac445833f08a618d44ac87cd0b420c1c7894813821a19d42b18efb12ce1e9c56847df821a1f5633a856d0625101e152867487c70c1420343dd87ae0f8c1ee8ede8ebf3b1c76c836f1dc5101e60480f306cd0216042840680c718cc03145db8ae615d44f840858bb60212035c06f00d510f63af8449087a3a623afce9b087e3aa2242c41f13090ebe1d7886b05ae268a1d7c2db05b220d21d4c3a9090a34941d78dd68953089c3ad41958962065425441e183c2000a0c1c75f02fa060c6cd475f8ebe365a3dfcdd518ea05fc62d47a783fe0aea398c1990c2510de21b87d48dd70b046e0467785ee1e9a282c837139d07c6282882103de07c4441445992261164483466f860e221a335c19d03220c8c7f645fb81ae10522eac43b087a36ea05bc19b016d17162b1856b09b9156e22b8f1f18460e0a27ec4b30e15003e0078d4889f70dfc1b88c5688ef1cc43754115804a005408a444d85b620e2221c04d0b3910de18587de817302e42e24433817602121cdcd710d0615d41a183fd08c214d424f816308650e1e61c88f686cf19ac15841938ac6156c0c941e785aa247a074c0e91dfd064e2b4856d032503b60768154822f11ac08582a503ce045c229835d06ce10dc5c743678b0a0d542b68b0d0b221af42b8862f067e2bf416a88d917ce1efa1aac2d51259079e78e836d16620b1c05483f302160a940f3801313b20e1c1ae845308da0e6c2ea829b08860d54226836708ee26fa1b3c3fd166e0d9c23e83451429113650e89d514aa11f457a44439e3a0db416380a902160a940f389d9070e0d74229846d073617542b688130626110c27d844d14cd13ee59882c707e60a6c1ae8a2308ef162c23b4443867e100c1c18649081a1a34342849b08fa17ec50e439b88da17544af8a331456245417b882315ce27021c3c46d08d6289c5238a0f1232107c2bb858b147e11ac236829b0ada12d41cd83f9097a1c2c19f89c510260c4a085c10b08d611b402e82c7015a03f41c384fd0b06114c221857107e62cc414d835d09f6042c235846d00ba0b1c05680fd070e13f420f858308a6110c2b885a1053615b42128313067e30ec280c4b505d913f622984430b0a114c2b68313067e18bc50b444d8ad215ec2f34443943e0d745248437883e160c23e844d0886307a1c3ca6b070e0b1c05683f314462cc4229858b06ba11f421b856d00ba13f42b985d5139a0a345dc44fd85360d7427dc25908ef107c2d0847d089a19bc33b86b11dd613ec2808e8a886f107c27e84768217017416380ad01fa3c74054836d08da11ac1ae8823147215b408589c307fa28a2085c10b08a60c4c2c8833f086d042e2c18a0881fb03f40858028904711b4229856d10260c4c19f8a35141228b43f58a38902710c40858107078e24dc1e247c9839a348a0ecc0d703b11ea62848db280db01b46454629819618a201fc057007d0e762ba839c8f2f1634543425d8b3e0972282c2a91025123678e809d0791052e472850481bb052c24680dc842b0854669837906ea0dc46684215842a1e5c1bf837b19b91e5e75883811999085610a8eb288d311a425447718ae21b4479b84d10a921c2a397c58b06be12cc10984ca8e331034342464f8c9e1ce231ec5750c791bfe23483648dfb193c54540eb81d617941b246998d32190a36fc46b0c691abe20d8b448c9f2ac425e46418b1a3ca231bc3070da1085610a8ed08c5b1dc420984a8808f0d441ab80470791185e2018ee88c2b1e5c16882d5135d18465828b668c0f2994536851314d517f6036804f1ee507661f581d88bf70cfc3898a148b9f0a7c17b82b08b972e5c78d45b7818a04c22cac1eb156915be1a385348acf05fc0a645338a6616aa2a9c5530f520bd43d3455385fe0be43e4424b87de092a29ac5750c9d018e1ee8062890b0ea46e34423884612144204037805600d401b8c9689ab0ce41634485868615ba211c3470add0866116821887db382c698825f1c1d0f6e6948def04be37b21cac3db07290f860ba804302e50f7e05180ab039d0f56368854d09790f4e7718ec706fa33d215cc10d06ca15b4210842316da0ae21cbce251c0a05746ae408f8086023a1c3c46d14990da655f899c85bb0b74484436186163bbc316831e8653302c112822119450c9e013825685d7118c79b42e780460044103428d869e0c4a133c54b0a8e18f2125c32f0ca9090623e8a20842b334c1be8cde841f142c286841283c336d412041db89661b7a0ebc33f0c5d065e289852682e3116456a416b867e2fba0b3c387026104fe2b1867e822f0b5448d40df833205c2050c3b70ca200541b4406386520e5a003c0631a1e3be40034063800e02a40318c410b6e3bb2003cd1901be001c68384d50141001e0318c41044a037c02e816b000e045c68281db1a12) (ReplayFast.packedGroup 6 0x3792371c6fd0dc51c8e4a789ed116620944c446e78dce1c8c3ed473785aa23aa399c30506061e4a350c7310332039607282b6821f2f2c3504059821e08040fd8058821f3c6c15d810f0add01662b78059056d113616c844c8e5700942e14723860e226a38bc71705ea0bfc449471791420be44a0470f8a9e10a21b3c30506cd1c0e18383030f711bf617a82ff11191be61a189ca8def167c5344439839a0c8c255843909611bbe05382948dd7167c43a46e988fa29120e7c0a90166073a373c2ff06021ec2371c89b05f224ea370c89d05f224f236fc3051509154e2a986df05f60c1c442434f826a04e401e8f04822711ac7ef407f8ffe232c03f89ce8203044c080400d86960d9418d834d00190d2e210834b001a0d3c1ac46df8602154a080c101005110ae2cf8a5686cf106c079836708551b6e16a88fc857311ac15c4699860e2ffa33ac1050269197604581748bdf071c3b685ef1c9107a60f482568c7315cc3f74637809a0d2a203c289016900fe086803f080d06de09d8137036e046a07ec199167503be36f810708d6070c25580ef02e5003600680fc8bdf003434c42b9801a0ae225dc00d097517ae0068f6a863b003418e45e9801a2a722e1c00d186906fe00681be8b0300345e9456f801a2ee2286c00d16d9138e006865c882f003420b4463801a17a221cc00d0bd50ff60068f20816b003405a4029801a00a21a5c00d1de109be0d483011585082e78e84e4826707ac25f40ff869604cc07f41ef8a1a16ba099c5490a96222425e40ff95de211a058c46f173502be286808b04dd02967658ebd08ea380a02ec00d1719016e45c8ab115a90166006810f01fd015e1b98e66801b0034375800d0ede17ba00dc4b7152500660178566801b1e3c02e877703de003437b845d0b06164435e8663003203c427183fc80331e3c02e81ef00b2015c0528471026d003602e878f001a08d400c80af00b6006c058405b80ba114c3918439181d006e00d86bd0ae2138c02d86e0815f01740994019801a08d4057827d00ba1e3c00c81338cea303a00cc77708c6006c35e86630d7e006407880b18576303a00cc4630ae20064344870f0c6e1b8a02ec6db015d016e5f3872a803716442c187648033151c2a785c2801b006c05781ef0e0609f402d80570476003400c877d0416017422980af03de1c0c13e87170cea1ba4183857300b2015c39e85a3016204c4078810d0ade1d5a058c0af03de1c0c13e87170dd20c1c1458789034a07342c0405d815e07bc00d870300ae0a2c058805d0dce17ec28b401b80ba015c00d800d0c7204cc21c86e70eee119c1ab87908c7304cc05786390db73d1445f46cd88360bec2d1863c8c7307bc238810d014904ce057805b00ae003400c8ac103de0b5437740a580ae016409b8453015e307460782bb026607ac2c280a50db60bec39986f8814b029405744e3821a303a0f7c0af05b6087c3bd801b001a006431c82850e2e1df410386fd03de138c36685ab0eae0d5c5794639843e016c02b800d003213e41948737041108ae088822b0c711cde3bd800d00321cdc3224745844e089471b47418442328239bc26b040d1c8e3ba8750836b142432241af836a025c0d747078836113a33ac0af00b2015c0e086748dfb02bc02d8057001a00643a283288deb0d1c25986fc8dd711bc373c0af00b2015c0e68138887b10f46df4675820a04c232dc1110fa9149e2ba8ad687fb1bdc5c886f4815f02bc3a382d90f1d02be3a383fd015e13b429340af815e0c541fe87470162016c00d800d0efe0b5c16887070e4613ac2908783046a1d04616830b06ae1d64609834705823962293c2d70e0d0ff605783150a4e0ff22dbc64109e5160655487768a4f016c02c844b857e0af46db43fd80b601641d8c6eb1cc1098660a8dbb057a36ba08bc43d1b79042e2b98aaa81bb2c0c43f83070f81029601f80570f92303a01fc57b084a19d415d81330872042c10087a70ada15a42b1856b054e07ac2d1845308d611b41308b6d007e045c02c80a5015e30743bb8131011a184c0d283b10f561df43b1857312c23cc4789836f06fa120423e8c7d18ae037462443b187620a2c1fe43b18b0a164402d852507623f4436185c10806149a1fec5a307f90ec62d183b107fb1d84373858318490ec61d885810b22160c3ae43b18d86170449742618f4e0aec10086750ada2dcc2db843908da11ac0f581330e6e1eac3db8a3f139a23243fe8261067e0c4a130c07f07fa0ec432d844b04c11ede09987a7087211b415d82010cea15b45b985b70f56168c0f58f8b13ad1eae17c82fb0f6d1cde2c282bb04021e9c33a856d16e616dc21c84530266168c0f58f370e6e0be417d87ab068a1ec239bc5a31e6e0be417d8bab0f61101e20386750ada043415d83130de301343064247800a091c09845f98c0e3aba23cce55044a32f2203c10d057619d42b4826b0d99042e21c86750ac63bec2b585690ada101c2bd8021140e0bcc085872d08f20a1427c84e08873043433a822b8ada0d920b2c22b05c104ce0868165087219742358132887319d42b6810d08720c4a07bc5f901ee30bc67145f999de3b0c1b98ed488731f3408681650cea158c77d82bb03d60a9c2b68407067e013421c87a70bf22dcc378896b12960ff4261868d0d4a0a1429789768de31f3408682bb0872))) (q (q (ReplayFast.packedGroup 6 0xc6415486c9051209f4172808d06ae189c25283d1004e0cbc31986010b9a14340d584530665164e6788ce709fe32ea286c27d145e087c2cd830f0a3615742b182b7025a095c2868395090b02e4202c63506ee357a1cacce9197a13fc67e41ab84721b241ab832f064a0a241a883a703560ef478585af049e1c440a98395042106ae0d58333846a172a0d5c6c906ae0cbc144835104fa02341e485a7064a009c5178b93043e15f42c9833301da08d415d812b024208740d580b9072e12a46a283771a850e5e69c83771a6d06ae1a883a706321efc34681ab090a09042438c8102ba31320d5c405036606ac20184bf072e0e5463f4405880a02ec625468d98ba1a061608c86897f100c25f46359dba3b3c27f8e84886308fc0d1836f04190d36218828d869a0a32120c241149518ae2b5833c8c370f643304245929e09144594613868e2b7c38a45bf848a22d22adc46f0b9600143ac45299402288c52d841b16a914361de85ae89e314a427886a513ca25a450545019422290457c89ea8483090451b43ab8afa13946fa894d075512fe340852e890b1fec3f48af90fc91176426886915f2216220cc84b042627d21d7cadb11de279a176ca2f08de03c411a8f1b05360e4c37b8a1b14ba294c4fc858b096615cc1a3841b05d90e4e1ad8a0d13ce290c37a8a3a850f0d1c5a98a8a813f063c143811b0262027c55683e71be90d6e201852f0d4a198c1ad868913f90d6e4ed870114250d663cf82fb10550d2e51d89650b460d021a4c97505f6201a1a0c575073e0fe41a384bd0aa21d2a17fc32305d71bbc18b42d99392284c39b83ff0686156a133c2671e6d0a8e2c1845d1e6d075e35e86bf03a31a341ea400b85b2002a099c0a30531002e00589ac81cb12f42a8842c815f184c072400b85b2163c00580af0c6a0eba057c585001602bc2b8813303a21af45d0859083a312d42cf868d0d6212fc14d835a8267263424240af801615bc099400b8b0a163c00588e91b862b32005c8e905aa1c8438e871f11c602bc3dd82db026611ac2cf85850b1e15c422f861b16ca164419f834506920d0435e86bb06360e1c346834b03ae074415186990015075e2cf84b5097a10641c941718b3e1402099c0af0b0a04cc16d82eb131e167c2c886bd0d1a0bfc0b8850d0dce1c543c44171931e164435e868d03ae198c2cf81710a190bfe2c783af0e2a20ba175c133131e02bc2c2859f0ae2164435e82eb0aa63cb2175c10d0b1e1e9c6168767075d075e4c88715130505c63d380f117221a5a099c0af0b0a263c16a87bb0b221af42b88be711ad02be05781c3026604140bc81730f5e04c431a85ec82670b54057858511c623a422f858f1b862b34083846b03ae0d62057c585015e261c16d82eb0b221af4346866302e21b8c099417185b605c4175c58f06d218d441941338b3e16142c782eb159a262409982ba82e3161405789870b221af434d868d02e21c4c31584bf0e0607ac55a8b3882e3161405789870b221af40b885bf132105c62c780af05b60bfc2c289870b221af433186bb05aa167c2b8868901e218ac3c9817085ff2b3441781050f4e0bfa389c6630dc703c408282d511c21a2447145bf92fe2bbc4c140af931e161405785910d7a167c2df428d851a0ada057c5850b221af434d868d020e163c31584b516ca1c4c0b581eb067e2ce40578ae3070d18ae2c786e311d21e9c1d7416b82d618aa200c9b5080227920b8c8e311be05c4470477f93ea13f44db41978806065a39bc35f149d1c0e5b284b50c5e07ac19f80ae866f0ba419b831a851b15b414641b188d617ba061c0c30361176e17c8702895300bc25445b98ae2176a210c42116e50f562b983d48a8b013c2dc42678a8a099a184c0bf06110d8617a83608c37117c3f542b98aee2bb20d8c181036108f639b89268037161c00d40af815e08f430d41b7836e18d401f8764836f18d43648a0700ba009401f858f0572041455a877f08e208cc0db477f820a22fc07e8316857318d415c803f0efe1d8433787ab0ec51dfe13e86348cdf1dfc17d866e8eff1f2c17c87ac8ec31d8418382f90fa11d8644882fb0f6918d615c876108a61dfc2a9867f0ada18d423282fe8eff07fc4ee8c2d08ca1a5a3b0c2b90ec2154c3c78ab50dc607ac6024761857207fc4ee8c2d0efe1a5c3b087ab9b86152c04a42ff85fe226417c893485ff0bfc17a88868f2712d43c947a58fb20bec49c4793883630045b0478f8f1e227c17c893e8f1f0bfc17a88908f13226418387d68f070d0c5a089bd14051dfe3bf893f05f61f723bfc30105ea1f423bec345136d1dee74e8cc906e63a4a3bbc259015d1dd62b585630ada0cf422384e48a1b143479b476f868e0d144a2416b82d6196a3b3c1eb16c90ae62c289d9057200fc79b876588be37f215cc5850eca117c232850d0ece0ae44ef476593b23cda043c08702f115be0868bc317d1143616c898e8203040428682ba851b0a94080828d0add1216242898280bb15bc02e47638ec61f3c183888c8ec70be417d87b08ec31d843e7830112751d8617a82fb0fb5059e0e081668ebb27f44a9898b104a22da02ec5c3004601723acc1cd117e1d5e3f8819d02711b2610086c88ea32b943d282f90f711d1e0e6813a8e7b0fac28f45c58ada158c39685c48dc31b8417f82f5111d1bf66b58da51616) (ReplayFast.packedGroup 6 0xaf47554183815e017204cc0991925025e0c181f9005e074c0fb83a50366172404b806483f30b046d483771b4d060e0c183f7005e06cc0fb81f904860fb41ed85d91a8d06ce30483a5076617240d98396840301740578201036e08ee0e4859d0529080610081b700b908062f9805d015e163c23888bf0e2601242fd859d015f163c0db84f880bb02bc15d805d025a14a405fc8bf13d20c5a04dcddf058239ea02ec0af01360aec08480f11e360a9402e80bf037607240e6812b0cf2080411d8a071612170c10e83630a2e2de2100ce5319ea089c2d840bf863202bc04d82bb02123c6c152805d055202fc10f823b05ca0a2413e8251094a0f4410e808d0c0217342fb821f0ad6158c18c8493117e0c5c7d3820b167e05ec78e85eb072902fe15d80f11e360a9405f87590eae19e47558217057a39ea05fc453042e0ca42d840af815e08040fd81ff0a5222fc0e6800504521c4c12982b30eb20c640e688bf0e26124c154821f05ca1294300805d0136048413186070a3638a46f18cfd017e1e02131c1cd117e1c4c07d8289011a0174199805d04c50cce78a82c70a3e137a131c0090926087c18c857d055212e4131833306a20cb432284df077a36d425643338ac2008417283d10b9a12943008333067a1cf478e82cd072a05ec2f5c0b9036634f2294c09b0a52293228bc1d90a2d0cf625c84df088e0cf2131c26309c102be02e809b0bd606ec0e481cd0cf211c41908f031d563a240578e09176236744aa8af912d517ae00285eb117e1c4c024805d0b3a17ee1038295004e02a406b8357058e03da2f5c09b000a17da2d8c84f0c2621aa2cec0090afa157a199c0f71e3a135c19983948abf09ac2d544d387ce17ea02ec5eb013613bc2698a070d92017415d80f11e360a24117827d088606ec0e680b50cf20d8c3ba833f0b6227c43378b58888709f43648289011a08bc11c84ef043e0c6415482e507a2173425286011e3615ac2b185f7092622fc35080e90416157c27286bf0172167422145f788e217ce3ab83228bd708d426945b18b3e184c3b1853489ab197c15d44d3813613e223cc4d304c70ce478a84d4835704e433587f081370c640d5843301360c3c2b18f1b056e01242448a050a36166c2ad812b16463e5c2c9826308f232dc323839488f303dc78e82c901523c0c1ca42638092146c154826304a611e2131c2a904c611e61998b9306ae0cbc2028479005617aa199c0f71e3a11e4199869a88f3089423c8e7d09fe39ca2c9c18f062d10ce0028432813706ac04d84f28a2b0a0c280832f0dce14540e9822105ca189c1d281f7006a18ca28acc9b194a13fc64a45018e06090401b84f103a608840fb85f705c913c664c8c9d06de325a141c45d065e0a0c2f5802b005e347c1608d3e88bb1c7c2f5802b088700bc34c42418b6232ba04dc09b0576172c591820b0481026637b8c79194e311404c8c8687ef38bc1bb8e328483026c15d85cb02563c6c2b681ab0ac615f42b48b2303260484084855b0ad637d42ce824105fd0a0e11382251c7638ac27f8e3084833c6c2b1857d0ad615b42b48df51e3a0d7439685cb08a60c64154825b1f4e17ec3cb80210bd22c540bd8283048211743a287410dcd0a0e141859308061402141c28307ee00bc11382e50c4e0f441d285cd0d961d6c70c43f79c8e0df4727428387ba145428084030a5e1a9c35684d9088a0e0c24f8031017e0a0c11387090a890a0e6d482c11c65026e358858d1e5207ac0d5857d0ab6026c1918b2301a6049415b856d0ad215ac15382a5129a027c05684cf0be6080c0d2858d1e52114c28f851107ee3c543ba833f08860a0c20184f08887090438642838a5a2d3c27840ad9f2e16342728f1d08860f1c2d5826b0a1d026e1908713021203ec35881ab015a028c05482830976026c10380270d661e5a2d8cca906de32aa056c0ad04173e9c28f40ad83560c8438980fb0d620acc14a820303fa16347a080ad0aca082c3bc40ad8b1a15f405684d5159216c425d40ad8afa02b478a84bb06720eaa389c2b701d204c2358c1ab09e501ae6288c73190a33c46728cfb017a01aa346c6b10e261a3438fc22500af015c38ec37d06ee399202bc0571cd91c4e016802b000d1ac637b87130d620af4160836f1b751c4e63682bf19891c0e6238c4b06de312237bcc45195e02f46308c79195601ac65946e795f632b2371ccb904be325a0d5c55b035506ce05f81b28d7f0b941e885cd0eb602e468e82c11a611aee31285068d63141c15f8cc08d1b0b941e885cd00ca02e40608d5b06e6355a312c37d06e637422f5c2e507a217343ad839781720e5a2afc7bf0d1a18cc05d81b2866717341e882e4809b012c02682ba835706ac517821f06320aa4364828905ca189c31283d11f3e16d42e683330b360c3c13e8a070a3615842b1855f011a017478d82b7025a094c358818f1b3217ac19e46b18d360e5478e88d08d3702e46af837d1ab10cce19982370867172c09682ba86670ccc517827d0d3610cc28782351e3615a42d7469b831e08d415d8317164510ce1d386c9051209f4046821f078e01ec78e805d004e146c11a822f1e360aec12b80ed0256048421980b9072e1d6c254869980623502219c6330d1a00dc05d8433010605741ed8c8518fa1e1c63b4633988614361608c44835728bc5c98351043e)) (q (ReplayFast.packedGroup 6 0xc5e280ac80bb01b402e415182fa05fc0a987af02d90426054829481f711d467440e181f603841b9837d1d2d03ee7478cc106ee3a3207bc3d301ee0dfc1bd8cee81ef335c1c08ec280d70ffc41f402980521e640354029820a00a203bc07702220a32007c351001e16cc088822b0c6e0d92035c0290382041403540e199860dbc6624029807e00a205fc2c10a0e18944608c68813f32ac1b88ca880db01b4657837f1ccd01b61c0837b1951014613986ca809b33544e98ce08097327c72683771c9501260258356805301340288029009a15f4036804902123c6c152809f05163c6c152806d0ac60c3c070409f8ad20c64142828b06460a3c10b8731011a0ca42f38351084602667118e031ab2176466b4049809a00a4036828b009101b615b8563061e01ac0dd81cd08e2027a035c71306450126014804d01e2012403681bb039a04ac08e859b0cf20a147b080990daa01ac0fc817080d70b7c1fe851909be2f641ae82cd06c6150c2e180bf0a12057c035805c81330c84036c04d050a06ac2be804d00da00a41428b5b01f603dc02484ad0d56026207dc40b0a7e16ac5a4877881ef0134014828500da2d6c15980490afa03dc07d81511e3a2cc426b8779067105460268285005201245ad857d01ee026207dc4df095a0fcc1038027058d03de29f85390b56137c78e877880db11c4026802909120c3c2ae8323050a01240d9806d013307e407b406d8afa17c2014c04d0052014600282bb007a0a2c79e4029809a0a2c0148f1b0ad2013429e8644805300a402882b7054e07dc45f832308e206ec04f4051809a253429e80511e3a03ea035c3c7044a0b041d488431076187c41e405d996239a41be8e7480a30134142804903f225347cb85410a6e14f4014821508e22c8c09080510e221912028c05709260144190828504a60c6403682df03261efc381805d11da02641e783fd03420544035419380ae0b0435d41518c460f7204cc0bb1e9901761388279197d00a602683190afa0aa42c7855b09ce017478d82bb0b9615b42b48563054e0a9416f80f10212114c0958b2302420794014828503261cc414785370a8202340d98151063206dc19f8099083210bc330866d0392088411282c118bd072642b886510de218420d847d1e65026618c8b1510ea026411383f6836f015c20c845d0e061404278834704421b8c4074151836603c42c7815083673e9c164415182a20cbc0d9828305821ad20d9c2830dcd054602b82830a2a13c4309822110922114160874c80bb0134273831905520a1429b85411f2e1b4c173825302a20adc30681f70ac61bc400a83231e520ba402e4151809a0a142738049040e07e401382e9050a0124103802709ce1b4c2a0853d042a2c8c07d8fa70ca903ee3bc864481d303a46578375195503a61bc83811cd9025e04b8cb0815f02bc16082bd1b7902be3488e5c813732c473783771ce9017609281510b1e015c02e8c190d190176138827904ee3a0a026c04d00ba10cc05781c9117e00140678f1b05760514074803d025a050411c809a815f0134219805d075e11c407d8183015e0aec08f822d0135060e00284d481f7013411c804d09aa02be002804d80ba02bc2ad81c9009a22fc0e6871304fa27643b080f113fa099c1a08a54815f013402e83af01f602bc15d80f1036e201450e89fb0d9a25ca057c05d075e03ec238804d015e07fc61983af0ec2060c53540fb815e017407d405780ae0902057c04d036608042ad81cd015e110a100c04d03660aec02e82010b9608ea121c3210ead08ee1d780af14aa201450e89fb12e60d1c20d85a305f61d2a100c05d05da11c20d9c2350099060e2c28f36813f2fd409b404d809a027c0c18f1b05761d6415284f901c2085c0d941c9974a29aa0c1c04d013e13e411d85f2813f16dc2cd404d809a0aec04f804d1e360a942b1845300ba0c3c10b832910e61bac2c28182813f13e402e846f01e2114c534835b13ce0d241a5404d813e01340e481f996e20d5a0e4c1c9013e0d44004871a8393027c026805d0afa13cc27c835106ae009c10381c90ad207ba0e4c357065e16342ee85971832122c51a409f80ba027c16d887483073cdc16d8358813f07ac02e809f143a27ec1438a54813f027c02e846f01f712241878563056e03c41c98a68813f027c17f81c90529027e27c894d08de027c2d38569056e2c8c2c98fa71f2e1de4056c3cd0731027e27c84f3129a11bc2c6820303fa15f40c184cd099e03ec15b856d054e027c2be80ac83ef3bfc12340fb8afa0acc07d8478830716340c182b70ad60a9c272851f0eea3c520c1c0fb16460c5c10583ab015612ea0b8cec719ea1e441be8d991dc502fe6588c6f0596331a04bce6906e639ba02ec05d012e060c00282bb0212033c0a0812d023e163c116809b017e19e204bc05d036e01742c7820105763c6c1528183012e03860e6812b023a19e46ef8321042e3aac1658e7a812f0aec0848f1b054a163c18c8217012e0ca40d98351055a108c45f8e231ab2335c39885d91c05025e15d81091e360a94153829b0ad2163c2b883190afa0aa410b83290366124c45f86450e3603a40c9873105e618642e180a90192035c1928c6b0b8a161416480f7067e1ca41ca8635090a025c20283770b9205c469d8e871cf2381c070838c836719e42388e7b0eae) (ReplayFast.packedGroup 6 0x31c03b832f0006191477a83bd064e29b433c847103923a8c2018a46818f13ac32d816080f70d1c0af400f808a2774022800f00f600a4287831100061912033c7170f1e144c370400f808a00a4188800f0006019c2be80c680cf003c02280670cfd031e1a881110f4e2e1a033c56d0c55003e02c833b001e019c022832f0cb600a406389dd081e0c440868164818f01144ee800f081e016419d8067008a0cbc32d80290622043406380e0801f0114197833b00b200a40058af70622103c00786071d3e3a9c1b78e94827f04fc18641659d3a0794752410d93b2225c4a181b2818f011411b8ab480cf13ac552400f8cb6019c00784da80cf196c00781651569003e2b18f1b08e2003a02cc02906220114033807b0006031c5d18059065a196c0da802900160c4428d8a2f15ee0582063c045018e04065d18058818f019c06383f5145e0b22063c045020a00544ee8067018e0cb432d802107ea11c43d781bf0ce901ee03d833500b1019e014831100ce040400181b5021907d61cf85350e960fe4213410d80520c44080800300ce1c6c35982968203019c22381e9008a01ec02c8447050200a4005832f0cb60c442be8af70cfe15a414d85b90202043429881eb868e3a4a0eac13f15d105c6054852080cf00a403381d50622000c2be8532801f103c007817083ab00a402289dd0622019c00182068397031459a4067808a019c082867100ce011433f856315d20fc4275852080cf011455a810500f6016419783f1039605c4208859900ce04ea0e5c04500f60164197865b08e105c610a8237017d057e4ff8a9913f9055603381cb027102fe3af80bf1d860dd475b40bf86f60dc476a4057817e015a03fc0d7052d01160228bf700fe15a438d40ad99923a941bb8e9c811f182c09c407f808a07fc03f85cb005201140ff8c2d0f4e03c45fb856300fe2ba40f58a2f03aa103c1a882a7062204b4070812d025603c412d821f059202a4047845303aa0d44188815502be075428d840f06a20c4405681f482bf33046a786cf0bc102b64ec81f7015a05c40af41f783f60d1c34b41f599963a541be8ea683d711bc2e541d5886e229463189710ae60d1c39f869309a21104217842d08c2153c36883010f4901fe0228bf70ad21c6c0228281008a1e9c07881ff185a00a4188835100fe002c5d681d509de181c28d8ecc83ab2fdc15281ff0d920aa42628e3d04b6087c15682591a9e39fc01a81d503ea18141d285b50b921e1405c8e59028a33020b6c4ef0bf105862388679090e05b475440e58c9a1a9203fc8a515ee318c03f8347085e199c22083f90d8a16442a484bc808b01140b080e508de35da086c00b15ee04320b0c0450ade00a40b0820108de172c0f582530aa60c440fb88a5047627642a983a30906269452b896d104a232a100c9d90052002c2a985b90c0e1aa45364161808a0584072c029001601142b785b915ee04342b785b913b2154c368866509a2002c57b80e503d62b2c53540e58b720aec78d80f105360394080416188de0e2203fcaf708ca318a022c161008a01fc0f4cae90a1203b62ae85ae80ff03b40b0820114b200a4452807f0712146c4ec8553062207a4129823b14820e8c241872308c2088475641e9914a27642a983110afa0aec78d80f10ada15a42b181e90476290436883a30cca120c3918a2d08c21fca100c0ed0052058403f83890402154c4ec85730746120c368866509a20aec078875d01cb0d1c072407f81da058403f8a590052229451789d90aa60c44120825304550906076816100fe296401488a5145e27642a983110afa3c6c2b685690ac607a4115ca41080608ac11dc575175e09144f6422b8a5608860b88a56840307ac2a981f793b215cc36884d10d1e27dc38a8a6080ff00a42a989d90ae60e8c24180ed08a60d043ae404582c203b44ec80290aa60c441a8822103d601146bb8389081e06cc03f8a59048e29041d184830a0a1c8a03fc5730da213440c9868f096a2004521877f07362742022c02902c201fc452804515d2158c15b812d0b1a13b422980ed06a20c440fb8d990ef507de45283510aa60c441208bcd17ae0df454a407f82c20114229822101da00a42a989d915d216342b986d109a2158c15b80f103d61a3c0fb849913ed01162298221008a07ac07689d90052154c188840f0476080428d822b14b2091c1d184830e46294416c851300fe3552115c5530455091e2ba840117ad09064ec86d10746199424187230f06273a115c9d9045508ee4ec88a50457064c25a8f1306821df2110c1611e36158c5748569040f15f45c341b3914a25c46f881b2840328bc0b041fb83ee15cc36884d106821c2c4dd410d92d62954150810c82c300a40b081eb0aa607e45358acb14b506de1a283471371058678d829b01da07e45a1802915ee154c2dc81010da21344535871514b504364b582ef119104060db88b481db00a4188810d185a0adc0fd8563054e07e477d8af704020404210804501da05b42438dff1b02354c0b0880a84030f7c23b41f98052002a0fbc54d0aa212cc31e89f683cb0dbc74941c99d423a0427f8eac836f27ec1778950836712cc25e84fd068e1dbc185897c83573a8c66383771d31064e2b98f9882fb331c1b98e9882e3144c528416d949a28e423e8a2282bf1be44f740ad93da0d0c4e4406d8b4e)))) (q (q (q (ReplayFast.packedGroup 6 0x32c1074051820a0c4413b815d177e01441598cc680a30c4413b822702ba2efc18882a904ee397470e8051015e2efc1888d5101ce1dac2f0825b1fda1792028cf97162238fc12d8051095105761888277057205741568227823a02ba0aec27706220ae41538105034a10dc15e8cb1044e38d47cb81391a96039c0ae8df285730c4413b82b3823e02ba156ce15044a323a153ce5d044a331a152c141002200f477f813484ef09dc0f182e284ef190410d420f8782083c328426f96022bfc2d541ab88ae03fa0a8c151030903a60d580e904dd045e13b811685470b4c16d89108493216c16a881881ff03fc5968910838b07040e28fa70645082e22583b0838b1d3c0d081c481d30e041bc8e96813703a404d41c58ed2101a0d1c1c5016901b61028b89002f204400b8921173a220200bc86b12422322004c015004e01b400b82170ef2005401280271e3a160421885410011005e0138217002a01b42b2855d004a009c1058779002e3c742c082b509ca068c218837101ae0f9420a8009049211bc27b420b84162f9435982cf000503467a8852280db17b40a080a901a23d0c03642a188de217c2cd858d09e50a6e23785ee8097012c6f5838106ea3262146c0bd00150a1e78e8d9917260f12141c4cf0d8d09de2ea843c84e7029c14c426f99860dd4662422190da0884428404d964201341bb837d1d69099e0678d6e84c71684137425d8bda0966096817884af0ffc51e42538ffe248c07989f284a316041e4424781e6213a122c45510a1088642e822110e9090623083470e02100c3248de7070907d62b9834703e908ee3fb80f313d508ce310868e8457115c0fd41938966064a110c41b08ae0252103c20711020be446d420786060bdc44a4197868e065a044c1c10111080620d86de83ef07cc34783f903ed065e259864e832707cc0c9401b8036065a0ffc6670a9a1f8a0fdc41b0b0e0e720fccf1d091a0f2a0fbca7512a507d60fa854d0a9e2224260401b8d46006a0f5c64d0dd90796236838883bf17b40a080410799075e11380b8835b0d74228416b855e10ba087c0bb035902f601480bd04fa075205ec10f017a041c0e081730f5e04d4229858502d60cfc0eb80fd064505ae3178354821f077c08780bd0bde114c32181c70ff2068453883fb16d61ae4563410f82d627640878bff0d7a2b1a0ebc17317be0c4a0dbc0310acd02260818088817b002c01482d5036e116439384e3017906de16a858511ba30ac3e3416b8b1e1b6a088c4b3057103761458e38807f00fc06e844c81ff0b5451240dd807e163c0078610807f00fc0fc81d48157206443e87e1121900fe01f80ab0ffe003c4918305148225b42d182a3142d02ae055803f022203fc06e4111801e02f418284670fed03fe13e803f0156003c05e8467118a03fc0f9854d1f1503fe3fb8305118a07cc0c985a11451037623389c6815702ac34f80ab001e1f1c183827d110502ae13e80dd015634ac45840dd801e23e4055c34503ae16442a3877080eb044c53983e9092202ac271403f81ba01d401f81d480eb00a416a80dd02d601d4088846501fd05ae16a881c82230b6c40a40dd83ca03740e6846b022629cc1f481eb00890376007827d022203742c2816b036e211a088c2d5001e241c08888f883d7034420941e583f2077e14581d585b62cf2070c4b301c1072e0ba8f4b02f106fe18282f70f2906de3798164822311941a181108367167c50f41118ae2044435e85910a8e2c4a088c663022105b6233816c82fb1d442ed83050ced05de09681ca82db117c508416b88ca05960b2830506061eb20b2c87b060e1ef20b0c2390e8d02f62338b74810b02f404240b98aae02e20afc95706be25c209dc13b026e064408d41118e1e3cb2086c2d7136504064c089ab071e265a070c58904261a1c3f040c78f360bec413407787ce34b2033c6c71b32150a02cc19101d5008602c802102f901667468cc106f23a42022cbb50fe100861bf83711985003e0078045020a2ad40e181730f5e08cc098400f808a040400782810052011400781d500b2019c0058af713b2008403b833f065a0cc408680c702220d941a6816480ef00a400583110cb6075457b8a5b03d62802033c00f0052011427684e913ba002c4ec815f00ce0cfc03b80c78b72296c532873f02c2077a033c00f02be1424022802713ba00a402c82570016019c27684e9062215f432d8a5b02d628041a38bcf0b760f1419a8e8d01c2031c26382311cb105ae74a8e83068e06ca0afc027008a003c4ee802904ae002c03384ed02be0d440888165856e05dc14d813d14b625ec0b5868b05e205864a188d482bf002c188865b14b606dc5bf8e7e818f1b845ac8a5e80cf00a4276800b15ed003e01380590052011400780c702c20594033833f02be05b40df81c882db0c44757406780b201140b280c700ce05b20e4c22114b105b60148311001605b4575867e80cf011432d8059001e009c0b08165018e00a4452857318c625c44ec83471d9a1cfc03381de837f276403385951e2506ce4fd85bf12a105960228235156905860ff877682bf22942b9897113b2225c39f83f902be15cc1cf825d0f1d057e4ec8717073d031e02c80c7008a00a40058311145e2bdc086832d0cb619e42388eaa821b2de433f40c78052011402c800f001613ac57b83110afa) (ReplayFast.packedGroup 6 0x43410f8273062a00cc02f820b043e043413982930266302c16b82d303ea23ca019c2d705a600cc4798033007a1ebc0198cb505b637dc07a8123023e385c6bc831102b6398457b8437024e04fa07ac033007b0c441054033805232d416b82d3043e17b46a6803d0036049c097812d1b6e385c6bc817f01b602ec0b1803301e900f665a80cf043e32d42f68d4d05a60b6c2ef8141036600f470b81791af2058c3e241f583fa080c6b985c2821b073401481f505b604320fac2d7134a3c9c16b89a905ae26540e6817105ae262c397861b1515073616b82d3015623ca0d9c3290642048c10541718cfa3bea09ac46d003502ae055801b0269058672882af1b2502ae09a846f08da114c085821f05a605847938171121623ec1a3841d0852199c1fc8285015505c679382d31236162c23e841f05a605c40d9891d04260d7c7998673086a132c25b892c8367162c16983471b720d7c494417191fe24043978b831e65058609a846f05a6246c23684530216058423e8171097e240a0b8c13508da0b4c237891b02c2042c498847d0e76248a0b0c90f1216090447d4135843e075416989328217042c431813505a6245a09ac10b10c600a409a410b945a058451c8a2f1462003c48b810b02c228e400d846d14121bd44f14161801e2e3a09ac2d71331042e168899881db0a741f140e1848e207a04fc2a30491026e54183471599025e0458be280df025c392800f0e1201bc16b8748812f01bc1688748811f0edc328407188de006a037c0290e861c9403780710c61017645e80bd1175012e7088d31075a384a00dc0290096244c2cd801b005213b40258821003600a402581f512460d7c07082851105006e01481f50096244c02e808f1236006c496408f8096248c48981f5011e1bd4483405d805224c4025c09700ba0b1c51080ed0096115c22d89eb056e027a025c09701da166c02581f505be27ac11c809e809707d414e804b0216025c04d410b89660d1c5f9822a81db012c32c40979e521584025859b09da0b4c18d822080970aa42cd8f290aba190404b84ed0c162e4c4c9820501da14ec073804a81db03b47944097812e026e02e8a58812f0cfc2cd82d3012e13b4152859b09da3ca42ae89930e6607d4375810a812f07d4259833f00ba04d404b84c10d2a11cc2e78978812f0174169887703e609f4469405d8b360174305809b00ba0cfc0fa85f30382025c22d87ed060a285c25981b30c71025e04b85f3038204d40fa829d05a61fdc4338305148208cc0f9827d1189026e0b085f302c2025c02e833f03ea069404d82d310ce217420186170e32127a04dc1bb03ea3ca42ae86410af2003408d809b045e166a04dcb93067e14942d581cd02e2026a0e6c3bd081d05c61608dd318de0d7c263837703b6285a006c00d18cd05862cd860b00b9038e160821d1cdd027e12681cd0089025e02e859b049a0734305804480bb3ca42b0805d03ea04d43208097142e12cc18d89df08c20d1c56f84bc812f1494201845b06be006c04b8ed105d20b2415d8025016639d408d82c11bb1025e1af845b1b323acc18d82df068e295a02ec2a91e5207d4169805d0ac20c6c04b809f0bde0adc42e82cd0f46115c0b0409f807a0adc79e40979422083c520405d8a4a07d409a86410b3605c402e82e905920094059811b026e0b3c09c405d80ba027c1138097057a131c0108eff01c6361427d8d8e844f08bc279409f813e025c117821a813f0b042638dd318d20dfc6e24097812e027c1bf83791cc905c6320859b050605c410a83eb044e105202ec05d05ca3b6c764837319ed0b961728eb906f23362172c37106fe339202ec2e91b320b2415d80250166017408d82c11b9e37841bd8ddc859f070432c811485770ba4013821c856f08e42cd41f59e52158411382bb056e190417282cf060628645288a4503e6116c0fa831b13ed0b96320887105a60ada15dc2bb067e0adc09a864105ce0b9452842e7856e190418188ce85cb0b943aa88ce85cb0b940f988ce85cb1a54239829d05610aee13e82ba85c707042f942bb8b3619042798f290aba264a047c2bb1e52158418d859b039a023a16cc2d310e10b3e13e88ce844f09340e680450b3608e411342bb9e52158437f85e5033e093215bc0290c8224a2126c1cd0c82166c257824d0be505860e687730e8e1ebc15d41358c8204d4794856301e20adc0b08928826b0b640b080f10c8204d4165c80301e627da0b0c16105963ca4078856106ca277a0b0c2cf1aee0b2c0788f290ac205841b289eb05bf27fc00d89fc82c30b3c078816085b303c431f42cf85963ca42b180f1056e15841b282cd90a20b4c48342cb81e20b2c07982cd026a1fb2166cf290ac603c415b8135084a1bd412942cb9e52158c07882b712261bd4491416182c2166a152c1c10e9e17cc06782a4858f0b4c43b42bb8bda1b5a09ac74f038204d415cc19d062d0ace6378cf30892337a0b6c76502da01d400542ad84fa231a011cdb1098e374200ec11b00460074008872a854f299405e823c801b008c00e800d029109de2c18dc284132f247f28208844f11bc25884ab008a3c141a780110f15089666482251cc1083e37a89ea83e3239c5a8881a83db15dc1d0415d955e052e606837317f10406005810102960e1c1c7892a81cf07c443688cb03da248a065c17507c2)) (q (ReplayFast.packedGroup 6 0x15642aa801701ae080c1b68d9907ce009c03184130a72085c26e40638af615e401d8017013a080c03c8c3108e2035c78e87a9052a00ec00b836d040615e478e857b013a01e461884710f52156401383e71b32035c00f85550416084c2f4821717ca137200bc03b1e3a16a400b81ab03f1005e00b857b06a2015e0ad8c26802f00ec2bc857b0b5215f427c8e1b040a005c0fc8351008f01040b18ac4808300e42bc857b114e22bc45588ad04ee22a201dc0390af215ec2be803b0082011c601878d07020d446068c07074e13e423885251c3614dc249820518222dec0f383d7005e0212023c041007600e42bc857b0afa0ddc1b98c2717da13e41a88e1b074e08140f381d71701010601d82030066015a01dc039003e15e410f8057046a08bc0208b7b1732011c2a084ef16de131418e81d91a4e06f41d38b57017212a401d8ad30b8e09942da8223176d011e10f8057008208bc5cc857b0f1a052415e8bd11dfe0b0458f4041843e015c1178235007215e42bd85a906ee0de41b9806317022fb45cf8c2106a2052423883a7017201041a9804700da046c1608b2480db124c2be805f0af605ec0de8b5d095a077411081590229018e1b9837906ee087c02b82350072007c2bc857b0afa15045b78511063a349c1d380b9007609f45418615159a0394296405780be00e42bd814b06a20e9c08c83bf01722b8201cc5590aaa15ec2be825b0072051c1028005154208d41148b3305d2057201cc25b012a01b410f8057007200ec1b68f1d013a366400a84c500a629e45448a9b154619441d38aaf045e0a0c5468ab3064e1cd454880630c1d014e01d836d002a027406b821f0af215ec037805300f230c423884a1094e2b8461b8b69011a2eec0c0815900fe0c640a6407986fe2fe2029c36d002a0f9c06b85a9045e150436084d303f202340ac849301ae087c00f807900fe190c0e3860300a501e606b830906320a5a037c031005e2dda029cb4d05822c1a01dc0390076150439e8b6e80772b842d2815c807308e4116807900722b8401d808e807315e42bd85a917122b845d48c0d1836169402981d306562fe41b8803900dd01e611682390ab215541f38d991fa6137202bc06d00f2015c11c8c2680af01e404a806d0082096c0498aa718060de46138c21045e015a03cc09500da010412d807901260464036825b012a010403c8093045e03dc02bc57b0af211c4229806d04b602540208093019205bc588808d0ea6004411084ad024a015a110c4a3106105be036825b012a010404980c90ab215542bc857b0afa2bc423d81c505222b3454180ff09ca106c1a386fb054d03de06485790af615f410a81490ea604ec171816f0962011424a8368812703242d48f1d1a660f140488093002a010c17485d30af215ec578847101ee37e4274829680f316a43e180c500f23c740d5cd33078901e611682390ab215542708c0d047215e42bd85a90afa0dd46188471025a2bc413781c500f205de1af823c808315ec2d48ad902ee2b3c1a881f907922b4c197837706ae010453c417786fa2b8411c8a7880db025412d85790af601b40d58221019e182c2f681df159e2b645d6837b007e05dc56e422184b6025403681e70af215f4107c1631511079e2bd85a9002e2b641bb837d15a62b3c0fc8350802f15e42be80170af215f41bb837d0702079c0b18b7a83cf03242bc857b0b523c7469983c517e202440498471002a174c57841ab984e2b842f68119155e34cc0ad406d84b6080c0364095812a096c7a9406d8afa07540364127864e0db206dc471038a2bc2037cc3108e204b425084a7024e09bc61b8b691656060406d844900dd05b62bd85a9184e2abc1b78bf906a205245ed804104a102562d4807d0af608841a881f9044a0254133816d06ee06ac12f8b8904062e020d5cbc704062ef20b6ca9104be2a2204ac07d0af6088400f85790afa02542298679087206ac566409582da15e452d816d0af215ec4f0833f0af22d0c0f3809514d5079e2bc857b0afa2ca4482416d8af616141a8833f0b5215f40b6800b051a0a2c0f385910d7a1b0c33185c10a5e0fec20183c9041e092c53f422180fa16a4110822b03f2089c112422b84b615e42bd857d175a05b4146858508562d8c79b4227844201f42d48373044e0f34119825f178e08ac548423397122a24115c2390405089e1b8837304b615e42bd8bad007e089c12f8b8502ee2a22113cbc102ee2a42112cb7b04be2eda110cb7704be2eca109c06d1c360a62107c57b13d61ce4505420b8afa0752101c5791cad007e1018a07003d005e0ea80171701077e2d481de840715e42be861083fb15e42be88a283eb070c0e6c115009101b62bc857d00d906ce2bc851b0c0e30f20b1c1d5002d056e1be8bf8827f2a3454f84c71565008e0118ddc826711841a0411f8ab20b82037c06f0721043603785ac81eb01bc2a240ab90f200ce0e68033043e078a01eceff026100ce019810d043e13e4086821f006600f423685b6807b043401e82d7136200f416b898b007a043410f82a105ae267c01e82d70482269201ec03d05a600a4086893105a600a400d846f123604d416989230482241a01ec033021a087c27c4033807a0c4401e8033057a043410f86b7044900f601480aa806700cc02f800118162ea42af803300be087c60582050052) (ReplayFast.packedGroup 6 0x3c00f802902e2018c6d580511ac6367c0198839105a217442882c308aa106c6de812f18ca00b403e849d089d01f617a848108fe0c7c1b0863b04e2111460b80f480a3002c03c8063003e367c007803302e200a40958051048a217203cc033001e015c433407788a600fc09c40758016069402b800f006605c4014803f026203c4082807510a627ac063852680eb003c41c81a90f45018e02b801f00660b04085848700c6397a037c19902d21fe2036c00f03c5019e014831080af007c005803f0052217c2c6846f062200cc2ae8171001e0a8402b835108463a44660837907023a346cc8e8e80c7003c42e800f08fa219a01fc00f0305007e014800f003d002e00580628073192426c81d08017002c03a8081010a002c085803900fe022c201806d027a050c5be807880730a2c05d400b80c6019c042806305ee168c03e800b055200e413e806e8073168c2bb82f7053e0e8c239807d00160ac4068808f007e01da005c03900c6000c005407d81560bdc2d1813300f900e6049803880df00cc04f803f00dd00e6154809b0072025c0558577073e0fe4261834700f900e601c80ab03e6023c04b82a9013604cc04640538076014a043c73918463ba2023c0a90146011c04340b180660c445df814e81431ba450c409380c600cc13e8092813b381c77284751dc102567138e2508ea37a2033c02900cd01b622d838a808f06e40d1403f88ae149a001c071007e000c023800f00ce03cc03c403f807e01f2023c03f000600a40388033013a0252001c0f117c6071c02384ad02e601b47a88fcd000501b60788be3038e011c256803500820f040628166808f07140788047038e05cc5f180a1006a17b40708fd5016e07840c6821109fe01b2050c5ef094202c2023c0f1008e071c0b9819b0eda0ff41f780a11f4e000a050c1c702e6066c147803517c6015c04880111e71011e07881c702e600d45f184ad1776028400880470a06000a01fca7301e2044c01f869c81c30104064826d0529037667c80fb1905036e62e83771b450366168892881af116c1314051801e0142068c1f30155033650c880d10aa064c40c40cb81ce1b7205ec95702be318c4a488a480c7018c30840bb8066024a005c00b0fe902ae0058a5a80c7002c031409d8016038204dc00b040d025e0058b42812b002c3d04093801621e2047c00b1169023600588c28117002c5364085801625ea040c00b144501fe0058a4c80fb002c50040798016202a03bc00b117901be005884e80db002c5354067801624ca02ac923001e21b201dc28500ce042c0ac81c100da022c132806f00ee06140a8818d0076054c127852308ea0e647a88447056a0f3c11f80d904aa015424b8275021901de0e08067161e01b2037c1c11f9a0c8a036c5a717ba2f240ba40678ad2070413e867f04d208240ba403b96962c540014035836209f401d80350066108a01ac1b100760d4413e829b038e124c12d815906320a1427c8e2317f606bc02085ff1f3e09b46ac80bb010200d40158e45000a335a01cc0390552184201cc1c30ff2190c2f780b30342066401c80cb14e1018e00780aa80bb31ec23a8cce802b00541da4057802a179a029c0151de9011e00a85f0808300542d54039802a16ac32181c703961fe458a8fcd021603f4256812d01a1002e01c800a807f29cc0cf846b0ee500e616a80388077071c04b8bd50cb900e601480bd1245007e0198bbe802f00cc43b4015807615e400a8017045e17d200bc015002e010200ac03b007215e42be8015003e1b1c01f8c0d008e09f402e835f054e231a023c5790afa05dc07f403f807615e429b84ee803f005401d8017003e15e42bd803f04722a34023828905820af45408a970bc6090c2318a7f08e1011e00b85790af615f45418acd068e2a6c0a4801705820af45408eff152d00fe00a803b002e007c2ac85550af215ec2be84e116662abc5d483f5004a0cb47798bf9007e011c13e809a808f005c55780cf052e06ec16083231dfe2caa01fc0391c360a2c00581fc802b005c2ac8555007e011c5998aaf002a3cf201fc03b002e15e436384f5181a2abc2f6861d02d900ee00b85790afa014c01d84f5155e30f406781410026005410c82e91752303426381d514c900ee00b803b045e00fa01dc0530b5200ec11c805700ce018c0d94057807608e402980390af215f46068c3d1752131c11e82a7055900ee0318053002e15e42d48a6500760a1c09f4053802e00e42aa85790b5213140298057043e08d4117823909d2047c5598a89151a3c740e987351546183c7c980cd1522018c01d81f91a66099409383c480c700e42be800b051a09f4795405780a6011e00b85790afa080c27c8e1b040a083c2be82050af2033c13385ed03be011a029c0170ab2155426e8041828a2aba01dc0170af215ec01d403f845a2aba01dc351175a2a6a00bc03b0afa005c13e85790c2100ee01d85a91e3a00fc0fc8d33078a0db403e80170afa051c029403f802e087c01d8f1d0af215ec2d4857d06a2010411a822f05061b0401f8beb00ae131427780dd020100fe2bd8351007601043608e2d002e15e41be8bad184200fc06d800a80af2fb45bb8b9517fa030416240418af60d4401d804100ee015a020c57b06a201e400b80390af215f470d828b0082002c47888b5117a2d0c35740178076))) (q (q (ReplayFast.packedGroup 6 0x6c229838500be013c0008019000e36846e481a70952063c20785c71e0208bc0ec80151b9a36b46e78dc704f201ca003c00b003604840038d868033007c13e8005001e00a40a48dfb02620a2411787af1dfe1d4c00c402d805a002c031801b08a63024333840d07f200ac00b83830062002c33186830036114c224849a805b018c015801f04fa008c20188d303e62962001c00b00c6006c2298c090cc219b401580230052005c002800f005a00bc00184030262045417480db092e1c1c510402f8016018c00d84531812199c20683f90882007c13e8029002e001400783850706017c01781311432045439f804911762c6c0f6402d8016018c00d84531812199c20683f9003e09f400b8121005a0e0c017803194321cfc50b402f802e018c1af88cf03e62942016c00b00c6006c2298c090cc219b4079802b0046005c2018a21005e106c0d6402b801601ac01489eb002e006c229802a80470a2c00f40038016006c096801f0006008c145802c805f00bc1af8a62805f36e424b8d74805b007c13e802d005e0cfc52c800b000a018c00d84530052234c4ff880903e603b2017c02d14b200a44ff83471b1900b6005802900d6005c00d8453080627ac015ca451482065c50840238472007a001c01f0006100c1458010803f00cc42e8033005221440118033000a007c00586610cda199c21a841b0b1600cc00b80630036114c16c835f08a20b0472d886c8047002c019802a803f002c031801b08a6008a00bc00b145e3c9c00b800b145e00a4019801f005a019c428402d801600cc517802b80e2219a00fc00b145e00cc4364011800a018c01489ff01e62022001c003000a018c014823a800f002c002801b00220354253801f043e0a2c1b58415025e049409583cf07ce0fac016802b1b2a31646c88d6906e6164c6c58d810c52062413d8006805b002c008801b094e007c00281a507f6018c2bb8453001e09f40be89d9005a03cc4b087f6805b002c01480630aee006c229896113d500ae00580110036129c00f828b02560494097802d0b2600aa016c00b005a0dcc00f801101aa006c253828b082a0fac1e7800502560494517821f0052164c13e8f53005e35f46bd8d831ac618a413a818b000f17f4003402f857e0af46b28be11ac100b6005801101aa006c253801f051610541f3812b024a359c2c982bf1afd00ae62982bf18a9008e39c8a8f068e1e7200fc00b003600440028063006606fc3758029094e06941fd857708a625844f5885304021e6a008c0330016004414582851e4e1bac007800502fa033400280630f4620b414f800b00c6006c229800f0052039c1b388508023002c038801080331b6415e86fc8023063c3fc400983e60444466400583820024011806b081e0044011806b000a0024019801910ee007c0078205001608fc13585ae8033008c191828904fa3f3433d40118012004413e803b01c2002c00d8011005605e40908009004600d413e8159006600a41a8840f06320062015c00b002209f412e801a8023002c011801b0022031412c401180120c8c00882ea803321dc211801f00310046004802300d6103c191801100520d4400581c500d628bc10f815900c615dc00d831902ce0484015802d005e00c401b8b5f1a7238342f082ab03e6195c52c4037829a159c0c08dda805f33b46258c9d18da32340c0803712ba097c65d827f058232ba016c31906fa00b42e88c4f188608bc286402d8bae0ecc0168c9118ba08bc340402d818616f40bf8c708057018c18c80190056311c64b8cd5191200dc0c0849712ba043c0f98256805700b4017802b1a8100b6060837700ca17242e68f9f076600b46d08e1f1a6a0b0433482bb0096020a016c567102e373200cccd11c42372400c8e40802303240488011008600f2011c00b008e071419187f90332042c00d80fd025a01c4004818f016628bc0148023045e08740138bdb0caa00fa011c00b00360c8c3fc80fd025a06640ba8047145e02cc16480710012063c0e2802307720eec026804101421c140c384c70419008e005801b06461fe407e812d033205d40238a2f01660b240048be5033a01c40c781c5043e056418c87790b5e0f0c02680a100a6008c0168095036e0142029c05300ba1c741bb82c11b89014e1be836f19b611d463e404780a6002408482950dde105c02380f91e710026005805703d22c743a781c10112002202bc2850016015c3a784ed1e4e086c18b819d006600a4007820506a2108c0654057850a0bcc3a7828f1f4e180c005874f03820a14147828b1e4e086c007820500ae0ca4014842306a20c640988103012201bc04c4057801607043a7828b003617b409680df0ff100262d380091e7a0ae402b813080c7018c007892280d701c4005406380c60a2c00780331041018e005800f00e2246c0318067001e00a448340678016100c00d8453068e07aa031c00f1261015e00585af1f4e2c54037810b0caa148a028cebb08ea380201fc0dd014a0df404e402d995e0b046364029826a002a00fc40300d5007663482bf1985003e033802900ae003c01f80b1003a007c0c781b5168d007e028802d007e007c00e80b30592003c05684f30a1600a4058864480a3007400780291fd900b60058029001e3c9c139801d803a01b400f8063162e00b403a802d034a01da016c00b00f2) (ReplayFast.packedGroup 6 0x44000804b000a063c3f84005800201142554003801e012c1fd800109620022000c03f0096146c00080051f4e001c01f804b00160f9c00f800300860dc474f400b800200147d38007007e012c008837b0007010c00f8eac80030004025800f0006002600c840312620b4401840038012000400381a50006006424f80490d050026003800f00aa0142000c0051f4e001c059803f001e014402a8001001a2f6c08d821d015d00060e1803d000e000c0008347068608e40028007007e009410a8409139d00060e1800b001e00fc01e800700a201540028fa71d22002409180250001002e007800703ea04a40028fa7007e070c01280010041001e002803f0096003c00b800b1f4e016400980070ac20d940948051009e03a41b58116802701640028fa7001600f40078013026e121c1188051015e10ec3864013820e0132005c03d0016004c1c0803f002e00147d3805904c208c400e4013801600f401f8017000a012c007801106d63e9c02c82610462087400e837f00a2045c01582bf081216cc6e2400b807e005c00280b300b200da004c239026d00160258005001206f400585610aba0c6c2488a77004e18b2004c03d007e001400b80410096003c556848f0022002476b810b008e00ec16882dc8013016400b8377005a014401982b3025208dc085804702c10016020803f0096003c16480050012004c55681bd00a20d7c01b404992de042a01bcdd3057e00dc74c40138012003c025803f008200141648013005a038c6e9402d86be0142004c041007e012c0078a19005a000c1a38009155a004439c86670cca0fe4011803305fa0f52019c91b08062492004c03f1432003c025803d000600b41a38041000a0b240e181bd02aa00cc0088049025208dc00486e5016900261a880091b120abc7214049801e04dc0e682148067070c007804b007e000c20d802d068e01041fd836b0c9619241c2805f026e04540248dcb1d8a11241c140058592048c08e81910236003410a8aad038600146c480511d660d7c1658928800b0014001834700a60d7c016c02d0065014e1298d8e800b014c1a380048083003c020805108ae000c01581bd092229da028c0510075010601f804b001e0fec556800b0ac2015c50c804100a6017418d8005068e016a02eca1907f60cfc02dc1db0a26287a02bc04b155a002c2ae856100c2115c00180270635015622b800280a700ec168890a8083014c01d4027877a0102009c02700d2004a028c2d11225009600782e9004a045409d401397b6014400982150282085411c80be80a70b444874051819e029c06987f0808f11f400c404380860d1c0234001800202f2027c00102bd002e42f800a809b00040e7404b9aee002a023c0011149010e0008c62807f0e24005403d8b36002a01dc001132900e6000898a806f000418a4035800223ca019c001134100c600089b0805300044d2401588da002a008c0310006002c00d81e508da005c01482d1001e0044489892901de0d7c00a8018806300a4019800f05a220840058a2f00520b440198055001e00c401482d1126224a41a38b270e7d00c6005800100520b44019800f09da166c140845300aa244c59c8347083630a43a5402d85a22472014c001005e00b40148994805f002c000858d001e2cbc4d3402d80161904000802d135226944ca835f1da22e4c00b8ebf068e262a016c00b0002003c016858d0712217c0f8845b132900b601680010016265422b898b08b60de41af843f1336217c69081950ac203ac1b2812918d900b60058001132a115c4c58017005611a40ca80eb1ba2000415f8a7b1d2d00ae22d80188053002c000845308da262c4d283470e72199c2068ee9004700044d4401f80f60722008c0110f8d006e000800f134d006600780011632246a00bcb93066d0046000800b002207944d3401588b63b42008c9231252002c25980111262244c2c3846d002a246c42f856106be0c6c19f84bd0d160f642648513125900560008573122623cc06b810a8023002c000846d1aee269a004c8f507fe2492003ca6f00150016000898b001e2e9a001c001001e2e2a000c00b005201ac00081a5000627ac00d8453000a100c24f86530d090016014802313fe000e005801b000204ac097802900d60014229800f0006004400a800906860d1c5208253139e001c0ab81ee802b01ac5088067142d002639c80090ccd00460358017148a019c5284009881a0fe439f8ee908062902001c00b00360004095812f034a008c00f821f002e00140318453002220245318a5914420c1414e8589068e12cc02d841b07c60e7428e81f3017229f2000c00100060d1c015801f04fa001e014800500c6003c1298a170d121104465842b03d9000e00f827d005222dc4f98017005227dc0fb80628003008c014800113fe00a400089df001600ac20180010052007c13e800f000a059400b801b08a627dc774803913e500060158023000a0004404800508061fb40058017000a006c229808710050006005800100c6006c22980ec8003002c015801f04fa008c00b800500c6006c229800f00021ecc0b5866707f21034001835f0706100c40440038e7e1f9a000c00b00c6006c2298c090cce103433080f30056007c13e8023002e00b400185470a9615fc18780010806002452c4001801600ac011801f00d6)) (q (ReplayFast.packedGroup 1 0x65c4894005800600bc00780d8800700ec017800108a6003c011803500520a7425980150072106c1a3842903fe07ea000c01b000208e401e40018006) (ReplayFast.packedGroup 0 0x60b44002800108a6003c4918015120e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27830 : (runProg 6 (evenMask 217) (s27830,get4 s27830 0) p27830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h52 h54 h63 h64 h76 h87 h88 h93 h94 h100 h107 h109 h110 h114 h117 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s27830 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5047 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z904,(R (R Z5788 u63 63) u127 127),Z904,Z904⟩,⟨Z2044,Z6632,Z2044,Z2044⟩,⟨Z3471,Z7372,Z3471,Z3471⟩⟩,⟨⟨Z268,Z5206,Z268,Z268⟩,⟨(R u88 Z1221 88),Z5962,(R u88 Z1221 88),(R u88 Z1221 88)⟩,⟨Z2408,Z6776,Z2408,Z2408⟩,⟨Z3758,Z7656,Z3758,Z3758⟩⟩,⟨⟨Z476,Z5377,Z476,Z476⟩,⟨(R u62 Z1516 62),(R Z6164 u52 52),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2738,Z6885,Z2738,Z2738⟩,Z4180⟩,⟨⟨(R u7 Z714 7),Z5606,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1836 36),Z6382,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u57 Z3020 57),Z7142,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4704⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5087 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z972 28),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u121 Z2117 121),Z6674,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3568,Z7463,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z317 7),Z5244,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6004,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2485,Z6803,Z2485,Z2485⟩,⟨Z3824,Z7783,Z3824,Z3824⟩⟩,⟨⟨(R u76 Z576 76),(R Z5406 u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u88 Z1640 88),Z6208,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6905,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4264⟩,⟨⟨(R u71 Z751 71),(R Z5638 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6432,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7194,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4919⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5142 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1027,(R (R (R Z5842 u63 63) u114 114) u127 127),Z1027,Z1027⟩,⟨Z2200,Z6713,Z2200,Z2200⟩,⟨Z3644,Z7541,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z6040,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R Z2585 u54 54),Z6848,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3861,Z7809,Z3861,Z3861⟩⟩,⟨⟨Z606,(R Z5518 u93 93),Z606,Z606⟩,⟨(R u36 Z1715 36),Z6272,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u88 Z2923 88),Z6951,(R u88 Z2923 88),(R u88 Z2923 88)⟩,(R (R (R Z4418 u63 63) u93 93) u127 127)⟩,⟨⟨(R u76 Z796 76),(R Z5730 u109 109),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1966,Z6478,Z1966,Z1966⟩,⟨Z3335,(R Z7263 u52 52),Z3335,Z3335⟩,(R Z4946 u114 114)⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z5168 u109 109) u117 117),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u36 Z2253 36),Z6751,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3707,(R Z7603 u52 52),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z405 1),Z5342,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1409 28),(R Z6094 u52 52),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2663,Z6866,Z2663,Z2663⟩,⟨Z4082,(R Z7835 u52 52),Z4082,Z4082⟩⟩,⟨⟨Z657,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z657,Z657⟩,⟨Z1791,Z6332,Z1791,Z1791⟩,⟨(R u121 Z2956 121),Z7040,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4610 u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z5766 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),(R Z6594 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3385,Z7289,Z3385,Z3385⟩,(R Z5008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5055 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z914 u114 114),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z2058,Z6640,Z2058,Z2058⟩,⟨Z3493,(R Z7393 u52 52),Z3493,Z3493⟩⟩,⟨⟨Z291,(R (R Z5227 u93 93) u109 109),Z291,Z291⟩,⟨(R u88 Z1225 88),Z5974,(R u88 Z1225 88),(R u88 Z1225 88)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6785,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3763,(R Z7683 u52 52),Z3763,Z3763⟩⟩,⟨⟨(R u76 Z480 76),(R Z5383 u107 107),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1553,Z6176,Z1553,Z1553⟩,⟨(R u126 Z2812 126),Z6889,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4187 u63 63) u127 127)⟩,⟨⟨(R u7 Z722 7),(R Z5611 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1873,(R Z6394 u52 52),Z1873,Z1873⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7148,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩,Z4722⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5109 u93 93) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z997 88),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u88 Z997 88),(R u88 Z997 88)⟩,⟨(R Z2157 u46 46),(R Z6683 u52 52),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3583,(R Z7488 u52 52),Z3583,Z3583⟩⟩,⟨⟨(R u71 Z322 71),(R Z5259 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1288,Z6012,Z1288,Z1288⟩,⟨(R (R Z2501 u110 110) u128 128),Z6810,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3829,Z7791,Z3829,Z3829⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5411 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u1 Z1666 1),Z6224,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),Z6919,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩,(R Z4380 u93 93)⟩,⟨⟨Z774,(R (R Z5646 u63 63) u127 127),Z774,Z774⟩,⟨Z1925,(R Z6442 u52 52),Z1925,Z1925⟩,⟨(R u126 Z3204 126),Z7210,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4924⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5152,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1044,Z1044⟩,⟨Z2207,Z6724,Z2207,Z2207⟩,⟨Z3653,Z7547,Z3653,Z3653⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z5301 u114 114),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u27 Z1353 27),Z6052,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R Z2634 u52 52),(R Z6854 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3868,Z7814,Z3868,Z3868⟩⟩,⟨⟨Z620,(R (R Z5538 u93 93) u117 117),Z620,Z620⟩,⟨(R u36 Z1728 36),Z6292,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u57 Z2939 57),Z6963,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u76 Z801 76),(R (R Z5739 u114 114) u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1974 u110 110),(R Z6488 u52 52),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3352,Z7267,Z3352,Z3352⟩,(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5180 u114 114),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u88 Z1114 88),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2280,Z6757,Z2280,Z2280⟩,⟨Z3713,Z7608,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z427 65),(R Z5346 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1459,Z6108,Z1459,Z1459⟩,⟨Z2699,(R Z6872 u52 52),Z2699,Z2699⟩,Z4114⟩,⟨⟨Z679,(R (R (R Z5571 u63 63) u93 93) u127 127),Z679,Z679⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6342 u52 52),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2960 121),Z7050,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4624 u109 109)⟩,⟨⟨(R u65 Z856 65),Z5772,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2012 71),Z6604,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3415,Z7302,Z3415,Z3415⟩,(R Z5026 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5071,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z922 27),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R Z2078 u100 100),Z6650,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3501,Z7415,Z3501,Z3501⟩⟩,⟨⟨Z296,(R (R Z5231 u93 93) u117 117),Z296,Z296⟩,⟨(R u88 (R Z1229 u87 87) 88),Z5982,(R u88 (R Z1229 u87 87) 88),(R u88 (R Z1229 u87 87) 88)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6791 u52 52),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3780,Z7772,Z3780,Z3780⟩⟩,⟨⟨Z485,(R Z5388 u107 107),Z485,Z485⟩,⟨(R (R (R (R Z1601 u87 87) u91 91) u93 93) u127 127),Z6184,(R (R (R (R Z1601 u87 87) u91 91) u93 93) u127 127),(R (R (R (R Z1601 u87 87) u91 91) u93 93) u127 127)⟩,⟨Z2825,Z6895,Z2825,Z2825⟩,(R Z4221 u109 109)⟩,⟨⟨(R u71 Z736 71),(R (R Z5619 u107 107) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1885,Z6414,Z1885,Z1885⟩,⟨(R (R Z3092 u52 52) u64 64),Z7155,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5118 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1006,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1006,Z1006⟩,⟨Z2177,(R Z6694 u52 52),Z2177,Z2177⟩,⟨Z3596,Z7495,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5267 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1313,(R Z6024 u52 52),Z1313,Z1313⟩,⟨(R (R Z2506 u110 110) u128 128),Z6814,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3835,Z7798,Z3835,Z3835⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z5416 u63 63) u127 127),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u65 Z1694 65),Z6236,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2905,Z6933,Z2905,Z2905⟩,(R (R Z4392 u93 93) u109 109)⟩,⟨⟨Z782,(R (R Z5651 u63 63) u127 127),Z782,Z782⟩,⟨(R (R Z1950 u46 46) u54 54),Z6460,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3320,Z7222,Z3320,Z3320⟩,(R Z4931 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5156 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R (R Z5856 u63 63) u114 114) u127 127),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2213,Z6730,Z2213,Z2213⟩,⟨Z3661,Z7561,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 (R u27 Z1395 27) 28),Z6072,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨Z2646,Z6858,Z2646,Z2646⟩,⟨Z3876,Z7823,Z3876,Z3876⟩⟩,⟨⟨(R Z646 u93 93),(R Z5549 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6304,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u57 Z2945 57),Z7005,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4554 u107 107)⟩,⟨⟨Z811,(R Z5743 u117 117),Z811,Z811⟩,⟨(R u7 Z1981 7),Z6574,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3372,Z7273,Z3372,Z3372⟩,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5186 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z5906,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6761,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3719,Z7615,Z3719,Z3719⟩⟩,⟨⟨Z440,Z5350,Z440,Z440⟩,⟨Z1470,Z6124,Z1470,Z1470⟩,⟨(R Z2714 u114 114),Z6877,(R Z2714 u114 114),(R Z2714 u114 114)⟩,(R Z4134 u93 93)⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5580 u63 63) u93 93) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1820 36),Z6352,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7069,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨Z879,(R Z5777 u114 114),Z879,Z879⟩,⟨(R u71 Z2019 71),Z6614,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3441,Z7325,Z3441,Z3441⟩,(R (R Z5032 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5079 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u87 87),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2083,Z6664,Z2083,Z2083⟩,⟨Z3519,Z7422,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z305 7),Z5237,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u88 (R Z1233 u87 87) 88),Z5996,(R u88 (R Z1233 u87 87) 88),(R u88 (R Z1233 u87 87) 88)⟩,⟨Z2472,Z6799,Z2472,Z2472⟩,⟨Z3789,Z7778,Z3789,Z3789⟩⟩,⟨⟨(R Z515 u12 12),Z5401,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1606,Z6200,Z1606,Z1606⟩,⟨Z2857,(R Z6899 u52 52),Z2857,Z2857⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1895,Z6422,Z1895,Z1895⟩,⟨(R Z3121 u92 92),Z7185,(R Z3121 u92 92),(R Z3121 u92 92)⟩,(R Z4913 u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5126 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1015 88),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u88 Z1015 88),(R u88 Z1015 88)⟩,⟨(R Z2188 u110 110),(R Z6704 u52 52),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3614,(R Z7499 u52 52),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5277 u107 107) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1339 u94 94),Z6030,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2547 121),Z6821,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3854,Z7802,Z3854,Z3854⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5514 u93 93),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u65 Z1701 65),Z6248,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u88 Z2914 88),Z6941,(R u88 Z2914 88),(R u88 Z2914 88)⟩,(R (R Z4400 u93 93) u114 114)⟩,⟨⟨Z787,Z5715,Z787,Z787⟩,⟨Z1957,Z6468,Z1957,Z1957⟩,⟨Z3324,Z7235,Z3324,Z3324⟩,(R Z4938 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5162 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z5861 u63 63) u114 114) u127 127),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2245,Z6745,Z2245,Z2245⟩,⟨Z3677,Z7597,Z3677,Z3677⟩⟩,⟨⟨Z387,(R (R Z5331 u93 93) u107 107),Z387,Z387⟩,⟨(R u28 (R u27 Z1401 27) 28),Z6082,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨Z2658,Z6862,Z2658,Z2658⟩,⟨Z3881,(R Z7828 u52 52),Z3881,Z3881⟩⟩,⟨⟨Z652,(R (R Z5559 u93 93) u109 109),Z652,Z652⟩,⟨(R Z1763 u114 114),Z6324,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 Z2951 121),(R Z7014 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z5754 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),Z6584,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3378,Z7283,Z3378,Z3378⟩,Z4984⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5192 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),Z5954,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2318 u46 46),Z6766,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3737,(R Z7625 u52 52),Z3737,Z3737⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5372 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u62 Z1509 62),Z6148,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z6881 u52 52),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,(R Z4166 u114 114)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5585 u63 63) u93 93) u127 127),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u36 Z1827 36),Z6372,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7105 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4672 u63 63) u127 127)⟩,⟨⟨Z890,(R Z5783 u117 117),Z890,Z890⟩,⟨Z2024,(R Z6622 u52 52),Z2024,Z2024⟩,⟨Z3454,Z7334,Z3454,Z3454⟩,(R Z5042 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5050 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,(R (R (R Z5790 u107 107) u109 109) u114 114),Z907,Z907⟩,⟨(R u36 Z2047 36),Z6634,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3472,(R Z7375 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z269,(R (R Z5207 u63 63) u127 127),Z269,Z269⟩,⟨(R u88 Z1222 88),Z5964,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R Z2425 u63 63),(R Z6777 u52 52),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3759,Z7659,Z3759,Z3759⟩⟩,⟨⟨(R u76 Z477 76),Z5379,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u62 Z1518 62),Z6168,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2740 u54 54),Z6886,(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z4182⟩,⟨⟨(R u7 Z716 7),(R Z5608 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6384,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u57 Z3021 57),Z7144,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5102 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,(R (R (R Z5816 u63 63) u107 107) u127 127),Z973,Z973⟩,⟨(R u121 Z2119 121),Z6676,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3570,(R Z7466 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z318 71),Z5245,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z6006,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2487,(R Z6804 u52 52),Z2487,Z2487⟩,⟨Z3826,Z7787,Z3826,Z3826⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5407 u63 63) u114 114) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6212,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6909,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨Z754,(R Z5641 u114 114),Z754,Z754⟩,⟨(R (R Z1922 u109 109) u117 117),Z6434,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7195,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4920 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5146,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1030,(R Z5843 u117 117),Z1030,Z1030⟩,⟨Z2202,Z6714,Z2202,Z2202⟩,⟨Z3645,Z7542,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z343 7),Z5296,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 (R u27 Z1350 27) 28),Z6044,(R u28 (R u27 Z1350 27) 28),(R u28 (R u27 Z1350 27) 28)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6849,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3862,(R Z7810 u52 52),Z3862,Z3862⟩⟩,⟨⟨Z609,(R (R (R Z5520 u63 63) u93 93) u127 127),Z609,Z609⟩,⟨(R u36 Z1723 36),Z6276,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2925 u128 128),Z6952,(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R (R (R Z4419 u63 63) u93 93) u127 127)⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1969,Z6480,Z1969,Z1969⟩,⟨Z3337,Z7264,Z3337,Z3337⟩,Z4947⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R (R Z5171 u63 63) u109 109) u127 127),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u88 Z1103 88),(R (R Z5867 u63 63) u127 127),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2254,Z6752,Z2254,Z2254⟩,⟨Z3708,Z7604,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z415 65),(R Z5343 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1412 28),(R Z6096 u52 52),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2664,(R Z6867 u52 52),Z2664,Z2664⟩,⟨(R Z4086 u107 107),(R Z7844 u52 52),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨Z663,(R (R Z5566 u93 93) u114 114),Z663,Z663⟩,⟨Z1803,Z6334,Z1803,Z1803⟩,⟨(R u121 Z2957 121),Z7044,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4614 u107 107)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),(R Z6596 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3386,(R Z7292 u52 52),Z3386,Z3386⟩,(R (R Z5011 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5056 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z915 u114 114),(R (R Z5796 u107 107) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z2070,Z6644,Z2070,Z2070⟩,⟨Z3495,Z7398,Z3495,Z3495⟩⟩,⟨⟨Z293,(R Z5228 u93 93),Z293,Z293⟩,⟨(R u88 Z1226 88),Z5976,(R u88 Z1226 88),(R u88 Z1226 88)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6786,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3775,Z7686,Z3775,Z3775⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5384 u107 107) u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u27 Z1554 27),Z6178,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u126 Z2813 126),Z6892,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4188 u63 63) u127 127)⟩,⟨⟨(R u7 Z723 7),(R (R Z5616 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1876,(R Z6396 u52 52),Z1876,Z1876⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7149,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩,Z4724⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5111 u93 93) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1000,(R (R Z5826 u109 109) u114 114),Z1000,Z1000⟩,⟨(R Z2159 u46 46),(R Z6684 u52 52),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3585,Z7489,Z3585,Z3585⟩⟩,⟨⟨(R u71 Z324 71),(R Z5262 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z1299 28),Z6016,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6811,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3830,(R Z7792 u52 52),Z3830,Z3830⟩⟩,⟨⟨(R u76 Z585 76),(R Z5413 u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u1 Z1672 1),(R Z6226 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z6920,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩,(R Z4382 u93 93)⟩,⟨⟨(R Z779 u12 12),(R Z5648 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1928,(R Z6444 u52 52),Z1928,Z1928⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z7218,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,Z4926⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5153 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R (R Z5851 u63 63) u127 127),Z1046,Z1046⟩,⟨Z2208,Z6726,Z2208,Z2208⟩,⟨Z3654,Z7548,Z3654,Z3654⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u27 Z1358 27),Z6056,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2637 u52 52),Z6855,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3873,(R Z7815 u52 52),Z3873,Z3873⟩⟩,⟨⟨Z621,(R Z5540 u93 93),Z621,Z621⟩,⟨Z1729,Z6296,Z1729,Z1729⟩,⟨(R u57 Z2940 57),Z6967,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4524 u109 109)⟩,⟨⟨(R u76 Z802 76),(R Z5740 u114 114),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1975 u110 110),Z6492,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3353,Z7268,Z3353,Z3353⟩,(R Z4969 u93 93)⟩⟩,⟨⟨⟨Z194,(R Z5181 u114 114),Z194,Z194⟩,⟨(R u88 Z1115 88),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R u76 Z2281 76),Z6758,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3715,Z7609,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z428 65),Z5347,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,Z6112,Z1461,Z1461⟩,⟨Z2701,Z6874,Z2701,Z2701⟩,Z4116⟩,⟨⟨Z680,(R (R Z5575 u93 93) u114 114),Z680,Z680⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6344 u52 52),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z2962 121),Z7055,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4633 u109 109) u117 117)⟩,⟨⟨Z864,(R (R Z5773 u63 63) u127 127),Z864,Z864⟩,⟨(R u71 Z2013 71),Z6606,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3422,Z7303,Z3422,Z3422⟩,(R Z5027 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5072 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z926 27),(R (R (R Z5803 u107 107) u114 114) u117 117),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R Z2079 u100 100),Z6652,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3505,Z7417,Z3505,Z3505⟩⟩,⟨⟨Z297,(R Z5232 u93 93),Z297,Z297⟩,⟨(R u88 (R Z1230 u87 87) 88),Z5984,(R u88 (R Z1230 u87 87) 88),(R u88 (R Z1230 u87 87) 88)⟩,⟨Z2454,Z6793,Z2454,Z2454⟩,⟨Z3782,(R Z7774 u52 52),Z3782,Z3782⟩⟩,⟨⟨Z486,(R (R (R Z5389 u63 63) u107 107) u127 127),Z486,Z486⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z6188,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2826,Z6896,Z2826,Z2826⟩,(R Z4224 u109 109)⟩,⟨⟨(R u71 Z739 71),(R Z5623 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1888,Z6416,Z1888,Z1888⟩,⟨Z3105,Z7167,Z3105,Z3105⟩,Z4904⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5120,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1008 88),(R (R Z5833 u109 109) u117 117),(R u88 Z1008 88),(R u88 Z1008 88)⟩,⟨(R Z2183 u110 110),(R Z6695 u52 52),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3609,Z7496,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z331 71),(R Z5271 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1322,Z6026,Z1322,Z1322⟩,⟨(R u57 Z2509 57),Z6815,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3837,Z7799,Z3837,Z3837⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5417 u63 63) u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1695 65),Z6240,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u88 Z2908 88),Z6937,(R u88 Z2908 88),(R u88 Z2908 88)⟩,(R Z4393 u93 93)⟩,⟨⟨(R Z783 u12 12),(R (R Z5652 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1951,Z6462,Z1951,Z1951⟩,⟨Z3321,Z7223,Z3321,Z3321⟩,Z4932⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5158 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5857 u114 114) u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2242,Z6731,Z2242,Z2242⟩,⟨Z3663,(R Z7562 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R (R Z5311 u63 63) u127 127),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u28 (R u27 Z1396 27) 28),Z6074,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨Z2647,Z6859,Z2647,Z2647⟩,⟨Z3877,Z7824,Z3877,Z3877⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z5550 u63 63) u93 93) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1760 u100 100),Z6316,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2948 57),Z7006,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4562⟩,⟨⟨(R u1 Z814 1),(R (R Z5746 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1984 7),Z6576,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3373,Z7274,Z3373,Z3373⟩,(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5188 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z5930,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2308,Z6763,Z2308,Z2308⟩,⟨Z3721,(R Z7621 u52 52),Z3721,Z3721⟩⟩,⟨⟨Z459,(R (R Z5351 u63 63) u127 127),Z459,Z459⟩,⟨Z1472,Z6136,Z1472,Z1472⟩,⟨(R (R Z2715 u100 100) u114 114),Z6878,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,(R Z4136 u93 93)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5582 u93 93) u117 117),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u36 Z1822 36),Z6356,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7073,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4660 u117 117)⟩,⟨⟨Z882,(R (R (R Z5778 u63 63) u114 114) u127 127),Z882,Z882⟩,⟨(R u71 Z2021 71),Z6615,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3443,Z7328,Z3443,Z3443⟩,(R (R (R Z5035 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5081,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z5811 u107 107) u117 117),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u57 Z2086 57),(R Z6666 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3521,Z7453,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z309 7),(R Z5241 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1235,Z5998,Z1235,Z1235⟩,⟨(R (R Z2475 u46 46) u64 64),Z6800,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3803,Z7779,Z3803,Z3803⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5402 u63 63) u127 127),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1609,Z6203,Z1609,Z1609⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6900,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4260 u93 93)⟩,⟨⟨(R u71 Z746 71),Z5633,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1897,Z6424,Z1897,Z1897⟩,⟨(R (R Z3123 u92 92) u128 128),Z7189,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,Z4914⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5138,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1020 u92 92),(R (R Z5839 u114 114) u117 117),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2194,Z6708,Z2194,Z2194⟩,⟨Z3618,Z7500,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5279 u107 107) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6031,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u121 Z2548 121),Z6824,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3858,Z7803,Z3858,Z3858⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z5515 u93 93) u114 114),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u65 Z1704 65),Z6260,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2916,Z6942,Z2916,Z2916⟩,(R Z4412 u93 93)⟩,⟨⟨(R u76 Z790 76),(R (R Z5716 u63 63) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1960,Z6472,Z1960,Z1960⟩,⟨Z3325,Z7258,Z3325,Z3325⟩,Z4939⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5163 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1076,Z1076⟩,⟨(R u36 Z2247 36),Z6748,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3679,Z7598,Z3679,Z3679⟩⟩,⟨⟨(R u1 Z389 1),(R Z5338 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 (R u27 Z1403 27) 28),Z6084,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨Z2660,Z6863,Z2660,Z2660⟩,⟨Z4050,Z7829,Z4050,Z4050⟩⟩,⟨⟨Z653,(R (R (R Z5560 u93 93) u109 109) u114 114),Z653,Z653⟩,⟨(R (R Z1764 u100 100) u114 114),Z6328,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z2953 121),Z7017,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4594 u107 107)⟩,⟨⟨(R u65 Z843 65),(R (R Z5757 u107 107) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),Z6586,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3380,Z7284,Z3380,Z3380⟩,(R Z4985 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5198,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),Z5956,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2401,Z6771,Z2401,Z2401⟩,⟨Z3741,(R Z7628 u52 52),Z3741,Z3741⟩⟩,⟨⟨(R u76 Z469 76),(R Z5373 u107 107),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u62 Z1510 62),Z6152,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2731,Z6882,Z2731,Z2731⟩,Z4170⟩,⟨⟨Z705,(R (R (R Z5586 u63 63) u93 93) u127 127),Z705,Z705⟩,⟨(R u36 Z1829 36),Z6374,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7109,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4674 u114 114)⟩,⟨⟨Z892,(R Z5784 u117 117),Z892,Z892⟩,⟨Z2030,(R Z6624 u52 52),Z2030,Z2030⟩,⟨Z3458,Z7362,Z3458,Z3458⟩,(R Z5044 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5052 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z912 u114 114),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z2049 36),Z6636,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3488,Z7383,Z3488,Z3488⟩⟩,⟨⟨Z270,(R Z5222 u93 93),Z270,Z270⟩,⟨(R u88 Z1223 88),Z5968,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R Z2427 u63 63),Z6778,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3761,(R Z7671 u52 52),Z3761,Z3761⟩⟩,⟨⟨(R u76 Z478 76),Z5380,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u62 Z1519 62),Z6172,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2741 u54 54),Z6887,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z4184⟩,⟨⟨(R u7 Z719 7),(R Z5609 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6386,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7145,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩,(R (R Z4708 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5107 u93 93) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z978 28),(R (R Z5819 u109 109) u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2136,Z6680,Z2136,Z2136⟩,⟨Z3581,Z7474,Z3581,Z3581⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5246 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1270 121),Z6008,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2489,Z6805,Z2489,Z2489⟩,⟨Z3827,(R Z7789 u52 52),Z3827,Z3827⟩⟩,⟨⟨(R u76 Z579 76),Z5409,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1659,Z6214,Z1659,Z1659⟩,⟨Z2878,Z6911,Z2878,Z2878⟩,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨Z758,(R (R (R Z5642 u63 63) u114 114) u127 127),Z758,Z758⟩,⟨(R (R Z1923 u109 109) u117 117),Z6436,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7207,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,Z4921⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5148 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R (R Z5846 u63 63) u127 127),Z1032,Z1032⟩,⟨Z2204,Z6718,Z2204,Z2204⟩,⟨Z3647,(R Z7544 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5297 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 (R u27 Z1351 27) 28),Z6046,(R u28 (R u27 Z1351 27) 28),(R u28 (R u27 Z1351 27) 28)⟩,⟨Z2613,Z6851,Z2613,Z2613⟩,⟨Z3863,Z7812,Z3863,Z3863⟩⟩,⟨⟨Z615,(R Z5532 u93 93),Z615,Z615⟩,⟨(R u36 Z1724 36),Z6284,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2933 57),Z6954,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R (R Z4420 u63 63) u93 93) u127 127)⟩,⟨⟨Z798,Z5736,Z798,Z798⟩,⟨(R Z1971 u110 110),Z6484,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3341,Z7265,Z3341,Z3341⟩,Z4950⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5174 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1105 88),(R (R Z5868 u63 63) u127 127),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u36 Z2256 36),Z6755,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3710,Z7605,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z418 65),(R Z5344 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z6100,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2665,Z6868,Z2665,Z2665⟩,⟨(R Z4108 u117 117),(R Z7846 u52 52),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z669,(R (R Z5568 u93 93) u117 117),Z669,Z669⟩,⟨(R (R Z1813 u100 100) u107 107),Z6338,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2958 121),Z7045,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩,⟨⟨(R u65 Z853 65),(R Z5768 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2007 71),Z6600,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3388,Z7294,Z3388,Z3388⟩,Z5018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5064 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z916 u114 114),(R (R Z5798 u107 107) u117 117),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z2072,(R Z6646 u52 52),Z2072,Z2072⟩,⟨Z3498,Z7406,Z3498,Z3498⟩⟩,⟨⟨Z294,(R (R Z5229 u93 93) u114 114),Z294,Z294⟩,⟨(R u88 Z1227 88),Z5978,(R u88 Z1227 88),(R u88 Z1227 88)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6788,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3776,Z7769,Z3776,Z3776⟩⟩,⟨⟨(R u76 Z482 76),(R Z5385 u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u27 Z1558 27),Z6180,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u126 Z2818 126),Z6893,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4216⟩,⟨⟨(R u7 Z725 7),(R (R Z5617 u107 107) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1877,Z6400,Z1877,Z1877⟩,⟨(R u121 Z3046 121),(R Z7150 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4728 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5114 u63 63) u93 93) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1002 88),(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),(R u88 Z1002 88),(R u88 Z1002 88)⟩,⟨(R Z2161 u46 46),Z6688,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3589,Z7493,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z326 71),(R Z5264 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z1300 28),Z6020,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6812,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3831,Z7793,Z3831,Z3831⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1689 65),(R Z6228 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2903 u24 24) u52 52) u64 64),Z6923,(R (R (R Z2903 u24 24) u52 52) u64 64),(R (R (R Z2903 u24 24) u52 52) u64 64)⟩,(R Z4384 u93 93)⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1931,Z6448,Z1931,Z1931⟩,⟨Z3318,Z7219,Z3318,Z3318⟩,Z4927⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5154,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1047,(R (R Z5852 u63 63) u127 127),Z1047,Z1047⟩,⟨Z2210,Z6728,Z2210,Z2210⟩,⟨Z3656,Z7557,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z365 71),Z5304,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u27 Z1359 27),Z6068,(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨Z2642,Z6856,Z2642,Z2642⟩,⟨Z3874,(R Z7817 u52 52),Z3874,Z3874⟩⟩,⟨⟨Z623,(R (R (R Z5541 u63 63) u93 93) u127 127),Z623,Z623⟩,⟨Z1743,Z6298,Z1743,Z1743⟩,⟨(R u57 Z2942 57),(R Z6969 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4528⟩,⟨⟨(R u76 Z803 76),(R Z5741 u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1976 u110 110),Z6569,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3355,Z7269,Z3355,Z3355⟩,(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5182 u63 63) u114 114) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u88 Z1118 88),(R (R Z5872 u63 63) u127 127),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u76 Z2284 76),Z6759,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3716,Z7613,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z430 65),(R Z5348 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1464,Z6116,Z1464,Z1464⟩,⟨Z2710,Z6875,Z2710,Z2710⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z683,(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),Z683,Z683⟩,⟨(R Z1817 u107 107),Z6348,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2963 121),Z7059,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4636 u109 109) u117 117)⟩,⟨⟨Z875,(R (R Z5775 u114 114) u117 117),Z875,Z875⟩,⟨(R u71 Z2016 71),Z6610,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3425,Z7307,Z3425,Z3425⟩,(R (R (R Z5028 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5077,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R (R Z5805 u107 107) u114 114),Z940,Z940⟩,⟨(R Z2081 u100 100),Z6656,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3506,Z7419,Z3506,Z3506⟩⟩,⟨⟨Z298,(R Z5233 u93 93),Z298,Z298⟩,⟨(R u88 (R Z1231 u87 87) 88),Z5993,(R u88 (R Z1231 u87 87) 88),(R u88 (R Z1231 u87 87) 88)⟩,⟨Z2459,Z6794,Z2459,Z2459⟩,⟨Z3783,Z7775,Z3783,Z3783⟩⟩,⟨⟨Z491,(R Z5395 u109 109),Z491,Z491⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),Z6198,(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨Z2829,Z6897,Z2829,Z2829⟩,Z4228⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1893,Z6418,Z1893,Z1893⟩,⟨(R (R Z3119 u92 92) u128 128),Z7171,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,(R Z4907 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5121 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1009 88),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u88 Z1009 88),(R u88 Z1009 88)⟩,⟨(R Z2185 u110 110),Z6700,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3610,Z7497,Z3610,Z3610⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5275,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6028,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u57 Z2512 57),(R Z6816 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3839,Z7800,Z3839,Z3839⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5511 u93 93),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u65 Z1698 65),Z6244,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2910,Z6938,Z2910,Z2910⟩,(R Z4396 u93 93)⟩,⟨⟨(R Z784 u12 12),(R Z5711 u114 114),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1953,Z6464,Z1953,Z1953⟩,⟨Z3322,Z7224,Z3322,Z3322⟩,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5159 u107 107) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5858 u114 114) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2243,Z6739,Z2243,Z2243⟩,⟨Z3666,(R Z7576 u52 52),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z5312 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 (R u27 Z1398 27) 28),Z6076,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨Z2649,Z6860,Z2649,Z2649⟩,⟨Z3878,(R Z7825 u52 52),Z3878,Z3878⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5557 u93 93) u107 107),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6320,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2949 121),Z7008,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4570⟩,⟨⟨(R u1 Z817 1),(R Z5748 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1986 7),Z6580,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3375,Z7275,Z3375,Z3375⟩,(R (R (R Z4978 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5189 u63 63) u117 117) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),Z5934,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2310,Z6764,Z2310,Z2310⟩,⟨Z3722,Z7623,Z3722,Z3722⟩⟩,⟨⟨(R Z461 u12 12),Z5368,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u62 Z1504 62),Z6140,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2716 u100 100) u114 114),(R Z6879 u52 52),(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z4150⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u36 Z1823 36),Z6368,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7075,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4666⟩,⟨⟨Z885,(R Z5779 u117 117),Z885,Z885⟩,⟨(R u71 Z2022 71),Z6616,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3445,Z7329,Z3445,Z3445⟩,Z5040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5082 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z5812 u107 107) u117 117),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u57 Z2089 57),(R Z6668 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3524,Z7457,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z314 7),Z5242,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6000,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6801,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3805,(R Z7780 u52 52),Z3805,Z3805⟩⟩,⟨⟨(R u76 Z573 76),(R Z5403 u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1612 28),Z6204,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6902,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,Z4261⟩,⟨⟨(R u71 Z748 71),Z5636,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1919 u109 109),Z6428,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z3124,Z7190,Z3124,Z3124⟩,(R Z4915 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5139 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z5840 u114 114),Z1023,Z1023⟩,⟨Z2196,(R Z6710 u52 52),Z2196,Z2196⟩,⟨Z3620,Z7531,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z338 7),(R Z5283 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 (R u27 Z1346 27) 28),Z6032,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6827 u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3859,(R Z7806 u52 52),Z3859,Z3859⟩⟩,⟨⟨Z599,(R Z5516 u93 93),Z599,Z599⟩,⟨Z1706,Z6264,Z1706,Z1706⟩,⟨(R u88 Z2917 88),(R Z6944 u52 52),(R u88 Z2917 88),(R u88 Z2917 88)⟩,(R Z4414 u93 93)⟩,⟨⟨(R u76 Z791 76),(R (R Z5717 u107 107) u109 109),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1962,Z6474,Z1962,Z1962⟩,⟨Z3326,Z7261,Z3326,Z3326⟩,Z4942⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5164 u63 63) u107 107) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1081,(R Z5863 u117 117),Z1081,Z1081⟩,⟨Z2248,Z6749,Z2248,Z2248⟩,⟨Z3689,Z7601,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1405 28),Z6086,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2661,Z6864,Z2661,Z2661⟩,⟨Z4056,(R Z7832 u52 52),Z4056,Z4056⟩⟩,⟨⟨Z654,(R (R (R Z5562 u93 93) u109 109) u117 117),Z654,Z654⟩,⟨Z1765,Z6330,Z1765,Z1765⟩,⟨(R u121 Z2954 121),Z7022,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4602 u107 107)⟩,⟨⟨(R u65 Z845 65),(R Z5759 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),Z6588,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3382,Z7286,Z3382,Z3382⟩,(R Z4987 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5199 u107 107),Z247,Z247⟩,⟨(R u88 Z1219 88),Z5959,(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨Z2402,Z6772,Z2402,Z2402⟩,⟨Z3754,(R Z7632 u52 52),Z3754,Z3754⟩⟩,⟨⟨(R u76 Z470 76),Z5375,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 Z1513 62),Z6160,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2732,(R Z6883 u52 52),Z2732,Z2732⟩,Z4172⟩,⟨⟨(R u7 Z707 7),Z5598,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1831 36),Z6376,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7137,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4686 u114 114)⟩,⟨⟨Z895,(R (R (R Z5785 u63 63) u117 117) u127 127),Z895,Z895⟩,⟨(R u36 Z2041 36),Z6626,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3469,Z7366,Z3469,Z3469⟩,(R Z5045 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u114 114),(R (R Z5794 u107 107) u109 109),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z2054,Z6638,Z2054,Z2054⟩,⟨Z3489,(R Z7390 u52 52),Z3489,Z3489⟩⟩,⟨⟨Z288,(R Z5225 u93 93),Z288,Z288⟩,⟨(R u88 Z1224 88),Z5972,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6780,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3762,(R Z7680 u52 52),Z3762,Z3762⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5381 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 Z1520 62),Z6174,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2744 u54 54),Z6888,(R Z2744 u54 54),(R Z2744 u54 54)⟩,(R (R Z4186 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),Z5610,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1871,Z6392,Z1871,Z1871⟩,⟨(R u57 Z3032 57),Z7147,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4720 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5108 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z984 28),(R Z5821 u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2145,(R Z6682 u52 52),Z2145,Z2145⟩,⟨Z3582,Z7480,Z3582,Z3582⟩⟩,⟨⟨(R u71 Z320 71),Z5258,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1271 121),Z6010,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2498,Z6806,Z2498,Z2498⟩,⟨Z3828,Z7790,Z3828,Z3828⟩⟩,⟨⟨(R u76 Z581 76),Z5410,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1663 1),Z6216,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6912,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4312 u63 63) u127 127)⟩,⟨⟨Z773,Z5645,Z773,Z773⟩,⟨Z1924,Z6440,Z1924,Z1924⟩,⟨(R u126 Z3197 126),Z7208,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5151 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,(R Z5848 u117 117),Z1038,Z1038⟩,⟨Z2206,Z6723,Z2206,Z2206⟩,⟨Z3651,Z7545,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z362 71),(R Z5298 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u27 Z1352 27),Z6048,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2632,Z6852,Z2632,Z2632⟩,⟨Z3866,(R Z7813 u52 52),Z3866,Z3866⟩⟩,⟨⟨Z618,(R (R Z5536 u93 93) u114 114),Z618,Z618⟩,⟨(R u36 Z1726 36),(R Z6288 u52 52),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z2938 57),Z6959,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z800,(R (R Z5737 u63 63) u127 127),Z800,Z800⟩,⟨(R Z1972 u110 110),(R Z6486 u52 52),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3351,Z7266,Z3351,Z3351⟩,(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z5177 u63 63) u127 127),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u88 Z1106 88),(R Z5869 u117 117),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u36 Z2259 36),Z6756,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3712,Z7607,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z424 65),Z5345,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1450,Z6104,Z1450,Z1450⟩,⟨Z2697,Z6869,Z2697,Z2697⟩,⟨Z4110,Z7847,Z4110,Z4110⟩⟩,⟨⟨(R Z678 u46 46),(R Z5570 u93 93),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1814 u100 100),Z6340,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2959 121),Z7046,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R Z4620 u63 63) u107 107) u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z5770 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2010 71),Z6602,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3413,Z7298,Z3413,Z3413⟩,(R (R Z5023 u107 107) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5069 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z919 27),(R Z5800 u107 107),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨(R Z2077 u100 100),(R Z6648 u52 52),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3500,Z7411,Z3500,Z3500⟩⟩,⟨⟨Z295,(R Z5230 u93 93),Z295,Z295⟩,⟨(R u88 Z1228 88),Z5980,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6789,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3778,Z7771,Z3778,Z3778⟩⟩,⟨⟨Z483,(R Z5387 u107 107),Z483,Z483⟩,⟨(R Z1577 u63 63),Z6182,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6894,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,(R Z4218 u107 107)⟩,⟨⟨(R u71 Z733 71),(R Z5618 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1879,Z6404,Z1879,Z1879⟩,⟨Z3071,Z7154,Z3071,Z3071⟩,(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5117,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1003 88),(R (R Z5828 u109 109) u117 117),(R u88 Z1003 88),(R u88 Z1003 88)⟩,⟨(R Z2162 u46 46),Z6690,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3593,Z7494,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z327 71),Z5266,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z1302 28),(R Z6022 u52 52),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2505 u128 128),Z6813,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3833,(R Z7796 u52 52),Z3833,Z3833⟩⟩,⟨⟨(R u76 Z590 76),Z5415,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1692 65),Z6232,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),Z6928,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩,(R (R Z4388 u93 93) u107 107)⟩,⟨⟨(R Z781 u12 12),Z5650,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1937,Z6457,Z1937,Z1937⟩,⟨Z3319,Z7220,Z3319,Z3319⟩,(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5155,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R (R Z5853 u114 114) u117 117),Z1049,Z1049⟩,⟨Z2212,(R Z6729 u52 52),Z2212,Z2212⟩,⟨Z3658,Z7560,Z3658,Z3658⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z5306 u63 63) u127 127),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u27 Z1360 27),Z6070,(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨Z2645,Z6857,Z2645,Z2645⟩,⟨Z3875,(R Z7821 u52 52),Z3875,Z3875⟩⟩,⟨⟨Z625,(R (R Z5545 u93 93) u114 114),Z625,Z625⟩,⟨Z1756,Z6300,Z1756,Z1756⟩,⟨(R u57 Z2943 57),Z7001,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4552 u63 63) u127 127)⟩,⟨⟨Z808,(R (R (R Z5742 u63 63) u114 114) u127 127),Z808,Z808⟩,⟨Z1977,Z6572,Z1977,Z1977⟩,⟨Z3357,Z7271,Z3357,Z3357⟩,(R (R Z4973 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5183 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),Z5902,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u76 Z2287 76),Z6760,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3718,Z7614,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z431 65),Z5349,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1469,Z6120,Z1469,Z1469⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z6876 u52 52),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z4126⟩,⟨⟨Z689,(R (R Z5577 u93 93) u117 117),Z689,Z689⟩,⟨(R u36 Z1819 36),Z6350,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u121 Z2964 121),Z7064,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨Z877,(R Z5776 u114 114),Z877,Z877⟩,⟨(R u71 Z2018 71),Z6611,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3427,Z7320,Z3427,Z3427⟩,(R Z5031 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5078,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R (R (R Z5806 u63 63) u107 107) u114 114) u127 127),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R Z2082 u100 100),Z6660,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3517,(R Z7421 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u88 (R Z1232 u87 87) 88),Z5994,(R u88 (R Z1232 u87 87) 88),(R u88 (R Z1232 u87 87) 88)⟩,⟨Z2463,Z6798,Z2463,Z2463⟩,⟨Z3784,Z7777,Z3784,Z3784⟩⟩,⟨⟨Z493,(R (R (R Z5396 u63 63) u109 109) u127 127),Z493,Z493⟩,⟨(R (R (R (R Z1605 u87 87) u91 91) u93 93) u127 127),Z6199,(R (R (R (R Z1605 u87 87) u91 91) u93 93) u127 127),(R (R (R (R Z1605 u87 87) u91 91) u93 93) u127 127)⟩,⟨(R Z2850 u63 63),Z6898,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4246⟩,⟨⟨(R u71 Z742 71),(R Z5630 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1894,Z6420,Z1894,Z1894⟩,⟨(R (R Z3120 u92 92) u128 128),Z7175,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,Z4910⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5125,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1012,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1012,Z1012⟩,⟨(R Z2187 u110 110),(R Z6702 u52 52),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3613,Z7498,Z3613,Z3613⟩⟩,⟨⟨Z334,(R (R Z5276 u63 63) u127 127),Z334,Z334⟩,⟨(R (R Z1337 u92 92) u94 94),Z6029,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u57 Z2518 57),Z6817,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3840,(R Z7801 u52 52),Z3840,Z3840⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5513 u93 93) u109 109),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u65 Z1700 65),Z6245,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u88 Z2911 88),Z6939,(R u88 Z2911 88),(R u88 Z2911 88)⟩,(R (R Z4398 u93 93) u114 114)⟩,⟨⟨(R u76 Z785 76),(R Z5713 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1954,Z6466,Z1954,Z1954⟩,⟨Z3323,(R Z7225 u52 52),Z3323,Z3323⟩,Z4935⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5161 u107 107) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R (R Z5859 u63 63) u114 114) u117 117) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u36 Z2244 36),Z6741,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3675,Z7577,Z3675,Z3675⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R Z5327 u93 93),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u28 (R u27 Z1399 27) 28),Z6080,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2656,(R Z6861 u52 52),Z2656,Z2656⟩,⟨Z3879,Z7827,Z3879,Z3879⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R (R Z5558 u63 63) u93 93) u107 107) u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6322,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 Z2950 121),Z7011,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4582⟩,⟨⟨(R u1 Z823 1),(R (R Z5752 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1987 7),Z6581,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3376,Z7278,Z3376,Z3376⟩,Z4981⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5191 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),Z5950,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2316 u46 46),Z6765,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3735,Z7624,Z3735,Z3735⟩⟩,⟨⟨(R Z462 u12 12),Z5371,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u62 Z1507 62),Z6144,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2717 u100 100),Z6880,(R Z2717 u100 100),(R Z2717 u100 100)⟩,(R Z4154 u107 107)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5584 u93 93),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u36 Z1825 36),Z6370,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7078,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4670 u63 63) u127 127)⟩,⟨⟨Z888,(R (R Z5782 u63 63) u127 127),Z888,Z888⟩,⟨(R u71 Z2023 71),Z6620,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3446,(R Z7330 u52 52),Z3446,Z3446⟩,(R (R Z5041 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5086,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z970,Z970⟩,⟨(R u57 Z2095 57),Z6672,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3534,Z7461,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z316 7),(R Z5243 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),Z6002,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6802,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3823,Z7781,Z3823,Z3823⟩⟩,⟨⟨(R u76 Z574 76),(R Z5405 u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1630 u24 24) u64 64),Z6206,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6903,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,Z4263⟩,⟨⟨(R u71 Z749 71),(R (R Z5637 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1920 u117 117),Z6430,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7193,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4917 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5141,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,(R Z5841 u114 114),Z1025,Z1025⟩,⟨Z2198,(R Z6712 u52 52),Z2198,Z2198⟩,⟨Z3642,Z7535,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5288 u109 109) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z6036,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6828,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3860,Z7808,Z3860,Z3860⟩⟩,⟨⟨Z605,(R (R Z5517 u93 93) u117 117),Z605,Z605⟩,⟨Z1712,Z6268,Z1712,Z1712⟩,⟨(R u88 Z2920 88),Z6946,(R u88 Z2920 88),(R u88 Z2920 88)⟩,(R Z4416 u93 93)⟩,⟨⟨(R u76 Z795 76),(R Z5723 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1963,Z6476,Z1963,Z1963⟩,⟨Z3331,Z7262,Z3331,Z3331⟩,(R Z4943 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z5165 u109 109),Z141,Z141⟩,⟨Z1082,(R Z5864 u117 117),Z1082,Z1082⟩,⟨(R u36 Z2250 36),Z6750,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3696,Z7602,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z398 1),Z5341,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1407 28),Z6092,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2662,Z6865,Z2662,Z2662⟩,⟨(R Z4068 u93 93),Z7834,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨Z655,(R (R Z5564 u93 93) u109 109),Z655,Z655⟩,⟨(R u36 Z1773 36),Z6331,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z2955 121),(R Z7029 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4608 u107 107) u117 117)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),Z6592,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3384,(R Z7288 u52 52),Z3384,Z3384⟩,(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R Z5202 u114 114),Z267,Z267⟩,⟨(R u88 Z1220 88),Z5960,(R u88 Z1220 88),(R u88 Z1220 88)⟩,⟨Z2406,Z6774,Z2406,Z2406⟩,⟨Z3756,Z7652,Z3756,Z3756⟩⟩,⟨⟨Z472,(R Z5376 u114 114),Z472,Z472⟩,⟨(R u62 Z1515 62),(R Z6162 u52 52),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2735,Z6884,Z2735,Z2735⟩,(R Z4176 u117 117)⟩,⟨⟨(R u7 Z710 7),(R Z5599 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1833 36),Z6380,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z3018,Z7138,Z3018,Z3018⟩,(R (R (R Z4690 u63 63) u114 114) u127 127)⟩,⟨⟨Z901,(R (R Z5787 u63 63) u127 127),Z901,Z901⟩,⟨(R u36 Z2042 36),Z6628,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3470,Z7367,Z3470,Z3470⟩,(R (R (R Z5046 u63 63) u114 114) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27830 ok27830)
