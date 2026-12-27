import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s22866 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855401020266358947884) (lf 155653) (lf 155653)) (node (lf 58827831861283) (lf 1130488177992351752) (lf 58827831861283) (lf 58827831861283)) (node (lf 15101272277) (lf 972881979022819390) (lf 15101272277) (lf 15101272277)) (lf 3178833)) (node (node (lf 647185) (lf 1008905279691817012) (lf 647185) (lf 647185)) (node (lf 105015642742935) (lf 1130496975696117792) (lf 105015642742935) (lf 105015642742935)) (lf 1099004218327990436) (lf 837769590141796376)) (node (node (lf 5972893719) (lf 8855392020763685584954) (lf 5972893719) (lf 5972893719)) (node (lf 13758931139) (lf 1130534362850115672) (lf 13758931139) (lf 13758931139)) (lf 140753663541484) (lf 8264952078723155656732)) (node (node (lf 1351717) (lf 8855464092651374805076) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 8781370836397368541204) (lf 7449731143) (lf 7449731143)) (lf 7986733119) (lf 9150539916047970631720))) (node (node (node (lf 872488965) (lf 1035922479409578028) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 1130493675819008012) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832803997) (lf 1071964470836527172) (lf 14832803997) (lf 14832803997)) (lf 7114276875)) (node (node (lf 1812111379) (lf 8264979114614571089974) (lf 1812111379) (lf 1812111379)) (node (lf 8120606745) (lf 1130511269750145062) (lf 8120606745) (lf 8120606745)) (lf 135255434215590) (lf 954875276826345496)) (node (node (lf 10470252690) (lf 1080966172667363386) (lf 10470252690) (lf 10470252690)) (node (lf 8412670172895966150788) (lf 7969714090555602108424) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2056439) (lf 1116978477548650524)) (node (node (lf 99517413499013) (lf 1008923971389489238) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295916691) (lf 882787995705966614) (lf 14295916691) (lf 14295916691)) (lf 3293443) (lf 9150611973642008690728))) (node (node (node (lf 13221798021) (lf 837768493851426868) (lf 13221798021) (lf 13221798021)) (node (lf 3288703017) (lf 1130507970007253012) (lf 3288703017) (lf 3288703017)) (lf 53332689952801) (lf 92365016858648)) (node (node (lf 99516339626131) (lf 8855392018564662329398) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564735) (lf 1130534359763107882) (lf 1564735) (lf 1564735)) (lf 13282196226605860044840) (lf 117653784674328)) (node (node (lf 990879889489084564) (lf 1035940071327088716) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99740291233317385855918090) (lf 6493920523659648335884) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 974951) (lf 9150359772062875484200)) (node (node (lf 127004935774371) (lf 1035953265466703962) (lf 127004935774371) (lf 127004935774371)) (node (lf 9003002018649834291348) (lf 8781650066171335786528) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3178773) (lf 8855247897879028072492))) (node (node (node (lf 614411) (lf 8855392017465150701620) (lf 614411) (lf 614411)) (node (lf 1482805) (lf 1130534358420930582) (lf 1482805) (lf 1482805)) (lf 7181459491) (lf 1035922479140667416)) (node (node (lf 84023517438318590189256710) (lf 9150593966940080570422) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033746499) (lf 138001863196740) (lf 5033746499) (lf 5033746499)) (lf 62129856929895) (lf 1080987063388209176)) (node (node (lf 53328528777241) (lf 8265105231896812109908) (lf 53328528777241) (lf 53328528777241)) (node (lf 112713566560397) (lf 7969714092754625363980) (lf 112713566560397) (lf 112713566560397)) (lf 1153058410315284696) (lf 819747498272145448)) (node (node (lf 7046766629) (lf 9150621011627589025888) (lf 7046766629) (lf 7046766629)) (node (lf 53332287348821) (lf 7969849217236121141290) (lf 53332287348821) (lf 53332287348821)) (lf 3162411) (lf 918828888023990316)))) (node (node (node (node (lf 548875) (lf 1035922479141044268) (lf 548875) (lf 548875)) (node (lf 12550774955) (lf 1130500272620437512) (lf 12550774955) (lf 12550774955)) (node (lf 52232909905947) (lf 7969903271426765963326) (lf 52232909905947) (lf 52232909905947)) (lf 3318163)) (node (node (lf 9961593097067841011718) (lf 1026919678201331764) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 135252682399894) (lf 137999447359520) (lf 135252682399894) (lf 135252682399894)) (lf 61029942616103) (lf 1008906378532012056)) (node (node (lf 5972893717) (lf 1035930175722438714) (lf 5972893717) (lf 5972893717)) (node (lf 125907840311491) (lf 5460866824533992112136) (lf 125907840311491) (lf 125907840311491)) (lf 140753663541424) (lf 6863008536317934354460)) (node (node (lf 55528894341157) (lf 9150621005030519259220) (lf 55528894341157) (lf 55528894341157)) (node (lf 12396644407632502292496) (lf 8191093040436098662420) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 7919616062) (lf 1008898681950912552))) (node (node (node (lf 4630618117) (lf 9150666019036560490540) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693858444) (lf 1130507969470382092) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6510338139) (lf 756690501989793816)) (node (node (lf 14161191059) (lf 8855274924974350483510) (lf 14161191059) (lf 14161191059)) (node (lf 8120508441) (lf 1130525563401519142) (lf 8120508441) (lf 8120508441)) (lf 66527500755045) (lf 1026932871938015256)) (node (node (lf 1286173) (lf 954875277229064268) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 747672311913824264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2056403) (lf 8486529180390187106332)) (node (node (lf 8412526040113757855906) (lf 1026938369899003990) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 46734814781461) (lf 7010483408616565243930) (lf 46734814781461) (lf 46734814781461)) (lf 3227913) (lf 1116985074618548264))) (node (node (node (lf 581639) (lf 918833286070501428) (lf 581639) (lf 581639)) (node (lf 11216124826914660876304) (lf 1130525562193559572) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 53332220182560) (lf 92366090600472)) (node (node (lf 117108525670533) (lf 8486466144289054965814) (lf 117108525670533) (lf 117108525670533)) (node (lf 516127) (lf 1130514568956166192) (lf 516127) (lf 516127)) (lf 60480320979018) (lf 117654858416152)) (node (node (lf 2214846491) (lf 1008918473831350348) (lf 2214846491) (lf 2214846491)) (node (lf 13691871426) (lf 7453151215494289850380) (lf 13691871426) (lf 13691871426)) (lf 7986667575) (lf 810740297943646248)) (node (node (lf 15503646887) (lf 126450951569498) (lf 15503646887) (lf 15503646887)) (node (lf 52232641372183) (lf 792723701350400036) (lf 52232641372183) (lf 52232641372183)) (lf 3227927) (lf 7822239236948668891180))) (node (node (node (lf 81000833945388945089052676) (lf 8412679166894570913844) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 29140413874196) (lf 1130496975293464602) (lf 29140413874196) (lf 29140413874196)) (lf 15504007363) (lf 819754091852234776)) (node (node (lf 12215050386) (lf 1035927976967716918) (lf 12215050386) (lf 12215050386)) (node (lf 15235326147) (lf 138002265882694) (lf 15235326147) (lf 15235326147)) (lf 7449960527) (lf 1117018059967332376)) (node (node (lf 1835169) (lf 8855401042256591503444) (lf 1835169) (lf 1835169)) (node (lf 1062962225558880396) (lf 855760899712466956) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140754200461528) (lf 8412553059507934543912)) (node (node (lf 7046766601) (lf 1035953265735155812) (lf 7046766601) (lf 7046766601)) (node (lf 53332287348761) (lf 7969849220534656024624) (lf 53332287348761) (lf 53332287348761)) (lf 3244337) (lf 918828889097732140)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412724198492798189612) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 137997836746760) (lf 26941055131661) (lf 26941055131661)) (node (lf 51683154083866) (lf 104460584615998) (lf 51683154083866) (lf 51683154083866)) (lf 3285391)) (node (node (lf 2214731785) (lf 9150620987438333214772) (lf 2214731785) (lf 2214731785)) (node (lf 3691421721) (lf 1130507971080994852) (lf 3691421721) (lf 3691421721)) (lf 65428391780391) (lf 1080963973643681816)) (node (node (lf 1269787) (lf 8412724206189379584058) (lf 1269787) (lf 1269787)) (node (lf 13758931077) (lf 7969624018563054534664) (lf 13758931077) (lf 13758931077)) (lf 974899) (lf 837755299711893532)) (node (node (lf 99517413499043) (lf 1008923970718351446) (lf 99517413499043) (lf 99517413499043)) (node (lf 12396716473473078755344) (lf 720658410730946582) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 17248952545) (lf 1080956277062582312))) (node (node (node (lf 10000343173) (lf 8264961099116549947444) (lf 10000343173) (lf 10000343173)) (node (lf 1958065) (lf 1130534357749841932) (lf 1958065) (lf 1958065)) (lf 6510338079) (lf 1026906483658555416)) (node (node (lf 1220629) (lf 8265060179407863906358) (lf 1220629) (lf 1220629)) (node (lf 34088820293658) (lf 1130507971483648042) (lf 34088820293658) (lf 34088820293658)) (lf 66527500754985) (lf 963886874261880856)) (node (node (lf 18143888187405) (lf 8855392030659290234956) (lf 18143888187405) (lf 18143888187405)) (node (lf 1605768) (lf 7453367386077380771848) (lf 1605768) (lf 1605768)) (lf 2007269) (lf 9150620974244193681436)) (node (node (lf 8412526040113757855876) (lf 1080981565830152278) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 46734747664404) (lf 7969786161343779700768) (lf 46734747664404) (lf 46734747664404)) (lf 3244301) (lf 7527082324569524437036))) (node (node (node (lf 9739988966106397196292) (lf 8855355988668131672116) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 132503030833321) (lf 1130493676490096662) (lf 132503030833321) (lf 132503030833321)) (lf 1013431976714764448) (lf 819749693805658136)) (node (node (lf 954848892909928580) (lf 1008906378532306998) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819316918) (lf 138000521297968) (lf 12819316918) (lf 12819316918)) (lf 16175177957) (lf 125351037190168)) (node (node (lf 2080595991) (lf 8855464088253328293964) (lf 2080595991) (lf 2080595991)) (node (lf 1679437) (lf 8781316788803793485836) (lf 1679437) (lf 1679437)) (lf 16577781975) (lf 810740299017388072)) (node (node (lf 3288670247) (lf 136347495776346) (lf 3288670247) (lf 3288670247)) (node (lf 135804250415255) (lf 7969903257133114802212) (lf 135804250415255) (lf 135804250415255)) (lf 3244315) (lf 8412535047308448284716))) (node (node (node (lf 112711552966797) (lf 1008905279020679220) (lf 112711552966797) (lf 112711552966797)) (node (lf 134152566636692) (lf 137999044624410) (lf 134152566636692) (lf 134152566636692)) (lf 57731139264581) (lf 963869282075574296)) (node (node (lf 117659959222418) (lf 1116992771199942710) (lf 117659959222418) (lf 117659959222418)) (node (lf 1613893) (lf 138004682096710) (lf 1613893) (lf 1613893)) (lf 1974385) (lf 131948912394264)) (node (node (lf 2886000675) (lf 1080980466318393428) (lf 2886000675) (lf 2886000675)) (node (lf 5436465227) (lf 855760901994168332) (lf 5436465227) (lf 5436465227)) (lf 2056413) (lf 7822338313941447966760)) (node (node (lf 97318121808009) (lf 1117018059967381604) (lf 97318121808009) (lf 97318121808009)) (node (lf 66526426865689) (lf 8781650074967428808752) (lf 66526426865689) (lf 66526426865689)) (lf 3178821) (lf 8412670155297269645356)))) (node (node (node (node (lf 1335443) (lf 8486529189186280128556) (lf 1335443) (lf 1335443)) (node (lf 24741830492172) (lf 1130534357481406472) (lf 24741830492172) (lf 24741830492172)) (node (lf 15101305045) (lf 8781623061066245931070) (lf 15101305045) (lf 15101305045)) (lf 3219847)) (node (node (lf 5436088337) (lf 7527109351664846848054) (lf 5436088337) (lf 5436088337)) (node (lf 991287) (lf 1130534359360454692) (lf 991287) (lf 991287)) (lf 135805726941351) (lf 102260621656088)) (node (node (lf 85232590831888008332066826) (lf 9150611983537613340730) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377247941) (lf 8191029983444245594120) (lf 125908377247941) (lf 125908377247941)) (lf 64877763379250) (lf 9150539909450900865052)) (node (node (lf 125905692598437) (lf 1080981565830021206) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107619411) (lf 8191210135125922136086) (lf 6107619411) (lf 6107619411)) (lf 3195139) (lf 8855446054063609479208))) (node (node (node (lf 11074117765) (lf 9150404814656219037748) (lf 11074117765) (lf 11074117765)) (node (lf 1564839) (lf 1130493676355878932) (lf 1564839) (lf 1564839)) (lf 1835231) (lf 819747494782369816)) (node (node (lf 46732801155093) (lf 954863182601158710) (lf 46732801155093) (lf 46732801155093)) (node (lf 137451705688234) (lf 138000118448170) (lf 137451705688234) (lf 137451705688234)) (lf 66528037642281) (lf 1035944469373550616)) (node (node (lf 88521223397517) (lf 963882477557563468) (lf 88521223397517) (lf 88521223397517)) (node (lf 1663051) (lf 5682263784414951669772) (lf 1663051) (lf 1663051)) (lf 991351) (lf 774711500924616744)) (node (node (lf 88859811120682653817520134) (lf 1035951066443415642) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9003002018649834406084) (lf 855771895499833376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244303) (lf 8264952087519248678956))) (node (node (node (lf 11275411588) (lf 8265096207105371308084) (lf 11275411588) (lf 11275411588)) (node (lf 3557187619) (lf 1130507970141470742) (lf 3557187619) (lf 3557187619)) (lf 1859683) (lf 963864884028997656)) (node (node (lf 954862087519248516) (lf 1116992771199811638) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4161142816) (lf 138001460625470) (lf 4161142816) (lf 4161142816)) (lf 15906676909) (lf 136347495645208)) (node (node (lf 6375596055) (lf 9150621000632472748108) (lf 6375596055) (lf 6375596055)) (node (lf 44535388872717) (lf 7010456379322219577356) (lf 44535388872717) (lf 44535388872717)) (lf 2039929) (lf 7527091329569755938856)) (node (node (lf 7046766631) (lf 8855464099248444571744) (lf 7046766631) (lf 7046766631)) (node (lf 1108004270019068054) (lf 7231979452087373643814) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3211559) (lf 8412553061706957799468))) (node (node (node (lf 112161730035853) (lf 1080962874132348980) (lf 112161730035853) (lf 112161730035853)) (node (lf 3691307031) (lf 137999044902938) (lf 3691307031) (lf 3691307031)) (lf 55531914428452) (lf 1035926877187244056)) (node (node (lf 48929945346069) (lf 7896161328929044070458) (lf 48929945346069) (lf 48929945346069)) (node (lf 46734412128261) (lf 138003205521488) (lf 46734412128261) (lf 46734412128261)) (lf 62129454063665) (lf 9150341751067296202780)) (node (node (lf 11476967587) (lf 1008922871877861460) (lf 11476967587) (lf 11476967587)) (node (lf 5302214727) (lf 6493974571253223391252) (lf 5302214727) (lf 5302214727)) (lf 1941725) (lf 7896161319033439420456)) (node (node (lf 96768366002312) (lf 9150666050922397696102) (lf 96768366002312) (lf 96768366002312)) (node (lf 136903762043093) (lf 8191237178713918963774) (lf 136903762043093) (lf 136903762043093)) (lf 3227975) (lf 963864884297777196))))) (node (node (node (node (node (lf 286725) (lf 9150548925446248644652) (lf 286725) (lf 286725)) (node (lf 10994520700901422022666) (lf 1130491476527284232) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 16711885013) (lf 999903577189695550) (lf 16711885013) (lf 16711885013)) (lf 3211601)) (node (node (lf 253963) (lf 8855446060660679245876) (lf 253963) (lf 253963)) (node (lf 135802505322647) (lf 1130500274231050272) (lf 135802505322647) (lf 135802505322647)) (lf 1099008066820014244) (lf 954863182198259736)) (node (node (lf 18143619751945) (lf 9150539925943575281722) (lf 18143619751945) (lf 18143619751945)) (node (lf 14295802051) (lf 138003608305758) (lf 14295802051) (lf 14295802051)) (lf 1153054011731837104) (lf 8412526031313100505116)) (node (node (lf 55528088969251) (lf 9150611997831264501844) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449862223) (lf 7231862348601457147924) (lf 7449862223) (lf 7449862223)) (lf 7449862207) (lf 8265105207707556298792))) (node (node (node (lf 1409359877) (lf 9150620983040286703660) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693907620) (lf 1130494775330652172) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14832738461) (lf 8191327257303536304202) (lf 14832738461) (lf 14832738461)) (lf 136347495645191)) (node (node (lf 1812127763) (lf 8412553067204515938358) (lf 1812127763) (lf 1812127763)) (node (lf 335897) (lf 137999849930790) (lf 335897) (lf 335897)) (lf 135255904018598) (lf 963882476215304216)) (node (node (lf 12483526811) (lf 1116994970223198266) (lf 12483526811) (lf 12483526811)) (node (lf 12027664488512300269574) (lf 8191075019440519381000) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2023651) (lf 8412724189696705167388)) (node (node (lf 125906229502117) (lf 8855446079352376918102) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430134467) (lf 909809593470238742) (lf 14430134467) (lf 14430134467)) (lf 3318163) (lf 8855473075661373751336))) (node (node (node (lf 73735) (lf 9150422829054728552500) (lf 73735) (lf 73735)) (node (lf 62125695672361) (lf 137998641971220) (lf 62125695672361) (lf 62125695672361)) (lf 53332622901328) (lf 1008898681950502936)) (node (node (lf 117108525670547) (lf 9150539923744552026166) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228341815) (lf 1130507971886301232) (lf 4228341815) (lf 4228341815)) (lf 61030076801099) (lf 1008923970718318616)) (node (node (lf 990879889489084556) (lf 112157300310092) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 99740291233317385788735498) (lf 7010429357724455305228) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 974935) (lf 6715425583125804515368)) (node (node (lf 12282306727) (lf 125351439925338) (lf 12282306727) (lf 12282306727)) (node (lf 1761367) (lf 1071944679627227168) (lf 1761367) (lf 1761367)) (lf 3195157) (lf 9150395803058917769260))) (node (node (node (lf 1155085) (lf 9150539922645040398388) (lf 1155085) (lf 1155085)) (node (lf 3557187621) (lf 1130491477735243802) (lf 3557187621) (lf 3557187621)) (lf 15504023779) (lf 94565113888792)) (node (node (lf 84023517546404981246148614) (lf 1026920777712959542) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 5570617411) (lf 138001863278660) (lf 5570617411) (lf 5570617411)) (lf 7584211051) (lf 1117015860944044056)) (node (node (lf 6509830173) (lf 8412679184486756958292) (lf 6509830173) (lf 6509830173)) (node (lf 130305886871693) (lf 8191075021639542636556) (lf 130305886871693) (lf 130305886871693)) (lf 140754200477940) (lf 8855256902879259574312)) (node (node (lf 3288670217) (lf 1080987063388291168) (lf 3288670217) (lf 3288670217)) (node (lf 66526426882133) (lf 8191210146121038413866) (lf 66526426882133) (lf 66526426882133)) (lf 3195179) (lf 8265060173910305767468)))) (node (node (node (node (lf 286739) (lf 94565114265644) (lf 286739) (lf 286739)) (node (lf 102266125508770) (lf 1130507969201946632) (lf 102266125508770) (lf 102266125508770)) (node (lf 52232909840411) (lf 909831585313407038) (lf 52232909840411) (lf 52232909840411)) (lf 3211625)) (node (node (lf 1140957193) (lf 9150611980239078457396) (lf 1140957193) (lf 1140957193)) (node (lf 135252212498582) (lf 1130534359092019232) (lf 135252212498582) (lf 135252212498582)) (lf 65427989127239) (lf 1026920777309929496)) (node (node (lf 2214797321) (lf 102261695660090) (lf 2214797321) (lf 2214797321)) (node (lf 125908377182403) (lf 7231754255613330292744) (lf 125908377182403) (lf 125908377182403)) (lf 140753663525040) (lf 819740901202378780)) (node (node (lf 88255274414891845003001860) (lf 1080980466318524500) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12396716465226540220432) (lf 7010483406417541988374) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 7382745150) (lf 1026913080728829992))) (node (node (node (lf 2483200005) (lf 7527091336166825705524) (lf 2483200005) (lf 2483200005)) (node (lf 1450155) (lf 1130514566540247052) (lf 1450155) (lf 1450155)) (lf 6510338135) (lf 774704900767711256)) (node (node (lf 10403111059) (lf 9150422830154240180278) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 137999850209318) (lf 34638576115739) (lf 34638576115739)) (lf 57731273498665) (lf 1035940071326973976)) (node (node (lf 18143888236565) (lf 8265096220299510841420) (lf 18143888236565) (lf 18143888236565)) (node (lf 14564237449) (lf 7969786148149640167432) (lf 14564237449) (lf 14564237449)) (lf 1859795) (lf 1026906484061798428)) (node (node (lf 8412490009117514285188) (lf 9150611998930776129622) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48384216547396) (lf 7969714100451206758426) (lf 48384216547396) (lf 48384216547396)) (lf 3293449) (lf 9150666016837537234984))) (node (node (node (lf 1122313) (lf 8265060178308352278580) (lf 1122313) (lf 1122313)) (node (lf 11879686313) (lf 1130534358286712852) (lf 11879686313) (lf 11879686313)) (lf 123710025179297) (lf 1080956277062172696)) (node (node (lf 117110136348821) (lf 963870382929657910) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228341815) (lf 138000521101360) (lf 4228341815) (lf 4228341815)) (lf 60480320978986) (lf 1080981565829988376)) (node (node (lf 2214846487) (lf 8855446073854818779212) (lf 2214846487) (lf 2214846487)) (node (lf 1671371) (lf 666609716033650700) (lf 1671371) (lf 1671371)) (lf 16712130791) (lf 8264952085320225423400)) (node (node (lf 1384489) (lf 1080990361923141722) (lf 1384489) (lf 1384489)) (node (lf 4353854988144777773078) (lf 855774093852000292) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3277079) (lf 7896026213243641315372))) (node (node (node (lf 81000834017446539126980612) (lf 963869283418030132) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16376045732) (lf 1130500273828397082) (lf 16376045732) (lf 16376045732)) (lf 15504007331) (lf 837768490630152216)) (node (node (lf 14362534034) (lf 8855473083357955145782) (lf 14362534034) (lf 14362534034)) (node (lf 14161633475) (lf 16844980294) (lf 14161633475) (lf 14161633475)) (lf 13503521126143666995278) (lf 126450951569432)) (node (node (lf 15033704604) (lf 9150548947436481200212) (lf 15033704604) (lf 15033704604)) (node (lf 1062970472097464460) (lf 7453340366678639755276) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2056379) (lf 8486340035802906968104)) (node (node (lf 97318121824421) (lf 8855473108646722584676) (lf 97318121824421) (lf 97318121824421)) (node (lf 66526426882073) (lf 8191210149419573297200) (lf 66526426882073) (lf 66526426882073)) (lf 3309873) (lf 8855355984270085161004)))) (node (node (node (node (lf 1204357) (lf 1008900881645305900) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 1130522262853320712) (lf 24741897609229) (lf 24741897609229)) (node (lf 51683154018330) (lf 1071961172301447230) (lf 51683154018330) (lf 51683154018330)) (lf 3309935)) (node (node (lf 3288473609) (lf 1080962874132480052) (lf 3288473609) (lf 3288473609)) (node (lf 8120623157) (lf 1130511269615927332) (lf 8120623157) (lf 8120623157)) (lf 61029808136231) (lf 1116992771199516696)) (node (node (lf 50031738724379) (lf 1008908578226700346) (lf 50031738724379) (lf 50031738724379)) (node (lf 15369674949) (lf 5903633718300100444168) (lf 15369674949) (lf 15369674949)) (lf 811091) (lf 918820093004709916)) (node (node (lf 125906229436579) (lf 1026938369496268886) (lf 125906229436579) (lf 125906229436579)) (node (lf 1728595) (lf 7969741119849947774998) (lf 1728595) (lf 1728595)) (lf 141303889133792) (lf 1116985074618417192))) (node (node (node (lf 11074084997) (lf 8486322028001467220020) (lf 11074084997) (lf 11074084997)) (node (lf 1400999) (lf 1130485979774369812) (lf 1400999) (lf 1400999)) (lf 6376087639) (lf 1035913683047514136)) (node (node (lf 46732801122323) (lf 8486421108292781178934) (lf 46732801122323) (lf 46732801122323)) (node (lf 34088820228122) (lf 1130511270018580522) (lf 34088820228122) (lf 34088820228122)) (lf 66528037642341) (lf 116554273030168)) (node (node (lf 17594132414484) (lf 9150539935839179931724) (lf 17594132414484) (lf 17594132414484)) (node (lf 14497120392) (lf 882780299124572168) (lf 14497120392) (lf 14497120392)) (lf 2007253) (lf 1116978477548781596)) (node (node (lf 1368103) (lf 1117010363385987158) (lf 1368103) (lf 1368103)) (node (lf 48384216432660) (lf 8191147090228696973344) (lf 48384216432660) (lf 48384216432660)) (lf 3293453) (lf 7822230229749414133804))) (node (node (node (lf 9740061023700435124228) (lf 9150503893848021368884) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131953275011240) (lf 1130494776001740822) (lf 131953275011240) (lf 131953275011240)) (lf 1153045214564941984) (lf 837764092583575576)) (node (node (lf 954862087519248530) (lf 1035927976699183158) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 516145) (lf 1130534360165761072) (lf 516145) (lf 516145)) (lf 16175177933) (lf 126450683035672)) (node (node (lf 4228112411) (lf 9150611993433217990732) (lf 4228112411) (lf 4228112411)) (node (lf 44535388921925) (lf 7231799293808627335180) (lf 44535388921925) (lf 44535388921925)) (lf 16577781943) (lf 8855247895680004816936)) (node (node (lf 26940786663433) (lf 1117024657037197402) (lf 26940786663433) (lf 26940786663433)) (node (lf 1108007568621101266) (lf 8781623046772594769956) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3277083) (lf 819749697295401004))) (node (node (node (lf 94568470126724) (lf 1026919677798596660) (lf 94568470126724) (lf 94568470126724)) (node (lf 1499191) (lf 1130514567479771162) (lf 1499191) (lf 1499191)) (lf 57731139018789) (lf 98962086723608)) (node (node (lf 18143619768341) (lf 9150666024534118629430) (lf 18143619768341) (lf 18143619768341)) (node (lf 46734412128323) (lf 138002265931850) (lf 46734412128323) (lf 46734412128323)) (lf 62129856913489) (lf 136347495776280)) (node (node (lf 3422904355) (lf 1117009263874228308) (lf 3422904355) (lf 3422904355)) (node (lf 5436465223) (lf 8191327223218675843084) (lf 5436465223) (lf 5436465223)) (lf 2105589) (lf 918826689000734760)) (node (node (lf 96768366002340) (lf 9150666049822886068324) (lf 96768366002340) (lf 96768366002340)) (node (lf 66526963769369) (lf 1071953475720249392) (lf 66526963769369) (lf 66526963769369)) (lf 3195205) (lf 954857686116761644)))) (node (node (node (node (lf 1597587) (lf 1026915280154820652) (lf 1597587) (lf 1597587)) (node (lf 26391299260428) (lf 1130484879725854732) (lf 26391299260428) (lf 26391299260428)) (node (lf 15101305037) (lf 999903577860980798) (lf 15101305037) (lf 15101305037)) (lf 94564040146951)) (node (node (lf 5436219409) (lf 7822257256844736544822) (lf 5436219409) (lf 5436219409)) (node (lf 434217) (lf 1130496976098770982) (lf 434217) (lf 434217)) (lf 135255904018658) (lf 1008908577555300376)) (node (node (lf 85232590957988797898440714) (lf 1035930175990972474) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 117111747289221) (lf 675614717875765256) (lf 117111747289221) (lf 117111747289221)) (lf 2023669) (lf 963856089278496796)) (node (node (lf 99517145063557) (lf 1117010363385856086) (lf 99517145063557) (lf 99517145063557)) (node (lf 6107586579) (lf 855766399552307222) (lf 6107586579) (lf 6107586579)) (lf 3219847) (lf 9150593959243499175976))) (node (node (node (lf 13221601413) (lf 837768492777685044) (lf 13221601413) (lf 13221601413)) (node (lf 1958055) (lf 1130494775867523092) (lf 1958055) (lf 1958055)) (lf 1827030) (lf 918826688060915736)) (node (node (lf 46732801187861) (lf 8265096208204882935862) (lf 46732801187861) (lf 46732801187861)) (node (lf 137451705688218) (lf 1130522265135022122) (lf 137451705688218) (lf 137451705688218)) (lf 13282196226605860044900) (lf 116555346771992)) (node (node (lf 86322065875085) (lf 8855401037858544992332) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979623499) (lf 6051198665889813790732) (lf 58829979623499) (lf 58829979623499)) (lf 8121147495) (lf 8412490009113151242280)) (node (node (lf 10847144912192706764806) (lf 123152416637018) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 9003002018649834406036) (lf 7969849211738563002400) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260687) (lf 8412526040109193527340))) (node (node (node (lf 106507) (lf 8412670159695316156468) (lf 106507) (lf 106507)) (node (lf 3557187603) (lf 137998776188950) (lf 3557187603) (lf 3557187603)) (lf 6913040483) (lf 94564040146968)) (node (node (lf 1237015) (lf 8412724203990356328502) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 1130525565012131902) (lf 1597507) (lf 1597507)) (lf 15906480301) (lf 1026943867054456856)) (node (node (lf 6375858207) (lf 1117004865827848268) (lf 6375858207) (lf 6375858207)) (node (lf 43985633099844) (lf 7969687071156861091852) (lf 43985633099844) (lf 43985633099844)) (lf 8121147497) (lf 7896026211044618059816)) (node (node (lf 57727112241161) (lf 9150612004428334268512) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108007568621101206) (lf 7969849215037097885734) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3227943) (lf 837764095804915756))) (node (node (node (lf 918828892453707908) (lf 1116991671688183860) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 34638307680295) (lf 1130534358689366042) (lf 34638307680295) (lf 34638307680295)) (lf 57181383196708) (lf 98963160465432)) (node (node (lf 18143619768329) (lf 954865381624414266) (lf 18143619768329) (lf 18143619768329)) (node (lf 55531042021381) (lf 138003608223824) (lf 55531042021381) (lf 55531042021381)) (lf 62129789796432) (lf 6641602571436743295004)) (node (node (lf 15235063971) (lf 8855446078252865290324) (lf 15235063971) (lf 15235063971)) (node (lf 6375989323) (lf 7010483405318030360596) (lf 6375989323) (lf 6375989323)) (lf 1153058959936815324) (lf 8265096200508301541416)) (node (node (lf 96768365985928) (lf 1117024657037197418) (lf 96768365985928) (lf 96768365985928)) (node (lf 15101272279) (lf 882809987549134910) (lf 15101272279) (lf 15101272279)) (lf 3293511) (lf 8265105209906579554348))))) (node (node (node (node (node (lf 548869) (lf 1008900880974168108) (lf 548869) (lf 548869)) (node (lf 10994736873683535806474) (lf 1130494775062216712) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16711950553) (lf 104460584534078) (lf 16711950553) (lf 16711950553)) (lf 3244369)) (node (node (lf 253959) (lf 9150593965840568942644) (lf 253959) (lf 253959)) (node (lf 104465886920854) (lf 1130507970812559392) (lf 104465886920854) (lf 104465886920854)) (lf 1892455) (lf 963870381587218456)) (node (node (lf 2214797333) (lf 8855401027962940342330) (lf 2214797333) (lf 2214797333)) (node (lf 15369543875) (lf 1130534363252768862) (lf 15369543875) (lf 15369543875)) (lf 132507124990128) (lf 810733701947621404)) (node (node (lf 55528357437477) (lf 1035944469642133588) (lf 55528357437477) (lf 55528357437477)) (node (lf 62128917192781) (lf 738671707447132180) (lf 62128917192781) (lf 62128917192781)) (lf 7919747166) (lf 8486466136592473571368))) (node (node (node (lf 4630585349) (lf 1080958476085968940) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693907596) (lf 1130496974353940492) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1826911) (lf 999917870841004112) (lf 1826911) (lf 1826911)) (lf 136347495645195)) (node (node (lf 10134659219) (lf 8486340043499488362550) (lf 10134659219) (lf 10134659219)) (node (lf 991273) (lf 1130514568285077542) (lf 991273) (lf 991273)) (lf 1108016365720846502) (lf 112156226453528)) (node (node (lf 102265051635858) (lf 9150666026733141884986) (lf 102265051635858) (lf 102265051635858)) (node (lf 12027736546106338197510) (lf 720650714149552136) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023635) (lf 1008892085552283676)) (node (node (lf 125906229436549) (lf 9150593984532266614870) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430134419) (lf 8781650060673777647638) (lf 14430134419) (lf 14430134419)) (lf 3178761) (lf 9150620980841263448104))) (node (node (node (lf 188423) (lf 7822338320538517733428) (lf 188423) (lf 188423)) (node (lf 7583703085) (lf 1130514567077117972) (lf 7583703085) (lf 7583703085)) (lf 53332622901280) (lf 1026913080728420376)) (node (node (lf 117110136283283) (lf 963870381855916086) (lf 117110136283283) (lf 117110136283283)) (node (lf 516155) (lf 1130511270421233712) (lf 516155) (lf 516155)) (lf 61030076604459) (lf 1026938369496236056)) (node (node (lf 990878240020267148) (lf 1117004865827717196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13691871426) (lf 7231790286609372577804) (lf 13691871426) (lf 13691871426)) (lf 974903) (lf 7822230227550390878248)) (node (node (lf 15503532199) (lf 1080989262411497562) (lf 15503532199) (lf 15503532199)) (node (lf 52232775721031) (lf 7010510435711887654948) (lf 52232775721031) (lf 52232775721031)) (lf 3227925) (lf 6863008545114027376684))) (node (node (node (lf 42334217805837) (lf 963869282344288308) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557187605) (lf 1130493676758532122) (lf 3557187605) (lf 3557187605)) (lf 15369789635) (lf 1080958476085461016)) (node (node (lf 84023517546408279781031942) (lf 8855464076158700388406) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624713411) (lf 1130525565414785092) (lf 13624713411) (lf 13624713411)) (lf 7584211047) (lf 1035953265466703896)) (node (node (lf 6509830169) (lf 8486466160781729382484) (lf 6509830169) (lf 6509830169)) (node (lf 1062970472097464516) (lf 720652913172807692) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1153058410315284696) (lf 9150404808059149271080)) (node (node (lf 7046832169) (lf 1117015860944126048) (lf 7046832169) (lf 7046832169)) (node (lf 48934106603545) (lf 855777394668585002) (lf 48934106603545) (lf 48934106603545)) (lf 3178801) (lf 8412634126500250615852)))) (node (node (node (node (lf 548883) (lf 1080958476085837868) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 137997836664840) (lf 1417261) (lf 1417261)) (node (lf 50033349713947) (lf 972881979022901310) (lf 50033349713947) (lf 50033349713947)) (lf 3228009)) (node (node (lf 3288473613) (lf 1035926877456089140) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974220062870) (lf 1130494776941264932) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 57731273252903) (lf 1035927976698888216)) (node (node (lf 5972959257) (lf 1080966172667232314) (lf 5972959257) (lf 5972959257)) (node (lf 14295867589) (lf 7453115184498247565320) (lf 14295867589) (lf 14295867589)) (lf 974947) (lf 9150404801462079504412)) (node (node (lf 99517145063587) (lf 1117009263874359380) (lf 99517145063587) (lf 99517145063587)) (node (lf 101553901350691461298487312) (lf 7969714098252183502870) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17249018097) (lf 1035920280117788712))) (node (node (node (lf 4630814725) (lf 7896026217641687826484) (lf 4630814725) (lf 4630814725)) (node (lf 1450151) (lf 137998105182220) (lf 1450151) (lf 1450151)) (lf 53332690001951) (lf 810733698323546136)) (node (node (lf 14161207443) (lf 7822338321638029361206) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 1130534359494672422) (lf 34638576050203) (lf 34638576050203)) (lf 66528037642343) (lf 1080976068271767576)) (node (node (lf 18143888236557) (lf 8486457149184428113996) (lf 18143888236557) (lf 18143888236557)) (node (lf 1769668) (lf 792708308187611144) (lf 1769668) (lf 1769668)) (lf 1126035163149254866) (lf 8855464061865049227292)) (node (node (lf 8412526037914533249156) (lf 1035945569153761366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48384216547348) (lf 7231979445490303877146) (lf 48384216547348) (lf 48384216547348)) (lf 3178765) (lf 6715425585324827770924))) (node (node (node (lf 22541666230281) (lf 8412634130898297126964) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686381) (lf 1130488178931875862) (lf 16174686381) (lf 16174686381)) (lf 141302345441441) (lf 1116985074618007576)) (node (node (lf 117110136283269) (lf 8855401025763917086774) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228341791) (lf 1130522265537675312) (lf 4228341791) (lf 4228341791)) (lf 60480320782378) (lf 1117010363385823256)) (node (node (lf 4228128799) (lf 9150593979034708475980) (lf 4228128799) (lf 4228128799)) (node (lf 13691871426) (lf 7969660049559096819724) (lf 13691871426) (lf 13691871426)) (lf 16712130775) (lf 8412526037910170271784)) (node (node (lf 2751782949) (lf 1117019159478976602) (lf 2751782949) (lf 2751782949)) (node (lf 119311441748119) (lf 855774096133701668) (lf 119311441748119) (lf 119311441748119)) (lf 3293463) (lf 819749696221659180))) (node (node (node (lf 95118293049477) (lf 8855401024664405458996) (lf 95118293049477) (lf 95118293049477)) (node (lf 16376045716) (lf 1130507970409906202) (lf 16376045716) (lf 16376045716)) (lf 1035953273856082082) (lf 918833285130780696)) (node (node (lf 117659959222418) (lf 9150620988537844842550) (lf 117659959222418) (lf 117659959222418)) (node (lf 15235375299) (lf 138003608223814) (lf 15235375299) (lf 15235375299)) (lf 16175194343) (lf 1080990361923141656)) (node (node (lf 1335331) (lf 1008922871206723668) (lf 1335331) (lf 1335331)) (node (lf 8707854107422429315212) (lf 7969849200743446724620) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2105595) (lf 837761896781660200)) (node (node (lf 92919941079177) (lf 9150621013826612281444) (lf 92919941079177) (lf 92919941079177)) (node (lf 66526963769429) (lf 8781505959779352690736) (lf 66526963769429) (lf 66526963769429)) (lf 3326257) (lf 9150503889449974857772)))) (node (node (node (node (lf 1335429) (lf 8855446056262632734764) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 1130525561388253192) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033282596890) (lf 8191327250706466537534) (lf 50033282596890) (lf 50033282596890)) (lf 3252619)) (node (node (lf 5435957257) (lf 1116991671688314932) (lf 5435957257) (lf 5435957257)) (node (lf 450601) (lf 137999715713060) (lf 450601) (lf 450601)) (lf 4353927054535982596134) (lf 954865381221548056)) (node (node (lf 50031738740763) (lf 9150593969139103825978) (lf 50031738740763) (lf 50031738740763)) (node (lf 14295801989) (lf 7010438362724686807048) (lf 14295801989) (lf 14295801989)) (lf 811059) (lf 8412670146501176623132)) (node (node (lf 99517413531813) (lf 1035945568885227606) (lf 99517413531813) (lf 99517413531813)) (node (lf 5839167571) (lf 855766397941694486) (lf 5839167571) (lf 5839167571)) (lf 3162371) (lf 8412724196293774934056))) (node (node (node (lf 13221568645) (lf 819754095341912116) (lf 13221568645) (lf 13221568645)) (node (lf 1564843) (lf 1130488178797658132) (lf 1564843) (lf 1564843)) (lf 6376087583) (lf 1116978477548142616)) (node (node (lf 29139004497941) (lf 9150503894947532996662) (lf 29139004497941) (lf 29139004497941)) (node (lf 32438948806682) (lf 138000118366250) (lf 32438948806682) (lf 32438948806682)) (lf 62129454227497) (lf 1008922871206674456)) (node (node (lf 17594132414476) (lf 963882476483821644) (lf 17594132414476) (lf 17594132414476)) (node (lf 1769608) (lf 909801896888844296) (lf 1769608) (lf 1769608)) (lf 2007221) (lf 9150666010240467468316)) (node (node (lf 10846928731713944436742) (lf 9150666042126304673878) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 117112149942421) (lf 792721502327144480) (lf 117112149942421) (lf 117112149942421)) (lf 3162383) (lf 7896017206044386557996))) (node (node (node (lf 9740061028098951421958) (lf 7896161325630509187124) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3691421747) (lf 1130496975025029142) (lf 3691421747) (lf 3691421747)) (lf 1153045214564909216) (lf 918828887084204056)) (node (node (lf 954862087049461892) (lf 100062672404534) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516129) (lf 138001460543550) (lf 516129) (lf 516129)) (lf 16175177901) (lf 7114276888)) (node (node (lf 6375596059) (lf 1035940071595622476) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921869) (lf 7453160222693544607756) (lf 44535388921869) (lf 44535388921869)) (lf 16577650871) (lf 9150395800859894513704)) (node (node (lf 57727649128487) (lf 8486529217773582450784) (lf 57727649128487) (lf 57727649128487)) (node (lf 999917878962176150) (lf 792724800862027814) (lf 999917878962176150) (lf 999917878962176150)) (lf 3195173) (lf 9150404810258172526636))) (node (node (node (lf 112160656171140) (lf 1035926877187555380) (lf 112160656171140) (lf 112160656171140)) (node (lf 4228309031) (lf 137999044706330) (lf 4228309031) (lf 4228309031)) (lf 57181383442500) (lf 1008905279020367896)) (node (node (lf 13745439023113) (lf 8486421110491804434490) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042021443) (lf 1130525565817438282) (lf 55531042021443) (lf 55531042021443)) (lf 62129856913457) (lf 1117024657037197336)) (node (node (lf 6644129827) (lf 8412724220483030745172) (lf 6644129827) (lf 6644129827)) (node (lf 6376005711) (lf 7010456383720266088468) (lf 6376005711) (lf 6376005711)) (lf 2105581) (lf 8265060171711282511912)) (node (node (lf 792726454291169416) (lf 1080990361923174502) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 123709622509781) (lf 882809985267433534) (lf 123709622509781) (lf 123709622509781)) (lf 3162439) (lf 8855392013067104190508)))) (node (node (node (node (lf 1597603) (lf 8855464070661142249516) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 1130485979237498892) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101304989) (lf 8781650082664010203198) (lf 15101304989) (lf 15101304989)) (lf 116555346771979)) (node (node (lf 1204243) (lf 7896044233139708969014) (lf 1204243) (lf 1204243)) (node (lf 434201) (lf 1130500274633703462) (lf 434201) (lf 434201)) (lf 1108016365720846502) (lf 1026922976333217816)) (node (node (lf 85232590957989897410068490) (lf 8855473085556978401338) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840311429) (lf 7969687068957837836296) (lf 125907840311429) (lf 125907840311429)) (lf 2056437) (lf 9150548916650155622428)) (node (node (lf 125906229469349) (lf 8412724221582542372950) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430150867) (lf 8781505945485701529622) (lf 14430150867) (lf 14430150867)) (lf 3252619) (lf 8486529186987256873000))) (node (node (node (lf 11074183301) (lf 8412553066105004310580) (lf 11074183301) (lf 11074183301)) (node (lf 1958079) (lf 1130496974890811412) (lf 1958079) (lf 1958079)) (lf 1843297) (lf 954855485616750616)) (node (node (lf 83417800140907063963435012) (lf 8412670160794827784246) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126004372998013082) (lf 1130525563669954602) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 13282160193960349040680) (lf 1080980466318344216)) (node (node (lf 121506572230805) (lf 9150548943038434689100) (lf 121506572230805) (lf 121506572230805)) (node (lf 58829979639883) (lf 6124985642184786214924) (lf 58829979639883) (lf 58829979639883)) (lf 8121147479) (lf 774711501998358568)) (node (node (lf 10847144912192639614982) (lf 1080987063388209242) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9002984002601856041108) (lf 8191210140623480274976) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293455) (lf 8486313016404165951532))) (node (node (node (lf 221195) (lf 8486457135990288580660) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 1130514567211335702) (lf 3959873587) (lf 3959873587)) (lf 7181475939) (lf 1008900880973791256)) (node (node (lf 47832447000599) (lf 1008906379203444790) (lf 47832447000599) (lf 47832447000599)) (node (lf 4765294659) (lf 138001460822078) (lf 4765294659) (lf 4765294659)) (lf 1080994217999302828) (lf 1035951066443415576)) (node (node (lf 1318945) (lf 9150666036628746534988) (lf 1318945) (lf 1318945)) (node (lf 42336164282380) (lf 6493974566855176880140) (lf 42336164282380) (lf 42336164282380)) (lf 8121032793) (lf 8264961092519480180776)) (node (node (lf 3288670245) (lf 1035951066711900256) (lf 3288670245) (lf 3288670245)) (node (lf 1108007568553951382) (lf 855775195645329446) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3260711) (lf 7822338316140471222316))) (node (node (node (lf 139271) (lf 8412724202890844700724) (lf 139271) (lf 139271)) (node (lf 34638307581975) (lf 1130493677161185312) (lf 34638307581975) (lf 34638307581975)) (lf 1099008066820260036) (lf 1080962874132037656)) (node (node (lf 2214797335) (lf 8412670162993851039802) (lf 2214797335) (lf 2214797335)) (node (lf 11953868503918561476612) (lf 16845176912) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 62129789796400) (lf 7822194192156302082076)) (node (node (lf 15235113123) (lf 9150593983432754987092) (lf 15235113123) (lf 15235113123)) (node (lf 7449731147) (lf 7969714097152671875092) (lf 7449731147) (lf 7449731147)) (lf 7986864223) (lf 954855487093506088)) (node (node (lf 1400875) (lf 1130480481410842632) (lf 1400875) (lf 1400875)) (node (lf 136904298930391) (lf 8781532989073698357310) (lf 136904298930391) (lf 136904298930391)) (lf 3195211) (lf 8412679162496524402732))))) (node (node (node (node (node (lf 286731) (lf 1026915279752085548) (lf 286731) (lf 286731)) (node (lf 10994736881380117200906) (lf 1130496974085505032) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1117015867454570708) (lf 1071961172301365310) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3342673)) (node (node (lf 647199) (lf 8486529193584326639668) (lf 647199) (lf 647199)) (node (lf 135252682399910) (lf 1130514567882424352) (lf 135252682399910) (lf 135252682399910)) (lf 61029942616135) (lf 100061598367768)) (node (node (lf 1677893641) (lf 9150548933142830039098) (lf 1677893641) (lf 1677893641)) (node (lf 117111747289283) (lf 138004682096744) (lf 117111747289283) (lf 117111747289283)) (lf 1153054011731837104) (lf 9150395794262824747036)) (node (node (lf 55528894308389) (lf 8855473099850629562452) (lf 55528894308389) (lf 55528894308389)) (node (lf 12396716473473078771788) (lf 738671708118220820) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 7919747134) (lf 9150548923247225389096))) (node (node (node (lf 1409392645) (lf 1116987273641803820) (lf 1409392645) (lf 1409392645)) (node (lf 1062944631225090188) (lf 1130500272888872972) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332690034775) (lf 999917871512141912) (lf 53332690034775) (lf 53332690034775)) (lf 1080990361923141643)) (node (node (lf 10403094675) (lf 837769593363054646) (lf 10403094675) (lf 10403094675)) (node (lf 991257) (lf 137999850012710) (lf 991257) (lf 991257)) (lf 62129454243941) (lf 1008918473160097816)) (node (node (lf 12483518610) (lf 7896161338824648720460) (lf 12483518610) (lf 12483518610)) (node (lf 12027736550504854511622) (lf 6494001586253917896712) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 2056419) (lf 9150593952646429409308)) (node (node (lf 6641602578041397330052) (lf 8486529212276024311894) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 963886882651390098) (lf 6493974574551758274586) (lf 963886882651390098) (lf 963886882651390098)) (lf 3211529) (lf 1080956277062713384))) (node (node (node (lf 319495) (lf 7896125296833490157620) (lf 319495) (lf 319495)) (node (lf 7583703081) (lf 137998642053140) (lf 7583703081) (lf 7583703081)) (lf 53332622835744) (lf 1035920280117379096)) (node (node (lf 99516339626117) (lf 8265105215404137693238) (lf 99516339626117) (lf 99516339626117)) (node (lf 516151) (lf 138000521019440) (lf 516151) (lf 516151)) (lf 58830516477995) (lf 1035945568885194776)) (node (node (lf 990879889489035404) (lf 8486511192379956658252) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13691871426) (lf 666609715362562060) (lf 13691871426) (lf 13691871426)) (lf 7986798647) (lf 7896017203845363302440)) (node (node (lf 127005875314855) (lf 1117018059967332442) (lf 127005875314855) (lf 127005875314855)) (node (lf 48934106488855) (lf 7969759141945038684196) (lf 48934106488855) (lf 48934106488855)) (lf 3162391) (lf 7527091331768779194412))) (node (node (node (lf 80999653353768227677749252) (lf 8265105214304626065460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557072917) (lf 1130494776270176282) (lf 3557072917) (lf 3557072917)) (lf 15369789603) (lf 1116987273641295896)) (node (node (lf 118209782145171) (lf 9150611981338590085174) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161584323) (lf 1130534361507938372) (lf 14161584323) (lf 14161584323)) (lf 7449960551) (lf 1080989262411497496)) (node (node (lf 1319068) (lf 963886875604074580) (lf 1319068) (lf 1319068)) (node (lf 990904631520952460) (lf 7231979437793722482700) (lf 990904631520952460) (lf 990904631520952460)) (lf 136905708437720) (lf 837761895707918376)) (node (node (lf 57727649128457) (lf 9150666047623862812768) (lf 57727649128457) (lf 57727649128457)) (node (lf 66526963769431) (lf 8781505956480817807402) (lf 66526963769431) (lf 66526963769431)) (lf 3211569) (lf 8486421102795223040044)))) (node (node (node (node (lf 548899) (lf 1116987273641672748) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 1130514566271811592) (lf 26941055131685) (lf 26941055131685)) (node (lf 51683154083914) (lf 999903577189777470) (lf 51683154083914) (lf 51683154083914)) (lf 3309929)) (node (node (lf 5435957261) (lf 8855473082258443518004) (lf 5435957261) (lf 5435957261)) (node (lf 450613) (lf 1130496975964553252) (lf 450613) (lf 450613)) (lf 61029808365607) (lf 100062672109592)) (node (node (lf 5972893705) (lf 1116994970223067194) (lf 5972893705) (lf 5972893705)) (node (lf 15369609413) (lf 630578719991365640) (lf 15369609413) (lf 15369609413)) (lf 974931) (lf 7527109337371195686940)) (node (node (lf 125905424130211) (lf 9150666041026793046100) (lf 125905424130211) (lf 125905424130211)) (node (lf 12396716473473078771728) (lf 8191075027137100775446) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 17249018081) (lf 92366091010088))) (node (node (node (lf 9463472261) (lf 819754094268170292) (lf 9463472261) (lf 9463472261)) (node (lf 1564849) (lf 137998105378828) (lf 1564849) (lf 1564849)) (lf 6510338127) (lf 963856087935844376)) (node (node (lf 14161240211) (lf 7896125297933001785398) (lf 14161240211) (lf 14161240211)) (node (lf 34088820293674) (lf 1130500274902138922) (lf 34088820293674) (lf 34088820293674)) (lf 62129454243881) (lf 1117004865827602456)) (node (node (lf 15944730714125) (lf 954875278302806092) (lf 15944730714125) (lf 15944730714125)) (node (lf 14497120392) (lf 7969849198544423469064) (lf 14497120392) (lf 14497120392)) (lf 2040053) (lf 1035913683316555804)) (node (node (lf 8412526040113556504708) (lf 9150621006130030886998) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 396363501956268052) (lf 7010555469509138186272) (lf 396363501956268052) (lf 396363501956268052)) (lf 3195149) (lf 6862999537914772619308))) (node (node (node (lf 79790579942186610048679940) (lf 918833287144243252) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16174686377) (lf 1130491477466808342) (lf 16174686377) (lf 16174686377)) (lf 1153045214564942040) (lf 810742494416699416)) (node (node (lf 810733704834072708) (lf 9150548930943806783542) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819325111) (lf 1130525564072607792) (lf 12819325111) (lf 12819325111)) (lf 58830449360938) (lf 123151745499160)) (node (node (lf 6375612447) (lf 8486529206778466173004) (lf 6375612447) (lf 6375612447)) (node (lf 1663170) (lf 666609717644263436) (lf 1663170) (lf 1663170)) (lf 16712130743) (lf 8486313014205142695976)) (node (node (lf 22542605918217) (lf 131948912394330) (lf 22542605918217) (lf 22542605918217)) (node (lf 122610110881943) (lf 8781505953182282924068) (lf 122610110881943) (lf 122610110881943)) (lf 3195163) (lf 8264961094718503436332))) (node (node (node (lf 112710479093893) (lf 9150548929844295155764) (lf 112710479093893) (lf 112710479093893)) (node (lf 134152566636692) (lf 1130511268944838682) (lf 134152566636692) (lf 134152566636692)) (lf 1876069) (lf 954862082686615576)) (node (node (lf 14362787991) (lf 1080963973644107830) (lf 14362787991) (lf 14362787991)) (node (lf 1017928978064244931) (lf 16845176902) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 16108085478) (lf 1117019159478976536)) (node (node (lf 2617548835) (lf 116555346821204) (lf 2617548835) (lf 2617548835)) (node (lf 1062970472097415308) (lf 8191210129628363997196) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2056429) (lf 9150422822457658785832)) (node (node (lf 97318121824393) (lf 1080989262411546724) (lf 97318121824393) (lf 97318121824393)) (node (lf 53332287332377) (lf 972874283515314224) (lf 53332287332377) (lf 53332287332377)) (lf 3350935) (lf 7896161321232462676012)))) (node (node (node (node (lf 1597573) (lf 9150593961442522431532) (lf 1597573) (lf 1597573)) (node (lf 26391299309604) (lf 137997836943368) (lf 26391299309604) (lf 26391299309604)) (node (lf 423388398255423514) (lf 972881980096708670) (lf 423388398255423514) (lf 423388398255423514)) (lf 3187075)) (node (node (lf 3288604689) (lf 9150666023434607001652) (lf 3288604689) (lf 3288604689)) (node (lf 450585) (lf 1130514568150859812) (lf 450585) (lf 450585)) (lf 131407143526567) (lf 963872580610506776)) (node (node (lf 85231410240267290920763402) (lf 8855464078357723643962) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15369543813) (lf 7969669054559328321544) (lf 15369543813) (lf 15369543813)) (lf 679987) (lf 954848890023739420)) (node (node (lf 95119098552453) (lf 117654858448982) (lf 95119098552453) (lf 95119098552453)) (node (lf 6107603027) (lf 7969849206241004863510) (lf 6107603027) (lf 6107603027)) (lf 3187075) (lf 1008898682622050344))) (node (node (node (lf 10000375941) (lf 8855256909476329340980) (lf 10000375941) (lf 10000375941)) (node (lf 1958059) (lf 1130491477332590612) (lf 1958059) (lf 1958059)) (lf 15034212566) (lf 810740295393411096)) (node (node (lf 46731190542357) (lf 7896161326730020814902) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911211163) (lf 1130514568553513002) (lf 105015911211163) (lf 105015911211163)) (lf 66527500738601) (lf 1026937269984591896)) (node (node (lf 88521223397525) (lf 8265105227498765598796) (lf 88521223397525) (lf 88521223397525)) (node (lf 14497120392) (lf 5534689831825006821388) (lf 14497120392) (lf 14497120392)) (lf 2023543) (lf 7527046293573482151976)) (node (node (lf 10847144904496058220550) (lf 1026943867054456922) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 119311307415701) (lf 7231979448788838760480) (lf 119311307415701) (lf 119311307415701)) (lf 3211535) (lf 810742496966901804))) (node (node (node (lf 11342520453) (lf 954862083089530932) (lf 11342520453) (lf 11342520453)) (node (lf 3959857203) (lf 1130500273559961622) (lf 3959857203) (lf 3959857203)) (lf 1153045214430691488) (lf 954857684640038936)) (node (node (lf 7822230220957683957892) (lf 1080963973643976758) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 401441) (lf 1130514569895690302) (lf 401441) (lf 401441)) (lf 15906676941) (lf 131948912263192)) (node (node (lf 4228112407) (lf 8855473095452583051340) (lf 4228112407) (lf 4228112407)) (node (lf 42336231399437) (lf 675616915288408076) (lf 42336231399437) (lf 42336231399437)) (lf 1117028512710705334) (lf 6863008542915004121128)) (node (node (lf 2751782921) (lf 1026943867457142880) (lf 2751782921) (lf 2751782921)) (node (lf 9076798002144061571222) (lf 8781442903887011250214) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162407) (lf 837764094731173932))) (node (node (node (lf 112161729912964) (lf 98963160776756) (lf 112161729912964) (lf 112161729912964)) (node (lf 4228309015) (lf 1130525562596212762) (lf 4228309015) (lf 4228309015)) (lf 57181383442468) (lf 1026919677798285336)) (node (node (lf 1677910037) (lf 9150503897146556252218) (lf 1677910037) (lf 1677910037)) (node (lf 55531042086981) (lf 1130534361910591562) (lf 55531042086981) (lf 55531042086981)) (lf 62129856716849) (lf 8264898035527627112476)) (node (node (lf 11208532131) (lf 8486511196778003169364) (lf 11208532131) (lf 11208532131)) (node (lf 7449747535) (lf 7969687075554907602964) (lf 7449747535) (lf 7449747535)) (lf 2105565) (lf 9150503887250951602216)) (node (node (lf 92919873962120) (lf 1117019159479009382) (lf 92919873962120) (lf 92919873962120)) (node (lf 14564384981) (lf 7969876249829001691198) (lf 14564384981) (lf 14564384981)) (lf 3211591) (lf 9150539918246993887276)))) (node (node (node (node (lf 106663500726404) (lf 9150611975841031946284) (lf 106663500726404) (lf 106663500726404)) (node (lf 95119232770189) (lf 1130488178260787212) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832804045) (lf 1071961172301643838) (lf 14832804045) (lf 14832804045)) (lf 1035945568885194763)) (node (node (lf 1543675923) (lf 837769592289312822) (lf 1543675923) (lf 1543675923)) (node (lf 991285) (lf 1130507971215212582) (lf 991285) (lf 991285)) (lf 130857387704486) (lf 1116994970222805016)) (node (node (lf 102814874558611) (lf 9150620990736868098106) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377182341) (lf 7010483398720960593928) (lf 125908377182341) (lf 125908377182341)) (lf 2007251) (lf 85769021243420)) (node (node (lf 125905424130181) (lf 8486511197877514797142) (lf 125905424130181) (lf 125905424130181)) (node (lf 14295916739) (lf 7453367393773962166294) (lf 14295916739) (lf 14295916739)) (lf 3285391) (lf 8855464068462118993960))) (node (node (node (lf 13221666949) (lf 8486340042399976734772) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 1130500273425743892) (lf 1450033) (lf 1450033)) (lf 53332690018385) (lf 963862685005709336)) (node (node (lf 83418980840616371454885892) (lf 954863183674900534) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 137451504222362) (lf 138000118644778) (lf 137451504222362) (lf 137451504222362)) (lf 13282196222757368004648) (lf 1117009263874179096)) (node (node (lf 88521223348365) (lf 1008918473160212556) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979607107) (lf 6272559594774731063308) (lf 58829979607107) (lf 58829979607107)) (lf 8121147447) (lf 8855211866882985787432)) (node (node (lf 100616656707747) (lf 1117015860944044122) (lf 100616656707747) (lf 100616656707747)) (node (lf 9003002017000365523092) (lf 855771897110446112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326223) (lf 810742498040643628))) (node (node (node (lf 352267) (lf 954862084163272756) (lf 352267) (lf 352267)) (node (lf 3959840787) (lf 1130525562327777302) (lf 3959840787) (lf 3959840787)) (lf 7181492323) (lf 1026915279751708696)) (node (node (lf 84022336846697872777953286) (lf 8855446061760190873654) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5570601027) (lf 1130534361105285182) (lf 5570601027) (lf 5570601027)) (lf 1957999) (lf 123152416636952)) (node (node (lf 2214830105) (lf 963886874530332756) (lf 2214830105) (lf 2214830105)) (node (lf 121509793849541) (lf 7010483400919983849484) (lf 121509793849541) (lf 121509793849541)) (lf 66528373178456) (lf 8486322021404397453352)) (node (node (lf 26940786647049) (lf 8855473106447699329120) (lf 26940786647049) (lf 26940786647049)) (node (lf 1777753) (lf 855777392386883626) (lf 1777753) (lf 1777753)) (lf 3309863) (lf 7896125292435443646508))) (node (node (node (lf 253969) (lf 8486511179185817124916) (lf 253969) (lf 253969)) (node (lf 65425170161703) (lf 1130494776672829472) (lf 65425170161703) (lf 65425170161703)) (lf 1099008066820260004) (lf 1116991671687872536)) (node (node (lf 1677910025) (lf 954865382698156090) (lf 1677910025) (lf 1677910025)) (node (lf 11953940561512599404548) (lf 138004682096720) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 62129789599792) (lf 9150359765465805717532)) (node (node (lf 1017906985415508131) (lf 1026937270387376212) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 6375989319) (lf 720657311219318804) (lf 6375989319) (lf 6375989319)) (lf 7986864191) (lf 8855392010868080934952)) (node (node (lf 58827831877675) (lf 1130485978969063432) (lf 58827831877675) (lf 58827831877675)) (node (lf 16711885015) (lf 909831583300108350) (lf 16711885015) (lf 16711885015)) (lf 3260747) (lf 963864885371519020))))))
set_option maxRecDepth 524288 in
private def p22866 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x286402180bf1516087c5608239155a074c64085d70b2e0282083c1390b2902860f18093008616940b3813f1496008c083804e807315ac168861b010608845698039017e2a2c11c8aad03a2087c5608171008e017c106856f0ada148428e8273051602140da8a7b00b2175c2ec81990b2e166c58385630a0631cc2f285cf0bc608140b3813f00e2292c1a5894f01422bdc19d811900fe092427c8afe817f186c0418221017d186e04185d3845e046e2b782350449020e11a8ac10c3608bc5698083042228c41078a990072017c0398077027e292c09c8a7b0ba604a408d45d380722b4c2b8856f0ada149c2908109020e2c0450c832b00b22c1c2818aff06ca07b427c809b0ba62bc424d8aad091a272a2ffcaf705eb0dc457f411b85ea020c11a8ac10c3608bc56982111462083c54c803900e601dc1a8805f0236174c57b840b160a2bfc21d83c315e20dc41708049064617d42cb8601071613e458345d386a20d845788ae715fe01241b982dd06822c1421c843b087a0f0c61f459f8c2e17d21a0c3730092055404485b50b72165c2ce86010bf20e24213832282372b4c1088a31027e292c050805f02362bdc1b08af115fe01241b98341160a055408c80890b9e18642db43418872112c196411b95a60844518813f149602841a8805f0ade15b457f850706e20d042ff859f0ba6046c0ff8245139d0d0602f856b068207fc34c42f5845e0bd4569461b95160b5c2e2c22f15a516c629081828b2b15ac09145658b2e16940274201814a03a20a8c0df009e171c30b85a48107020c11c822f155a07445694083810608d4560805f0ada15ac290851d02a2186c40587d704020b441398239045e2ab456981b50bb616742dc82d7151615943fc865b02d20a9c637880e8acb186c1e1843b0ac907363fe82d082a30734041856b05820b441398281045e08d45568ad31582011c0b881b500be176c2ce85b902a115965828c750ac90546556804702a2159604482f581362bfa0e6c08314c20734582823508762b041e182f5013a028c63841cd94c2020c2b58433039a102c53d8127046a027456082f5808a15ac16882730472039455685cd02e206d4137c5a30bbd07362198425100e1cec294852107ba1ffc0d8c45d099106a6093801b069d060e11c828a82a331d42c540f98bbe02242d185bc817f0b5c56940858ad631f2041c565010629ec0a88a61100e1cec0e580bf010a03a41408aad039a075c54c8a19007a0162042c1cb0a3a021413681a9002a06c2042c56b0a3a021205fc1cb02a229842b5851d0026006405281ab010b2a6413781870f6e04543d7408398fe2a2c042808300fe201c39d856b0246049c09b81290272004c00c809d0156292c5188a61004e019c2d685b10b2e16742ca85c50aca072c0d58a99030e060c05e80bf002203e407a82f5160228641958ae698ff15ac0a4814b18fd32060b881b48acb0214041856b047208d46408aad15822c140b8843b08720f0c1688273036a17642ee859b0b3e178c2e582030aca29ec093809d0156029c5308a4b0296038c54580f908962c022b2c56d0a4214740a8811514c20f3c2b2865b054e203a640c56b02b2055463fca6114f631f6055812698f702242f28c798c2e16d263bc03700e531d61bf8af0900f201c410c56d0a4214742b148198a72161a403c56f0ada149c28e847d10322084280880690432c1c28e856f0a4e11f429084ad09362082403c825101a0c3c18288070fd520864108809061e0c1440387e69033149c28e856f103211f2639c5270a42071c24e4c718f7629ea40cc30f060a209c40787ed100f0d3419d8af68f7715ac093473b90361eec39d881e8ffb1484145473b8a4e148440c849d038e1cec154865e8f771eec160858b100e15b4290851d08661ff4637c3fd0ac91eee403881108521eec582481b8ad60b4240cc2c11032150440d84e70b0d31b6299830d083e0ee2635c161088931a6089813298c314e42c44c5b8a6a09b22b3c52f07fe159a3f8c54f18a51f462a78c648f770b042128c5b0fa231842aa85890b16143c29c881f18d21fc463583df0f76197a635cc5b0fa20b0421285890a72207c2c58c610aaa319c40e84e31035319e2978c6698d314bc1fc881b09c62074633c58d0ac11eee29783ad016202e413687ba98cb14bc2b34c63989e007a630c2c1084a1ff462fc5430b1131760b283e90889316e21282c118b1315e297839d07f2315a62cc5450b11315e06583ba98ab14bc2a5856298a714bc2b042bb8ad60aea1e5c019003611b217ec0dd07950b7e207847508ee143c16f802d092a05bc17e439b883e135c18c836485fb0e5c1cd82fd002217c430b859498a30aec11a82be92a307c402c494f929e254425384b312b125464ae84a912ad253e4a98951095a253a15fc56b057d313e0bd852c989b1404118850a874f02a41d34c4b88360daa1ebc5230a560f5a624c54b0acd0e361b8838c988f0b9c174852c988b02940684c4388360dba2b4c4050ad131062978568987f0c8c1c48c3d8bea0f6e30b860087ab0f6c29283d4987714d40ce84828a3f0e8c1d2851f04d630e60d28193003d30de211857a986b0cec2074c33883615ea618c33b082902be05480af028130be617897b07c6268a617c3e707da25a2616c39f0742007a615c4270732103a614c245042d) (ReplayFast.packedGroup 6 0x14742b580f3040a049c05380db0ec20a3c136875081b7179c06d85210512179c06d85b0840b03cc2b5876d058a098c536822f05a229ac1398235047208f45348a670072081410884888bcf03cc53187510a3a09b405882630ad61db41628c99045e179c1688c8f050209cc11a8a6b14ce059c5348205027e084450f4c9994da021452c4a6381e60a74324426381e6098c5318085191e1eec5278a370026192402c80f51405098e07982630c911f6e1cc84330821098e13180f3020a042c2f38085146a201c50045e7949a323c519426381e603f432440f381e6098c64c87db1946179c654cca9150932ae1a78ad699530b5c56145e799460214561856b024e048c08380a7025228a4520805b011a009c03385af0c32179c654823704922b7c27b8ad899531474290856f044a0a2413687d3051e1efa651c0850a420a24477c56b058a32c2102c04714d217140b8820519011f6e654826381e632641318a6d058a1f6a131c0850a420a243ed826304a21f4c1628ca314b1098e3ed82c50a420a243ed851d0ada296465187d304c606642b18add11c623c425988ee84c714741358a91106a098c1584ca38a3a14842b68279051e0a6454f81eb04d6327a3edc56b04961f6a079cc99194603cc6558cae99630b1c4534caf94da1474290856d0ad60b1c453828703d609ac2b18841195b0a7c4914cab8a3a14842b6856b010a0a2445382990ac6248a651c0f3193232a410685c1010a14842b58289114e0b1c5618ca3156132a664c80fb81f629b2653c2c7190132962a1842b0b11328e1088a2905ae041c5424ca195ae0df456f45c18ad6170264fc5631129170610580190f7503ce16280f284bf009402940fb85a629aa079c2b10566097c12e825701f632641068a6d1416021452c85c31452186c64d813914822a14079808514b2186c09c8a850296326c520804501be171c2e586170c2217042ee8c9f190200ac54f81ed1521170e1098211152207c456140fb8ad63264536808514b203ec5428127020e029c5148a41011603d42e140fb810a296404880fb0b873274021804f0b4a169c30b86190bae170c6408a9f193e28a41098211152207ac5614c9f8ad6326c52080bd0252048a64dc56b193532762b58021004628a45208c9b814e04ec0924c99847a08bc03e4c9584ba0b2c1584a1b81f603d451b8107143532462e186190b4d1cfe11f8c91047a00e464a873d09c61f5c39f4c9794d213145394c95847207440f28aaa992707445544435822a10d453b4c91847e08f403e4a8d86fe2a8a0efc1df1519323e05387ba98ff2a1c0a58a5c82932a040a4814b14d2021452a4215842a31fc51240a182e20282646c6150bb5322e07a80de842b08541088a8e991318542d44c7d808e074c63e4c87808a02243d780e4990b0f0c1e4843b1551320e04d8088945f09e447444898ade15b429385210a06127412289f5091228bc0838a7898ff083c51041cd91de1394474407d80fa073263ec023009d31ce55285d989262ba203ec07d18e6176263dc6190b5d31e663d82488bb308e42ec803898e701f401c8c6f892612245774acd94ce122453c45d99546121c5554205840a176430c85e28e771cec2ed4ab3811201a42da86170b59284601d80768c3700bc039459b8ad6138c48d40818ae200bc018814480fb08e40428a11039600e403e8ab30b3602022d1c37d07022ba22cbc5d70bbe165c2d185a50bf6186a559c239046a2a642908527094a021401c8a1103962aca2cec59d157716e40444ab38ade15b4283859b0ad617145348ab51572281c1c084f71396247408a8627811216d42dc85970b3a16942fc861b8c36014a03ec2391532148429384a5010a00e450881cb0ade15b42b5807d0102141c566862713ea272c48e84e915760cac11a8a69156a2acc08a82dd01120c942dc8afd8c2a17e255dc56d0a4214742b089f9046a2afc2ae8aba959b13dc27a8afc8bd7177c30485fa8103017c54c85210a4e12942b7856d0a0e02042f58ac50bae176c2cb859d0bca16e456684f715d629d457d838102aa0222566c56b13ea24740ff82488bd7017c2b58aa714ce2aa41bb84f702aa27d448e808903fe16f42f582489533011c0248aa28103017c2b5808106ee13dc4fa89cb123a07fc12485e50b2e16d42eb8089158a04545334081954e2bac562838118dd01f611c8a11039601f4040809b15322b345538aeb158a31be2ef85a30bf60c9c57cc3c308752a6604d81cb15322b3611a8ab89533026c57d809b00fa2a645538ac582e206da54cc09b010201f42ef85a30bf62bac192832705ba0f14571832b15f128460e5823900722a740238a99046a2abc0b881f9159628445678c6f036e177c2d185fb158e0c9419382dd078a2b141958acc9423011c50885fb0b46177c63781b698e30b8419241cd847215ac0e64c6f89122b4261fc49306492c060838a8295330e045634a1186ee011c21d83c3158e124c193481b809e000406f4807806201623fec7af01111f5e2b7856d0a051ebe2e4873b8c2a16e22f5c5a30bd5186e00283248b8b017402f8a688b37026c0498a10823304fc63b40bf805e0162041cc790b4900e62e28039010615bc11f823504450286023856b011216e42ce82d10bb609cc0da4039807204a40b380bf151500e640d82730c36020c1108ad30072)) (q (ReplayFast.packedGroup 6 0x2baa13fc37906e62bca102c15300ba010c04485b90c2a17e466d843b0786010c1028cd28143149c290856b04fe0d0458280a115da189c2488ae715b60dfc08a822f159e08e403e8c9315521294249876a86ff2c141bf838100ba010c0b8822f09261db407c4ae7892201740a982ad15cd2bee2b6856f0ad613dc28384e712412b9e5828aed0702010c04485b50c2e16e430a85f90b6e18642f1860115f62b9c2ce848716052b9e16d800f069a081c1a884e30715189e13f8341160a2bb41c0805d157a08cc554849315ce08d456d81530c4d2b9e1a08abd012608ac567462784662aa4576822b0c4e1db60e98ace81430d040508491812a2bea247caa9160a149c290856b15da10d6252827b8926246a050c27f06822c1457a837d04f62b6c11a8abd098a02841bfc2391551028613f8341046a2af402e81110ad608bc567807d03a6028421a876c84f709fc1a08b0506fa01740218153011216dc30c85e304f608cc6648abc84f709fc1a08b0506fa01740a98043011216dc30c85e3155209ec55e84c5055a05c4103427b86822aa413f8b0506fa01740a98043081a08ac56781d304f613d4581427b811216e430a85db0ad631e4106820b02da03e40da8491091e09ea1a0c27f06820dfc6518ae7012a30fe11c8ad895cf09fc1a0837f19460e0c0aa805d008602242da85b90c2e185430085f904722b546388ad895430b4c569437f868209fc6518ccd04fe0d045738ca315be0d3c17282db0706055402e8043011216d42dc86170c2a16942fc8c3f045e32ec1bf8493153a2a8401281e300a530fe13f8adf00862b5461f8a9e999b024c04a8ad9045e2b2a65dcad5154610245634ca382aa01742c18ca3012a2bfa651c383008602242da85b90c2e185430085f915e20e0c57f8c71808610cc214832307120b6c1a8834c95cf2b9c638823304722ac2638c27f15ce2b7c1c1815500ba31c411a822b15aa2a7c56184930126074c3134adf80722b7a638cab506820d2c1a7835105b631c2573c34106960d3c1a882db15ce08cc55a8c7199aa2ae2573cc7104562b9c049809515952b9e13f8341069e0b941c1815500ba010c04485b50c2e16942c1825f80862ab45698ae703a6097a638c27f1999131e2438abe8683102c13f838302aa01741a08ab719462b5c11c822f18e2131a651c27f19750d0613f840b068131c60498cde95cb0b4c56444c7954a2b24204c1d301410d0657b82350b062b5a13fc40904fe0d3c57682e515ca009457d805d008602541b98231047608f45678aa915b6074c0a98ca284ff102457a840d068201740218afb012a0dc4118823b047a08dc5678aa915b62af40e9817102a602242db85b90c3218542f185db040e3204263827e943f0dc40218c708b3b010c192437f80860dfc2ce8a1e944f024c0458a26943f010c50f4cb381260dfc2468cb2881308f4205840915aa2b5c56c834b069e0d4416d8cd4881308ec1188409081605541a0805d0086335c670834b069e0d4416d82e519ca121427784f119ce2a9c5658aeb15c6074c049837f004a328a673c15500ba010c04a8375011216d430b8601071533960aa805d19ca2a9c5658aeb03a6024c1bf862699cb055402e8043012a0dd466a8aa3158e05c4671c1d301f133860218af315922a9404a837502e2074c04480f90b6e16e430c86150bc6176c10381b508be09fa66fc22f159133761918cd9878603aa66bc23719ae2ad21a0c341047a337456d434199b2017466f834b069e0d4416d823d15b20d0456a4cdf99b2102c11e8ad699bb0ab411b8abc99b30ab466c8cdb846e2ad266cc2ad19af102c669834b069e0d4416d8cd5046e2ae266ac05d068302541a04cd3846e2ada668cb0507922982667caff0b062bea665cccb15ed32462c18c90999b160c5604ccb8b062bd2664c2ad02e713140b94cc795e232e62c18aec94372bc41bb8aea8913171450d811d0146122250dca1b055a32e2662ccb91581330e1a8834a998300ec039405181ea014265fc0f501c132f6172834e992f036c64b8a7a868713141a14cbb8816160c57b4cb98b062af265bc38106e62bfa0bac2db05c232aa0b9c2070afe10340ba81730a3132d6156800d001e047419f820695070b545414cb383ce189e02186268bff168c2ff4cb18b6a0222657c5c514d205c407c4ca3811216d430b85a500a509fe13f827b84f6146207cc0f9036d327e1b880888b67019c2d985de8eaf0b143ab489d858e2272531c2c714c532462628af4804300840118a23193628ea63ac56d0ade142a40dc2d5149d054602185ab0c12177c0da800b000605422d5c0430b56173440d4383870631d239dc73b0375298e2b582c5113d28d6561827d14ad286e50d8a7a843b05e410e4a1b855a2b0205ecc910179280655782ad15851d461828c38843b15ac10e820a844f149c29084a0828f0e642138410824715bc114822b044d040e2b581230ae21eec053814700c6021450d8a330206293a06dc0db010a03cc29085b183060a2206dc5b1146a036c0e588070ea2280250fc5f906491d463a88a788b6718242d9475183d2036a2f3c22f14d516c6058851d0bce09b42d845e78536036a2d8c0db0a3a14842b6867b0552327a244ca5f0b062982131c0890107020c0284125802600bc0a38124840b0b8419140f381b60a54151868e81b7) (q (ReplayFast.packedGroup 6 0x16762618518886b10ec1c8843887130c04198434385c20d0a1b0c15315a905560a9815515b5028611780a0868b1cec04440a181420d1456c424d95be2a7c29385210ad6124c25289c91212138c11589cb156209340ff8808868b02841a2823115d60e0457f4345868a02840a9805d008608c404485b90c2a17e41c4836115d50e2621d83c300860d045784345814208c466740a1886a0e2454f80a1009610ec21c8231078610f456f8ad50a4e14842788493094a17d44e4861709c60d121c4c389086b0dcc1bb823115e10e26050843b078608c402e8153008602242dc86150bf213c42db86190bfa178c2e785b50c2e18042d28439087a2a8c578838906a210d41a58ae8886b012c02e8435068608ac55a44f180860d02050c0a115aa02841188cc68913010c04485b50c2e1694029800301f100ee01d8074886b054c02e8043000a32d40298ab5039e087454a40a18096017402185270a420dcc11884a501422b6c54f8adf02aa124c04489c90b6a16e427186170c2a18042fc838f08560d02050c23106e6012c02e8111008614840a980890b6e16e430c86150b9e17e41a083c3086a0d3c00d822b0142122221ac5b90c2a17e42db86190bfa0dcc025805d09e216742df8c7309260d0c21a45bf8b7218542fc837309e216742d4caad0b47123458344f185c2332a1a0c323064e0b6c170834f18e62bda103c22b156103c6290828701dd028614380f08097012c666820701422baa103c20704720d021c8c3fb07b1081e050804b040e2b7c1a0822f05c701f417143458c020e3a171c56d0ade141c293852115462b1c25281d309ee0b8a1a0c0a100962b5213fc0890f5e0382103c04b014208f456a40a18096081c61f82070682012c050805d008609fc56f838106c217e430a85b9011204542908527094a15b42b78aa70a0e124c0b6427f840e012c11e8ad8840f0d040508439087a10ec1e1804b00ba010c1b9820704762b7c11c8ac309ee0e3c30286070c2a17bc2fc85bf064e022408a8afa840f0dcc1a080a1087210f421d83c300960174021817515be081c08a808904fe0d12103c5210a4e1294103839082eb0dcc021823d046e2ac454f8ac302e2074c26381750645131e2fa85fb0c2e182430085df071e06dc278848509dd12461fd8456868308b41a0438d890a0e321a0c04b068208bc56c4361870210ec1e1804306c20b6c170834f18e60c9a1b0c38109210d06025823115be0d04249822f153d0d0602180a108760f0c21c843d009608c456f8341068a0e042908527094a01741b08390886b08ac54d43918702166c1c6c327187a0e3a1a2c3810b6a16e430b86150c0217e41c48323064e0d4416d834518e50d06025823115be0e042908527094a028421c843d08760f0c02e804305c20c8c2fa85f90c2e185430085b9071e0d041b0c11501110d0627884e502d90b8e3d184e70f4d09fe2dc86150bf216d430b860100860b8450f832309260f0c54e843709ee0dfa103c49315f62a720b6c56b0b362472025c16d012a2bac050816d0122022c04a8a2d01262b2c10282ad009610e4116820706962a241b0844b065d081e118817395e62bfc2628172840b08ac55c41738a4e14842b58435154d05b60b682ad02e6081413f820715d60b7e1bb823b15e1081e050834f05ca2b8421c843d05b60d2c1a88339084a01745518a1b09be08c45638aeb03a605c4012804300a616942d385a90c2e186430a85d70bc217cc30281b7040e0bfc1c8845f094e0b7a13fc20502e605b41c0837315fe08ec1a782e50462010c5538acb15c6074c01280530b4a185c2eb8ca6840b05cc050834f08720d2c1a882db08760f0c02e8153008602242da86170c0216e430a85f9098e10f41c48aea82e705cc13f8ae902e609fc1a0417382da054c02e8043011216dc30c85e3040a0b8c0b98ae885c70814578823b15d2028421c843d02da01740a98043011216dc30c85e30b6a185c30082ad154605c4103833b15e208c412f84ef09e20e34575425f8086121407c81d303b62b42102c16d00ba054c02180890b7218542fc85b70c32178c0508425040a05cc21d83c306460b8c2074173855a01740b9420584be081411d8af684bf097c0b6805d02a6010c04485b90c2a176c1028aa51592074c653437f887a0e3a12fc20504622bda102c16d00ba054c02180890b7218542fc85b70c32178c2e780a1196a12420b6c15301420174102816d04be08dc65b8a1a84bf2ad41b98ab882db10ec1e1834f05ca0b6c021837f046608dc11580890b6a16e430b86150b4a17e412f84c702da2a8a263c04306450dfe21c843d069e0b6c1a58351156a12442fa86170c020e2455c4205840a168c102815300ba010c04485b90c2a17e41bf8233156e2ad41198ab9098e287a1bfc2050142189c115837f02a601745518043011205b62dc86150bb616d430b85e5008615ac56381d30ed60834105801902da06d4139827d01d2296a3b5c24909ee2baa1bfc05d02a6010c04485b90c2a176c2fc837f154a31cc56481d3036e06ec007827304fa0ca452e83c301dd0dfe02e8043011216e430a85f905c20dfa313c05d02a6010c04485b90c2a17e455b8a9b156a124c50f8ab8840b02841028af70bfe054c02e8043011216e430a85f915e20b84248c04306ff2be41914205840a09fc574834186e2) (ReplayFast.packedGroup 6 0x2442b58127014e08dc04e8043090a05440e98379158a017c0b885df04be18242e681db14ba09f407241db8a420a3400080db067a298a0a8c0e3146a295c51f8ad101ea076c0a841e781c6073c1a18085012215ac09380a7046e010c17f8a9d153600845298a3b1552017c07a8a8d01122aac2da81e70ac90bfe07181cf06860214048856b024e029c11b838303a60de42cf839114ba0bfc522459f98ea13ba263ca5b05fe290a1c8c17100be010c242825f158a0dec2ef8a5f1492182413e80f50b550e0e0718ac686f328f417f8a54839f08ec0e78085029a038c048856b024e029c11b820715920ca65528a5d148a074c17fc27d01ea05420a6c0010a4214a40ab814d0096293c21d843908960f62048c09101262c04513420785c20de4030856b024e029c04e8085008602242da85b70b72185c30c86150b4a16642e485db02b6081c10eca531476321465f42078ad6049c053809d010a010c0b88011004628fc51981d304fa32020adc56b024e029c0428aaf147a29540ad8a9a839f0004539823b05c20de4071800114d6024c53381d3046e29a40b881cf087210f421d83c30002010c19184c714e9073e0008a6700c2012c53b8cb314f10146011805082b703d463e40e38002036c2b5823101c629b456f81270036056c2628caa82b7081c071c22d000215ac0ad80e3037b0d3c538801b024d038e0ad82310002036c021856b06860214093809d014e08ac0e7843b0786081410e84c5154a2974522817104fa03d407185cb0c2217742ec81bc843b021455b8a5502ae022a102c04314c22b04556815704fa0d842e586110bba32040ed8b06839f08ac65c81b4811715ac09380a7013a021400080db008601841be84c5153628f452a80f504fa037c2e586110b760224048808b1502041c51241b58002012c2b58127014e0274042804315822c141b0805f0706172c30885bb040a02220adc2310002010c0ad843b078606d41a5834f06a2006c16d82e50f7629bc53d8a67159a00941c083290bea17ec30b86090be2177c17f822b0002036c22e804314d22b140ed81cf08ed06d60ad843b078610e411885210a5206d40428390836b17fc000804314f6299c539838d09260b8410e832914ca17ec0b781cf0c12177c0db415b846200040da834f00361eec0ad41b58462000406d85ff036a08ac662805f192213c62b58127013a0214000804b14c23344556827d190e0816048808b04090e360008c9686c3010c5308a4b044e2ab21a1c00114e1098e52e8a4500be008c07a826285c7055c5308a5d04e7131452a422784fa322a102ca8b020e28c2101cac109262a6a0dac00102b729ec2c18a7682ab0f2465f411d891a29e2051c0010122022c04a8a89145a041c53a40a1864601562cf85a48097055c0ad8a5f010a29da000c00101260254565822f0095013654f8adf0a4e14842528ad509262722025c001012a024c025851d0a4215b42b58acb15b208141568055009a1d9c0f5826b0ac620ec48782a10d310136000804b0ad6013434c405595b214842b58aa7050e09d444f40018142012c02a8001014600e411c807d03c6149c290878f09ce12943c640a3847a00060008ad90146047400080a100960ab42b5890b0ada15bc28385f315fd028e02a80a304660b4c558411d8476028e000804b0a422b641438a6280ab00040508aca800302842b6856f00020dcc16f850b06e60ddc578800b844e13ba000c00b0142000402a823905c600e202ac0550016028c56a8233014215b42b780010a0e002c025856b15e22ad427b82ad1219028e02a80a10ada15bc00085070016012c293852115e212940ba40558142002c5634001847a08ec005836100162b54005805500ba010c04485b50b6e185c30c85a50b9e178c00082ad01450006005800100ab0284563400d8a1613ba005c0a10096149c290856d0ade0034283800b047200e425281750b7e2a7424984e31391002e050856d0ade0034283804b0086015411986270016054c0aa8adf087610e427b8175078610f41c6400b801a0154119804b014215b42b785070c4e017402180890b6a16dc30b86190c0217f40058adf156213dc1a1838b19862b5a005c00d00aa08cc02e8043011216dc30c85e30b9e16d430b86010b4a012c050856d0ade141c313811d055a002a08ecac109ee0e3c2c1843d08722af202ac0a10ada15bc00685070096017402185270a42129402a808902a62b7c0ba8ac280ab148429384a50ada15bc28385b50b72185c30a85a50bf2176c27883c30876015408e817589ee16fa08ec3c300862ab466881d300a6000c0da827301dd01565618ad30b062b3a006c23d014208ec006815302aa10ec21c83c3087a05d2006c05d0086080c04485b50b6e16e430b86190c2a16942e785e30bf2176c00680a3055a2a7c0e98c8100a60154139800506460f0c06e80ef14b1028e050856d0ade142c005400d80ba010c05080890b7218542fc85b70c32173c0fe804b1402047404e800d01460c8c66c8a568407080c000c23700ba010c04485b90c2a176c2db86190b9e16d430b85a500962a6c55881d300a60004001811d058606d2101c0a1046e2aba005c04b00ba010c2b5811d121a000400580530486080a313c56b14022b4c48585f389c624322f0cacf0792295a2dfc9cf09ce272a050c22d0141)))) (q (q (ReplayFast.packedGroup 6 0x8c2908527094a00e4025c27714a500e62b5827d14b629840e7827a8047148429384a50ad6229c45284c5155a168c57840218462325c2908007051a2ac455b8a9b14aa09f456085270a4215ac55a84a50406229446988e9055610342bf859c800f17140038231192e008c2b8851d0a4e14842b6856f0a52129401c80f1078605a40b38021087a04a4040895108fe0cb4143850101d2006c04e80a507760c841a8804b055a2b5c54f8adf009e2b62025c5ff1532012c08b85d10b9e185430c85f90c060d041c38aef09e62bc201cc5710ada00e456b8ad5049a102c0338ada807315c42b6803915ee160c0338af4807315c42b6803900cf10e421d83cf08ad00e61568039098a160c24740398a42149c2528af1160a102c01c404f95ba31bc26284f313e9012e0b98aea807315ac15685830b522422011c0010a4e14842b58a051416283c50c82ad098a129413d8a0c80430fec0b4400d95b20264542400784622b0454d8ab10a4e14842b6856f156a129455c8203050e140455f827509e623aa000c007047215ac01181a9000e0004006823514d10036006800114d6299c0e98a710042021c03f80070086019c01c8acd0b2e2b12011c007046a15ac025812700260064042800d000e000406d8067007201f40a8804f020e046c39f8215034e098401184c5042228aa011c56b024e02742ca8129191e0214006802100fe28f40ad8a55004603d405e404f8042000406d8149098a31fa010c007014608e4027856b0352013c00680070002010c5338a7114d6074c01080390702124c11a8cae809f001c11c8007009e01ac117809080d7024c00380010bcd013e02780070002036c03384e90071019e11e8006809f001c11a804f00be018455b404f8002036c0068007009608d411e81510072010c04485b50c2e16940ad84c508122a92025c007046a08f41c6400d845e001e000856b000e29b4093801b1956000400380db001a2a7c012c2331562131411d8ade801b01840008007193229b42b58127014e290407a85950252038c0488c9d158631f42d386190b5e00340a58a8515b2041c514835500d1003607180071586000464c8a6d0ad6049c0538a4101ea024463e85a50c2e171c2da8061013a010c04480e106f60f0c21d8ada800f038c0008043001a001c119823b004a01fc043804b08760d3c1a5814d07860b6c1a8808514d629c453d832314ea17d41ed8050804b00042b581bd0ad600940d4804e80a313dc1c5404f8002010c5358a4d0b8a29ec0498381011216e430a85f9069e0b6c19183c3079210ec53b40258002010c0428a6b0b8a29ec0498381011216e430a85f9069e006c16d8cdc800f003407180010086001c03f8087009610ec1a7814d07860b6c172808514de29ac5388a67004a074c0508052800f038c000856b000e2b1c5388aa30126021409381d3014e131a003c0e3001a15ac0d480210002010c53d8a6b14ce2b341c0809303a612242cb8007036d00860008043046e0d3c00d82e50f7629bc5358a7114ce29a4012809303a6014c2d286170bae0474562400d8002036c006802104660e3404282e3001a0084119838d0ad6049c05380e3012202140728043009e29745228ab7004603d402f805101120b7c57940518086020a027c00d004208cc1c6856b024e029c0718091010a010c0308051009e0222028c00101b608cc0e780430b6a185c2d28067098a014451e40678b6a185c2d2804300a2292a010c0e506860214010815714b5008607180e5068615ac09380a7012202140108329158d008600680e301ca0d0c0428521051a022c010804f86fa0bd2010c5c1041a01842b58127014e02742ca81290122021402180890b6a16e430b86150b5a16942e48361020601ac0108a531476019c07a8a23009e087c0ef406b80c2010c04485b90c2a176c2da86170bca16b4106800101b6074c12484e114c603e40dd833b000605bc13e806b14a2087c50e41038086295c51f82271539022e2b58127014e0274042808b0409039600680e30002036c0728233071a021404882e3071a15ac09380a7010a17fc02181550206098c55b41038ad6049c04e80850002036c02185210a5201840e780890b7218542e4843b08720f0c1ec844b020603820aac38d0ad6049c053809d010a17fc00080db008606d403080890b7218542e481cf02aa13146688cbf149505560218a3d02aa2af20e7c27314c106d60218ab714ba291457a805f01ea0f2413f415195922abc2628ad281cb003407180e5010a0534071800d01ca14840428529086a003407180e5010a02442b58127013a029c2ff804303b602242dc86150b92087400680e301ca02140ed856b024e027404885ff02a206d42e0820d039d076e294852107ba149c252806115ee297457a8c730792187a0e7c1d30a42149c252804309e231e4249859b05860d120dacac9146a295c2f08061190d054607280910bfe010c1038cc5036a2b2402f817118e6338a072c5210a4e12942ff80010ada15bc53d8a7314ce124c0728507059a05b2072c49300c2000453581d30126010c13a8344801b08ec0e78343010a053407181cf06860214048856b024e029c11b809d0086079c21d83c3001a2a6c5298a3b154a017c07a80e10b9618442dd81db01110036071856d0ade00340f3843b0786038c0e78343010a) (q (ReplayFast.packedGroup 6 0x7460e88b2d03ae2f520e8c1e503a2078c594424d883a0fd41ce824c877f117423c43bd8082007a1ddc4690773154c29643918702121c0ad438d89960e2e16081fd01390e1e0ff84e317cd09de13b8b928707116c23b437f872a0f841d6437d858e31621bdc4b70abd0de620c857a86ef106407043718a9e03662c680bc81a7036400980d286c3138c2c34345861a03921a1c0e1068314ac07a433f81c20cf62928c52865316342bd432789a2142a192c54d18a50c8e2c78c5285ff10ac65282f585aa1112171c433082d0b7e038836e859b15541ee42c38aaa0a22071c39d01c50af62c8857a8573164422b42b3873a03da156c40101c1068e0d18092851b0f7c227428389c6133213fc2c5056509f616082ba84f710a420942738192037a138c46708ca007a136c19d012509ae200844e84cf095c15a42638806319a02fc06100be097a09ac1630269097e22e84ce849b032c07b422b872e10520d3c013034d089e1a5834f05ca310a02ac15b00aa010a10fc4f3090e13aa10ec4550aee114210ac52d189e007c23281ae840f1574260420587f6113a101c0f90299079e22d8478835b316c0d641df87ee0e74636415785ba055a0eec14d001e056a0edc2830a59073e12b82ae839b0d6403441bd989e06aa0ddc0c1031a007a0dccc4f035d06de18780f4836b006462d81ae83531634620417581d6155414340f98bd6056a023c04701f105ce024859682db15ac62840538a5e15a2021c04300a5056e024832482af0124191415580920c9a0a8c0470371053602381b680d3016c03440278a5e009a0a5c6150c19052630b8cb0824b17bc303411d8c12184a08bc6090c1d004630c8010822b18642ea40118b320042083c42118ad040e2978c4881f714c423f40f78a660eea07ac53108f903ce298848281e314c424040e58a660f02071c5330779038629983b881bf14cc1df40db8a6a09c205ec52f0ac5027e2b582bc813b15ac15c400d8672003204cc54b18cd024e29a826a8003000450a40898002284a043c001141d02160008a0881070004503407f8002280a027c00113f9012e0008a0a808b000450b402b8b2615ea013c3ff0a9a1582012c42b0ff100361178007801a001c5728ad6800f001c0888521010a0a24079802b004a001c0278107005628a42ca81371482009c0888c99008a0034561812900c2148404282890a4e15b42b78a9f04f2074403f8ab1046e2b7c281849d15ba13d4025407f811a320410885b28057001c042800d009e041c290828900fe00ac05e407f85a6295a027c00d195200341698a82805715c42b7836a801b08b4006402180360c82006c007010a0444000851d0a420a3400681070b2a04dc115802b004232645058a9f1452290455881f10b8609b4548812304f201fa010c56b024e08ac04e8595026e041c08880f3010a08c401085710ade0dac027808314ba03dc522407f84ce1eb2015c007001a041c08880850a420a342b8856f0056326456b8a9f145209e456c836b06aa2b740ec8758805715ac0938013020e021402c802a809f024c2b8856f06d6020c55b8af714ba2bcc515805f02ae037c1bb808f0ff900ae00085710ade281450789ff04fa0dac027400d800e021404981110056326456b8a9f150a052c03f81cb04f208ac0308a9f156232042ef86090b7a2b640068c9e80ff00040438a0a805708ac00380850a420a3403f808903e2072c0154089800e0214290828d00fe021e02c80310ae215ac0924083839e013c13e8a9b098a2ab2015c007010a148414680870a4e05fc53180850126044407985710ade018419e833f0106206c0ab8277009e0dac1b28c9b005e02640b88c810bbe18242d080890602007c04e801101fa28dc0158a7c81330b5453f40898b7a173404480df013e28dc04c8a46817b09dc02740a380662542049c045008e294a03fc11101e600045078231143213141158a06800f01fc00382330476325a03fc007046601fc56b8ab1045a028c11d8adf098a024a051c07f000e08b4561823315622b5c2b7823b15be13140518a910446083c0ee873c814700040508a0a80ff001c119856d0ade01fc05182ad0a1608ec169856b15a205445698acb09e62482051c007046601fc1698aae814300cc02c409395be08cc5588ac30002282c2b6856f03da140c56e8a91044613d41078824811705dc0d5408785aa2a1a041c2d5150101fe116800780fe001c07d407f800e15b42b7805d010e2b5c54f8ac3008e024c03f8adf19422b64283809b09ee028404185b50c2e180404540a195be2a7c2938521094a2b540ba8493022a05b2049c087000e32a2048c5450a31022e1bf8168810f021c0038aa105a615b42b785070a4215ac54e828704ea23bc162808a809f0b14027404b809623aa045c4e31151021e003807e81070dc4641407f8a4e14842b6856f0a1601ae25084ee80cf0d544a7404f8ad6229c44f833b1131013616288a48097139c0e64023873230d2003c22b0a4e14842b580070462325c0a98ad7153e2ac456f84c5094a2b540268493022a246a010c2750095001e01082310a42001c1468527094a008c56b8a9f15aa2b7c52c8493098a28ba011c5210462149c2528021192e001c146856b055a008c5528a5d15ee31cc13e88a4804700841188c970a42001c146802280730b1c3844023855a) (ReplayFast.packedGroup 6 0x137c2824a1b822e17ea50cc42b0b09285e0a58aba942b05942244a138aa60a2a507c885194a21ba506c37113e1282e11982869413058c0af8674826b058c09a821105b1281e14788e2940b10146334a0387be0cb2048c2550121280617b825f06ba084c205450985d614224ffc54f017927f61f183ed133927d622f84e70991277e2c6850093831224280499f8f7e2224427899385ee01941ae48ff91fe218a4c3c1b11303137c28042818aa60f74140849e92bf139c0d845ef853e17ba4a8c9d507c2269a4a7c395075924861f0890c923b0e5448dc2f70755244e2b583ba921f058c486c42b0889242e19680350669242611e850091ff0a3c46148fd851e2362454c25507321462209c1110825226614f89be8c43137c0d84619830e186415f461d8852162202ec05d0c4208ac30e484182c6057c36d483d8aa212923c7c0c3003d1cbe22c80f48e5b10cc207472b8a8610cc2c44729853a1ba238dc2a70da90c6e215899284e7107c18d82728e2f0a943a2471589ce2702388c2c10b111c2e14e86f28c2f0e8c00f4187856a061a308c1110455183644b88991109176e2a282c70b0d160614c882e8a2b071c24f42b5869e0b9416f426781ea0bb41a7425786120d3a104c2a70ced073e153867a830f08240fe8339056a061c0e782570e0a097c14189810e5a242448b425783fa0ce4382825f050627120e7c209056a08dc11981fd0672073c1338717072e1c1438882570e561834165870b081e10cc2c0871b0a32155422c845b094a1cba133c1fd0672099c47f839701760eb434c83df1152244a0e7c209056a07f40e7890a830f07f419c8705030e097c28a85db11fa099c38a45db8e0a061c19c81fd04be145411b82330c22176c24f87288c230ce40fe825f12121e3c30845158f1e185a0c3c70503fa061c28a88ff0e2e099e08982668a2b1c140c3878f0a2a0ce44848cac8f1f163411b8500830f08cc485871f12de270c05d825704d206040c3878f04a207ca15ac209056a1c161a785e785da0b9407a42b583fa0ce415a85e68e07154c14342b58e0a097c15a883d10e6044c3814705908221dc3828909822608aa2cec4ad0b3924162a8849a91df0b042c348eb861e15a245ec0ab024120de14c8836884f109c22248a982ce0872453c3fb07a522961f886de913f1a644e848998b0621ea41dc5a7069d209628984ce90370bc41d847fd82220aea3ddc4630f191ebe22d84a708e91eb60cc80f28f4f150427285848edb1db44c5478d8a96126a3b6c4e513091dae27184e713bd1d9e27184e7130d1d66214842b12bd1d5627184e7111d1cf61d3852c8e770b1c6524709874a14b234cc3970ac519ae219899e8c5b029414542cd874a039c1664627851e22f230fc28f117d18661a7801b02410ca629783288c2f0a7c4e344538b22114a225c3970895185616289048c270b146524611853e24620e7c2c5039d183e202844e8c1b073c3884609896615fa303c28f11e1180e18783308c0313941e045ff863a0dba2fec29f13c917e61ef8c648beb0a7c4c145f382ca18b22f8cb7905a62dea2f7c299106917ae1f386b08bcf216c12f885e8bcb19fc14c86688a2b0a7c39942b5899e145422e82b5107906ee0cd81ba836b02940da421f8702087a2c1c4e30b05169615385a48b3714cc2cd41cd811e0732171c39905c5178e2c8850a8bc3134c28542ad88320ab216fc42305bd177e253838280a7163c02943fd8b1e0ff22eec5790aea09aa2edc45f099d17660c482188baf02e423e45d58a86161219fc3f701c105ce201833e8007000c0b945d1854e0a7c335440b85ee0efa095c12b08162eaa2e7c41901ed173621980228b97262417b89588b9300c462245c78a5a311c2e2c46b003d170e1f6855e810f10742c880868b830f941f483eb12f916fe12a85188b7b124c0a64131872e0eaa095c13102562d6a2ddc0f50a56037a2dcc4e5058e0f02043c4d50af5003600680868b6f2cd41ab8b0e8b6b118c07d45b38a56148c1ec44a38a6a30da24fc4a30a46127a2d7c41f05650ebe29c858485bf136c16f4055872a0eba001c00f00060152149c4d101e9062e0808b1282a3118c250411582de17dc2fd811504de045c0c58151052612fa0b9c173029916ae31a829f0c590d1e17283468b5304e403945a787461426176852c8a0b14142ba85088b4b0a8c14e87548b470a9c34845a18b42168c31880b90e29168e05a80bb0d6d168633b8703016e216a2cfc68d09521a2a2cec53b0abd166e1ce85998aaa14b22cbc45d08e9160e2b18513099115fe29c855e8753144c1d484788ad3118c07a45658aaa0f4a2b1c429081d1586270845f0991151e26d8071044914761828317003d008600980208a0f02dc23e44f58a8e117c28c44f184ba0b2c15744eb88b61462274c4e916ae0d4c5a944e986aa0d5c5d044cd880a314a1fec3fd0649131e1658386891f108c1b5448989be161a242c0b10289120e2a883d8890310641fa82b288ff117423b447d872a0f941d6445588ba07fc19d84ce88a31094208441783fe132a206c417081a2dec0978b5e882f105c5d4444b8852104221ac3970759105e5ba813116b11036095812d1685102e0978b608813139c1e042af83fe0aba1edc17d0a590f3e5db812d17590f261a9835916d50f062a0858683c7006c1dd8c2d01a1))) (q (ReplayFast.packedGroup 6 0x203c0a38802926b0a7c147829d0d2522660a384150d920cec351471f82d205022ddc4d701e90e6e4688c3111610cfe27183ae84cf0cec2c141af873a0cfa09ac313026a0a7c0d784210736099c2dd871f09c622642eac42b0ba92266210871f09c6287c44c893512b21fe250fc80f128a25661c288748e3f27444a18899070a265c21587a7088627241ef854b0ad215d462945bb8842273c4e98899133210ac0c38a1f1395099e13384d708420db4037871f01e90e6e210856b082628344e689d1071b117c273838d081104d614f81af04ce16ec214839b12b2027c0c3833b144a138c2c2858b0a1a143c16084cb082207f409a4a2592ba287c4ab4959885210844ac87a7144a0e14223844307be0434070852518ca1bca512c95b143e25524acc42113f622644d8870b828e035c65245bb885210842b58413141a16ec385809f030e0cec4ac4a238aa6071c231849c8b7713442dd4a1f8a9615a450cc575017928362688328835f06bc14f89bf133e277e14788d0933f153c2018c648e3f1084295846708ca1e3c06f41af8626277c14f81af04ce267c210871f09c60a0c4a68899126e282e21985d4940f176c458471f9296279c19d88990e3e268a4cfc4d70b7710841b6816d0276135c2dd428386760a0c0fe899f0139277e4dd829f13ca0c4c21088991342150c219837d0b1209ec46e4899873a0fe407045fd89ca12b427d41af884215ac26883291132099c4ef84210bfa15ac2688329035e0cec14f894c835f15ac2688329053e06bc189841293bf09844ef45fd8ad6108426883290bf9277e26884210a6215ac18c836d00de03d4079852b0a4605b408f821491d7135c47545638a62135c102427b8582264a015c5310ad6135c211802a813f10a413d85630222144c28784cf0b1207f404f44c988560eba171c283099207f4160813505c5267e16084c89327153c30c498789c6150c2c34981851e0a7434442e3858e234417188c692bf0a7436e44c989c613242868586890b0b040ab426984d20864031848492a31534632489f86de186c198488789ca21d612284fe8e4b25bc392898490b708ac42bc11102d91f4e2b585c68e9310ac635426784ce0c641a3426784ce0d2a396c54109ca2862392c4290f4d1c7e1cc872c84cf135c133471784660a12382c4d101e51c0e2b5859a863710a418d4627845a140a310c29d0db1187e16388d88c33282c04e46118faa17de214837c8beb154c235852c8bcf10cc21489a48b530a9c3524565854e19e2099c5170265027e160809e8a8f10cc4ce413384d204cc23c441b88ce063c07d441389a215a2175c28f0fa909f617883be84af1544296413385e202c406f40d7822209f202ec05d01ae217c12b834f05d60bb4099425780ba035c4c680d700ba0a7c42f41338266187a06bc34b09a61c1412b834b01ae01741a782eb05da04cc19c828109be06c4313428189a6277a12bc05d01ae216c19c834f05da095c310878c84af017442d885d0672257a099c52f0ad6153c29640d780ba035c09982810672095c14f89f51311095e268846304ae03d2140c4d10bce0d32099c133050216441a584d30672261a140c05d01ae04cc22e8339053e25cc4be842913ea133c0d8898903fa137c615827b0ac60df44b581110726230c140809e84b30944114413380ba17d406bc05d10c6035c1a584d30836114c099825881af035c02e885910ae10a443185390672216c2c4825f058207f4209809e8267017426a813304a21c5a1e2c397072a266a192c15d05b1035e268870480bb0174269834a80bb01741e2856b0649017606b83c50b1a14bc02e83390a8e1c9434c871e8a8f08141a543c581ae0ad41bac70b11290ad614f81ce851b26042c2425b853e222206bc0d70b1a3132102c56b186d035e10280d70696106c2298259869e089c00b85a902d908161a582b50c31035e38280d6835f27d44f0418789ce15042c24157838e1c0a06bc33902ae035c14f8187143d035e19c829f143e06c406b84df09ce2734147849f038e23620abc1570d3221f40c3c45d099e07f4308415790e621c443d83ed0afe06c425484b70532137c43a87490a2a20ba099c619030e151a06bc29b0f250176382812902660ce402e88870ad60814146834f003a006c00b81af01ae0d3c17282eb05b6156405d8339064a227c2b28189170e2e145c18b8906ea012417d82690a2e096c12c83ad00220f142fb81568acb202c4098c2b051e1ffc3e983ff0ac90c96192834a913f2834503428d81760ce414f882713e227444c98397113e256c4f283ad0b22106c1464205867221dc4cf83970d32103c44084330b22106c102886a910f04a430c834a826b044404f41338e0a221c1a58135017615ac19c81330b22106c22783df064a261c21a89c6864b106c194413381760ce409989870672287c4fa850109be132428983ad07be0c9404c8950826702ec2c68a1f04be07f415f8111045604cc0b189be943f276c34c89c6914f062423f4887853e04d2426c41b089d184630882be826b04a419c884d0696186412f81b109be14042c8888703fa0afc04e8111058208ac09a8870910f1edc34c87b8909b0ce44268705025221cc1cb869910fa106c2c8844f07be16841d6484d86720d3417585e710e621341cb8c350d3227d4219887d110e21a42a888a6943b) (q (ReplayFast.packedGroup 6 0x31744cc46a7885210ac4cc46a58bee0df414681470822143c2c485850582138c4c988ca851b1a940b2844507160fa414646a58d82158c36a45f78a3e05941c5829d0b390e2e12282d907160cfc61445638a860bd2012c429004909a60c482688a3f10a421586c089930a74147829b0c710ca62698328898711742654451852e1b52223c111028d0d6e19d835a867f0604049428d853a2192121c141111106de28580a30661050617b813081ab02c41ef83ac80df05040a1803701a901761d18c3880570444228401180ba15640088751036e01742ac80110ea201bc02e802b137620144de84e30a72091427e85db0b0e0e3425c88d1058226e40ab8788805701bc015805d0ab200441218979072e2294312424380de00ac121892b050625ea121c06f00ba15640088243072e18941f882830d4d090e121894a80df01742ac80110ea201bc0dbc56300ba15642c9406f80ba1564008802b00de1d440db896f1286273c1f68385142a1b520dbc4290e4a24bc4c58385088e059435d406f80ba1564008875100dd027e2148c6080df01742ac801100de025c27184f50a6215ac04f87e1070a29242fe84c91012147c3fc409f92b216a204bc2a70dad01be015805d0ab200443928429067e06da02ec09f00ba01bc440826d0dbe0a8c3cb406f80de017404b80110ea2017404b89d1085200ac4c6895b13f60e1437983ef0885025e015809f012e21dc4b789430ea21b5435289ce812f027c04b858d09a2009c3a8828d10d5025e04f8097109e224c1c2809f11261efc43a84e50986223204bc26d0056294c3be82a30d75017604f809700ba21c413686cf05461e2202ec06f012e17dc0088945101e01743a889d28bef027c2fb88490e7221e42c684d1004e0a34432473989c60e1443a87b68bef1d442fb46a5870a0fbc50a45f784da09542fb83850ee60a8c35245f789c609b42fb8739048e13fa12ac79105461b5a04bc06f04aa00ac04f80970ea209b43b882830eea0a8c35347718f320a8c370425580de0952133c3ef0acd095604f802b04aa09b45298751108a1dc4133877e908b211413381b68ea313d452484d102da0a4c3a880fa908b0a8c35041b7836e24c23a8c11f0ea1202e1d1852c8a3f154428f852c8e4b0e5c1f6862584c20eb22fbc4e310e9159e0b2844489eb031c0d280da84c302c462d409f84c2027a146c54308560a320dbc13512e1027e261856709ea06dc037809e8b7f272c469857d89c6176a04fc02b02da044404f8941071a272c02e8808813f027c214844b0676061c49645678022163462a856b0022283421184f5036e00ac1b8816d0222159c147838d11a5159e04f844b08520cec1be88ac89eb06dc00884f5098700442a5816d023e130a27ac4f5005601bc0b681110e4a112c4a189cf1392202c1c2888689eb00ac1b8858d02da044401384f50896235439d899689eb25bc2fb88be897f091427e439b91760e6c1cb88d088c30cec4fa41b782da047c0888011005601bc23084bf036e153c27a838d098626e227ac54f072e30c41c6894709872864231856901f614740bb84a0836f277c1cb822b186210441cd8a070afa06da25fc96d125630c4141839912f60be44b0446192f226ec1cb8411137610cc4d084498a9a159a17cc58d004d06de26185be80df01bc52484d7036d0bd6271858485e7138c2c5405d848a0e1427184fe8023004402e887b01670a9c339405d80560044059886300ba214c44a82438676216a059c05d002200ac059824300560174008825594a604d4422424390be29041f6814f85ea3182059c02b012f21641cb88571465004602e829f148e25144df802b12e600441f786d88023203c4e885310ad6025c46c801107260e544cd80b308c6095a059c9d1101e025c30f8a4a8023151412a86250c4611bc1d583ad09ea146417882f905e602cc4e68461082600444e9860b070a138c27f84fb048612fa04bc6250c4611bc2b5838d139a0ee41c983ab05e2104c4e9838509c6112422184ff09f6053c21780970486285c25f4a47949e294c0158857148d293e0158a4e92830e344a04a558aa61282412c4d10b690d7619d835b06ba10fc1098825081d294e42b844a94a30e5c2084a47929a291c4df8c3113c9293e4b9897d131a04d44994a4d872e30c21dcc53108c60ee23a1c19f01e517fe14c82a50e8501be21184d700de17fa525c9d108122732392c725131529262338465144d01762b18593061e0172523c9bf072e25f2522c29b0c99179649a85e480bb05b40158439023e108c26b85310ad601741b6806f01ea03cc29585230429290e02e836480570c4c0154a41885221da517c433186928ae22f84e10995183633f829710710d060e284a082e7032c62d402b80561084201817301c215d41a0459d885610a4432402b884206bc01541358676027a015c135005628bc0658a2b0c1a28dc516859d0aca28f404e8233147f08dc24f4a3d847a08e424f4a3b854e19d251bca350cea0fac4334a3587e60f9c3384a3390e2212c6188880945f108407280df07420e7c295802b145604d40788c390c1a0f7c2bf8a2d097228bc518c18f033e30b2517c2a70c6d28b6153867c8c1b225443d885306761832015c02b1457108426880f50a56119c23280df0186032400f4a298cce0fa44014a27803e289608f816c943f) (ReplayFast.packedGroup 6 0xfac35a437b8ef60fc4321435d856e14e4099809318b6157c1bd84a9054e0a6436e86430d1217640dd42b782660094442817300c1081614c865082670adc099414789c61d42099c133028e18441f9864f0cf61174099861107e60f7c10281470b06108451a839d01c2077c178866d06ba11e22c1c1330c220fb410281470a7210a42c18233030e16143c4885c8c430a9c3274611840a04cc306c429029d182e2ae88a6840b081415bc29f026508160998147016504ce09982050c1615540b682b70b05182e012814704d324d43064133840a01842108025028e182c214858303fa09a40888a1f082206241c98513026509a615d82c10e561624401851104d1182e385886e840b0094046814782e6018410281468bf30fdc15943bb831a066c00f420587da14e42af8205095212dc39283bb0126316c0dd85d9054e1b4a2ecc553038e103e23484a087770a9c32042058e4a0a6410242fb82da04dc62d414780c214e417d896f0852162416082c7057622fc088814712ce155430c42fb80c20bec04c43af854e1aca17dc2fb07e61acc2148583071a0ebc11987890d710bee29c855f09520bea1c5c2a70cad0bee15386b30d7205b42c18553056f0adc30c426789a6290c1b284250672103a034c2c10c310186008802500c2276c4c18a53138d018601283bb102e0184442818913ca1e4409489bf071611fc2058423071a0efc17882fb00d207f415f811104cd10be2698500877700943c8806102da0444225808d8c4221ea034c1890bf217646148217098202340348c7b0c150186012806113ca205c3c889bf0716108c049818102da0efc08882f104cf08ac19c871113ce134c1b24257874611a412b425f896a1a92030c79100c2009412f89d104ce1bca12fc0250ad60e3452985350db227341f78165054611143c9842b1336024c62d81bb04330e8c1dd4061804a0184308880e80c300943c8806114a62362030c68702521e5c15d809d022207f42a282c704be1624049844b00c210c421781810c46086410b83bf081602340148ab28f2f0b040b68111047a08e42258409093e27323c8c02512fa26344b98583071a07f4119898909861e2626f849e8eff0a7c43e477d80221dd615386da8883110443a477389661dc619f847e8ea312cc3524581853e1602175c2eb0f85181e30388948e730e5c31246c185ee102c36083b28de30afc36bc1fd09851ab609d83668d4b11fc27e820f09851a1e14b86f281330a6404c439b853e1eca1c5c9e5137e205c351894c851b0fc41f186c2840b0a9c343410989a6081204cc2a70d0500960128011013226dc08488db051a25d404c8025002205cc171428d804a004404c8397051a0b8e43e829d0db50a362a780d4821302640128011052e1b6a083c2c10e5502660128099020e220414e86de820f026401286df05c625244dd810912f2041c14689a102221f6a084c39705ee04c408483b085c705cc04c80250ad6108c19489bb13c6204c36f8979072e0e2c62d80b1021a0eb2131c71103610266224809881ab316c06a8c64823f12d423f409985c6009408f839b0a9e264c160838d01321cac3fd8867126e0624141840b1346098c4b0409990e2201449f8739137206242058099080625b21cdc025023e0b8c1cd86f1051e22c42e688c6873721c441886ad10cd0b8e012811f08461b5c4cf856b0652117417187b9100a1fec3a887ce85c71a941cd82e28ea3150c45447399322261c4de46f193be21c236bc11f004a05b408886d70de20e5c208843310ce0a7436146f18d6a0a7442c46d790e20a74367439b8e2206242be8830823f05cc008839b0a9e05b40498c5b023e060401e80eb077e0a2c178808b03da0cc21cdc0250dae1bc442b839b0e7229341be8433126d1ce635689608de326444b686cf127e0e541f2891a8daf15ac2118329004a1bc436b87cf0afa2052378c4230a5e15ac2a7816d0126316c08f803d027603ac1458177003e311c05e857506dd1b5e01284230ad60ca421186d70126060438882e28daf237c4de89a30d5b10cc1be46a591be0a3c441428d8842032c38f427b89ca2f4a12ac4230651009612a8025051a09ea2fcc1890482085a12ac28d0d4a0be412a427b84f610a435685f9026a0be437845f98a9a059421485f88d5b1b5c17c86ac8daf15340b285f88d470cec500427b8d461b5c21481350d920df4652827b0d1d1b5e0b28429088a0f7c1f4837d026a26c4465858d0fe11a8e21486d70d46150c1cc889901ae162236bc42902ca11141f4837d12760dc445746c18162060406d46a5851a1a941be86d70a9e05b408880bd0b1a1b0440646d78d0e317446246a58856147c353858d13fe0a5c46245f7807a022a2c1c429013a0afc16081110b12143c208428d8892009414684290bee160c3f487ff0cc60e1436b45838852160c19d865518ba1f7a2fbc8570d490a3639c85f705191b5e1f4844284cf10a413345f98bf2111212ac9cf04aa21e414e86d684ab1534297856b04aa024c62d838d0376272c2d383a3188e11a417747118672091410d8063077e0bc41b34025889205b4088856b08460ca438880251002051c4064025804a1ce40a387ff09c60df42c5827b0f951ce6012865b18ba1fe2388c16d022215ac21183290d831a94353837d0d82051c20888cd0a1e1c444c946c18dae))))) (q (q (q (ReplayFast.packedGroup 6 0x22544fd89f7031209ea121c2670f82090c0c4880f050620a213ec71b0dae01a41a2871b01aa146c008841d0f820cec3e5827d01c91f2e06a871b068a1ee403487c10676146c008841d01921f2c3e681110e2e09f407047cd883a01dc0a147cb826e0b3c15d434580d2146c008841d068a1f34008841d00d21ee428d87cb02761f3c3ea8c6c8f97289415f823301d61f2a3eac3b506dd1f3e20e857508ad1f36008841d00d21ee4512851b01d60d1409b82bf04661f2e145852518d91f0644b887b0506214a3dfc13702d91ee606a871b04d11ede008858f0fe11ce609b84568e370044034858f083a146c0b68457026e0cf619e85ce8e2f1b5c1c9829d0db230c435746c18e2e0272358c541135d008e437887b086621bc43d802310a51a862d2867e8a3701a4267c40100210cee0c48803056e203a17ec1370571099e5e38bd1098a2f4a121c7ed0312214a06ac17300d102ce21982fc812f0e5c1ca899880d30354059860d04ce01a414f88770486213a034c09701aa02cc30682670022164408484d30a3600442c880690bdd099e39c871a82830a7c3d840b381aa025c19d84cf002202cc1cb814102620bc414f8267056e1ab442342678022107413340b381aa025c19d84cf053e02ca034c0690d410df6212837c8d4314e44e044cf899e00422d4c2a70ca9133e2c8853502121b0439c85a88677025c06a833b01aa105614f83af854e19ba19dc011075e164429a810908ba1074350833b099e07f415f8111082a0e641538c5b0d6204dc3a846a1854e1a82378c2990f8d025e06a8011012e1edc2c1829f10f20adc378886c8f6f182406a4799853e1f022c1c29f10c1025e06a80970b051e5e1dd8092812f182439c80968b07160c306c2a70d75160e2be86090fe915f60a382a70d790bf61cc82fc84bf15d41b241b1912e15f441c40d581aa097c09981b10c1a27441cb85828ea30fec15c460d81aa097c09981b10c1a004226ec4dd0af518361fd860d092204c2306c80f128a102c0c486c110f506c606a825f026624cc4c68973067611740d884cf09ce07f44c48411947a027212fc0d502660044131825f13a204c417883fb02da08ae1cb841d0222104411584250672087409c836684bf097c008860d002210741fd82b9027205b212fc26304be004404686f1872e0eac17886ad87f60cb22b9c4570aea15cc41d8c4a89230bc4196425f944a004420e856b0a6a097c407882909c61bc4088822b067212442aa86ad0e82316c049813b0f2e0eea356c4b5023e165c0c082f10d5a036a248c5db0fa9097e24887390aaa14d45128011083a15ac4e984e304be1d443c94797988e0d9a248c011083a1e441cb83ab05e205b4088822b06720d941b38575027212423c8c61f11b2274c2a2836084c7004413186b3131d1df62698c4c84c71fdc4c68011083a138c3be88630312098a3c4c37b144d1df63fb898d09c6097c3c08a25002210742b585350afa230c2aa875198b6024c0b683bb0276169c18083668e230a74431413387fa004206ac0d505ea1c440998141056e24f2388c96b056e25ca385c54f14090bd6029801081ab035417a86d793660adc4e842f580220bd4359c4d30d47164462642f58022107417a86a500c21a8c15b89b48d47138c50586a310051a964cd89d30a86138c2c382c10dae0272351c263075611cc352460f8a86151446742f592d6263c2a1897308660bd2306c4d30b7f089c62543298a96114206ac0d5065200442df82b712cd0ca600880d5065216fe1cb858f083a183c212816d02221042194c56b0022107419485bf056e25a22dfc5bf0a96138c50587ef004a25922dfc4510021035600880d5099b153c228c58f099903562b58011083a0ca406a854b08a223544e785b9139111461c685be81ab035422888d481ab00442b5841d0652183406a828f0f9a235c0c4862389c6098a06ac623118a20bc1ca80d48c4700442b5841d0652188c287839513320b1c1b04623802215ac20e8329075a02c462d857d10f11836008858f083a15ac19489ff12e225bc2be88b88b07263448d895a8267266c48e894480c30e5c1cc896a804b129c27086a4802304cc0088061004a1df44ed42b78866160a12dc6db07d62672030c011004a04cc03089f104b605cc0088025026601844f8897f13861c9412d413587ce188a030c2b700c204cc00886a30d6618341f986d103be04d435446b382e61a8e030813300221842306c29f0c1a21ca308c61107da0fcc35b4611829e0a9c21486d0856f01840998011056e0a7c30883e710d10ade0b982b68c470fcc36242b780c204cc00882b70636053a308c86906bb10ac0a742b793fa0f9c4b140618266009400880610a6615ac51289c7085204d42c1895313560e341be839d13da0d744734133856e04ca2e2c5510a5a095e23485c48267009409982570beb0a74371458387321cac16087fd08210dee23581c109410ade14f825784ae04cc51d82b686bb09cc48985f5003d095e0b9813304ae0adc15386de84af04cc12b87b910b20adc1ae8871072e1a8c0a3884b1106108c13382f10aba165a1aec25702661ee442c82b710e20e5c3518131028e212c17888830846099a12bc35d056e04cc512856b01260604152837b08fe160c29a84a90c220fc412b86dc8c2314d44bb825784ae0eea2c1c28d12c2) (ReplayFast.packedGroup 6 0x5bc3ee8403020631943f38525094e038418987e482df10ac2a187eb07c205ba2d4c5a90f8e17fc30387ed04da1f94304858d0b1e1fac3f184a7058e1f9c08183ff194a1f7a304c6070fda16a43e380bd0a9a1f7c029873b0fc5181e2d486f08bff1cdc2d482950f8d16a62d487ed0a9e03643f580930c0e1cdc2ff84af0fcd181e2d487ed0a9e024c62d803d01b21fac13687e5094e1f9c2ec81c7077606d414545ff8aa61cdc2ff87eb01b216a43f645ff8aa612e425a87ed0fca064c05e85750ada15a41dc8c5b015214720d8c4b30abe143423b40d58362035227dc35309f516f620f836e888711742de847682df110c279858480a3026c02840f9870205bc07c45e786260a4a2dec4c3030207f4111436989b21eb20f1c01d03c504560f0811486cf0da42bc836681f3124c07c85bc8bcb00cc63145dd81ea106c28e45bf854e1a3a2d2c1950125146605b83ac84cb0eb41d5826505e21cbc28c459b885231622ccc0e70b6515f62a981c701ce0a2a2bdc1ed0515093e12784ed0a090c76268831d0e850c2e232830b01e9098e1318be905ae2eea134c21504d10f6e29c83da893312642964573858a1a02175c5e705d626fa2a4c3a305dd08762aa880a840b087414f820484ff0abc4d9408383fe09fa027c0850106013a0e6c2c7058a1f12041c2350e7e08440414029805207320bcc1790415147e05580e8834f00640d3451b85ca007a267c34f000d123e075828a80bb14c42cc8531057a0172133c58918b2099a1edc5430d610f462d98c5b018203a20bac17505090f3616288f686770cec61c439b858e1d5a1c5c2c512050d1614580ad0a590cf616284088677030462d432381f6119423380db05fb030400f42f587a20f3429642eb8856266a121c75904850b6649184e7123d0af62aa8708856f107415e42b38b160f044e6842913c10a0e038848e84fb0b1444e427b87da226a133c54111d904ee162813a84c70b4c16a8bb084872584219896c8457147c36784330d85089e11382d305ae2ef2113cbeb05aa2eca10ec6a10b4a2912102c5a5054a18da0e8c1d1052a0a5c32641d18d260a8c3b24189854e0a641528638828f0b1c16288aa827723e421988fa827307440f481e503b22c9a09bc0a90a59044629c860e81330b143004091853e17fa015c02307be004420e809900460f7c0088243004602440158555022204dc3f9813907e2198a09cc3df00220c8c41341378046044409b860d02720fc414f867a827300441ef860d07e2289436a82a5012619240b683bb060208aa09bc02307be0244088802b0aaa004409b832313f504de008802307be02440158555022204dc20e856b048a04e444a81891852086c0fe8063013a0b0416c815d0ae504e613d8022822302440158023022204e41c583f102761e642aa85390c320b041b0413b8ee6199209cc57d07e204e40a3829f0cf904e61f883df0aaa1dcc1c686ed0ee212dc196890b0c960c043c44111812200ac0118011022204e441484e3098607f4167809c8273155413341118222008c048813708ba00ac2aa83df0022099c0468139112e062424884788273155400882450c320b0416c815d043a109409c411180460244015855507be004419182628057008c09b802b02761b5c14f82268057008c09b802b02220e6c1f1829f0f69044608883e30c16051c4364111828e160a015c023012200ac08886a5056e200a088c3df0f6d00ae0488023027600aa037c11107c60fc4364406187d61af2015c6d7026e1a940308a2507be004420e8109048a0814015806e840b28940ae82d901d60b04360402b8056087209dc02307be1edc048413990ae294209bc3df0022107462d816d026e04ec22b85750b7d04264c786f507ca26d2048c02307be004420e809101331644269845702da04e40844091812202640b9821481330264048802304fa0fc4102427d8f920a5c32b40998046024404c827d07e20a64347427d917e0a5c35d409981320fc414c81470d2106c60d883e307e219620d8c7ef07d6195a088c96707d61aea048c02302220bd417583df0022090c303845d0022107447f81b1031223f41cb80910c4623ca13dc01104cf0f7c191422790d60adc43b411182e6008c1ef8011044e0bec099821d04c610940b681110d0e23c2088c11114a21e42113c011044e10ec10e4227802210740b681390876113c2ba8109844e0daa06ac7f710060f9433340b38a9202ca034c0e907b1008e0348023099e0354008841d0211035629980110b2215ac20e857b08761772011c0d5053e008a06ac51b00460354034826704f61824449427b84f6004420e845d05060acc072827d05e212cc23a428388ba28942998011083a15ac0648283073a155407082f10b8e11d425484b3111d0a0e13d860904fb21e443685cd10a109ee0088243883a0c3463680e5073e090c2ba834f06c9099e01180d50c1220da121c41d08ae04fc1a78366842b156415385e4804701a400882150a361074011810989020bf40b6402380d214cc00882150b22042428d80d50486099c36b80230f7e173c0b681110e2d099e008851b042a01a42c8833d0f7e090e0088591083a115a10ac51b01aa01a42998011083a15ac38d87b9144a09f4240839d0aaa166c06480e102da311c3e9846d026e04ec10a84ef07b615cc1a68243104e)) (q (ReplayFast.packedGroup 6 0x16aa1bcc3790c960a743a9437985360a8c33e437386e61d3414e864486e70a8c14d8676851b1b540eac6e9053a222a0adc5410519017e0ea805e805711bc015402388de008a08dc55102b5013e08d804e86a315442074037827e00da18cc39d0ca9099e6308266836b004c0da41d183120742185c5911099073e0e7888114820c6444a83510aba0c2c1b9435186a20c6444a81cf11020fcc33d430b839e0c2c4404351863215fc44a431986a20de2185c1650cf509ce26b831906160a4c2958467084209cc3c74379889221aa1b9c1cf088a22021a8c37308060d4442f43738cf60a5c3e8883486a3073c440867b02ca24821a4c46302a208ec24d41cf839e014c44a434785a613f2170c1990c5d0b762a8839d07a509ae20c826a83af14cc0eb42c9859227e427389fa8593138c27289f6851b117c27384948507019410d426f861e0a4a12fc41f01c109661ec80a500d109260af8c68843f10fc3d3415582aa11b41e58015019d083e5998355166108362748b9e8033005400c80d0840f031c060825684070d3c1b341ef83fe28aa0f6c2f7076102a6054861680eb029c0904037806e01d20f0c019002606aa0eec4d30b2230ca0ebc59106f1074e38a89c2832f13540cb8258835b177420d82710a3a1d0a0c5c09305860684073801e82e3143c1d6415b88d2126a0aac01b002e033a05cc0b701721c020a6c5c1029a0fc41f9896082a71b0c36740a183da02820a6c5c1134a17041f7896a8297265421589b8824b1a9c4de411d823a1b8c35f83e10d99047608e828d0d6904761f685ea822f045c5c780ff1645045e08580fd16310436086818a822b15dc12f404789b60a0a021c2eb0b09003e291828680130b1c2b940058aa60a22001cb47169600140078b3d00122c240e9804706e6010c0014005800a2d0204dc17700590016002809a801f001411d8b50800b2d2c5a38b4f000a003c5a040f78b22140202fc373091a017c3028afd191a077204dc23116a1025624b8498801f08c45a88b4706e6003c0048b09045a2cf4249809a801f0254007409b83ae000a028c5790a15003e58480098012003c5a64009969e2d1c0048b4a808f026c5a5402d988e0ef2007c32b168a2d1c5a582dd06e62d3c016800f168208dc11d8b3f167a05c424681d50405010e2468b4e805b003c0048b4d06562d1416e837301462cec384802d022a0472007c009169a0cac5a282dd16a200142798b410146003c59d40098012280a007c1e10085002601a814b0012003c07b8051024a0dcc0aa83c3078e2cdc02c80ab046208f40e58b3904762d045a18153167a026c02340f7806a052c1708b4907be0dcc5a88005090e2d042ae811702aa0f0c1e38b3701de016407583470fa207bc05680f7093e188a08bc4f3090e17ec08b8207039601620a5c14b16a2121c1c884f30bf6045c103855d039607640f084bb167a2cec23781770359052e1b9805102b60496246811d84762cf2028c5fb04de08c40288b4080bf026c27c838e80a308dc11d8b3f167a05c424681d50299010e24387090722286c25e400583ca121c27b809b06e60124002815b0bf62bf408b811d0c0a12f4260821f071e017c0218aba800b13dc04d848706e60124004800502aa17ec57e81170c0a2aec260838f00870b242188c60800b002427b809b06e60124002860515760e3c216854305921622002c2dd168a003c00284f701360144124820d090e3224646814b0086053425e8b09167a11bc01a81251676083c1198b3e824b07b4045405186e617a42f68afd024a0e4402882db05c20d441a48b488e6f024c62d86fd807a034237dc2a70dc919b6336829d054e214a159c5870a720aca378c3f107e625d232bc4d504a21bc2327c2c7058a228a026c2c70099062e0c58b2101fe2e320c5c10f031509ee0a382c50e6e0b1c13d462b8c56193c37e80b90df5193e05a80b70f6518ae32b862b0176193a3acc42306c919b6357829f0cd91d5e2e589ec8e7f0e541f183aa8def26bc25b878486bf1bdc1af4737858a0b1c45046f782ca057c37b435f8c86058c314434786be0d1a317c30f0c5d1826268831301e509961ca8264825704ac30442b988020ae20d7c313035d1cbe2ac82048e37136c61b4719858a161a38bcb5d025e2e9a384cb3b08e62d12378c19504451b5e25684fc8a0315e428046d5854e0a7c33b46cf92ee0fcc35c46c387da0fc436e46c18e3202e438346bb87da0fc437046b187e21b1227dc4e109f61582221c23f08851a960ff8c288d4300dc03d46878332136407d4681857a007a332c4010641198e3de883f03fe22320a1c579028501de0178076899f133c17280068cab120420c83f5007e0382317c4d701e5108621080de8c4726bc37783e51311183e2a8837b081e007a306c1c703e5182e25985968c132d345bb812d16f9181e30486070f421eac25387a48c131824305879f095a1e72305c4a909661e8a304c4b1096e12e44f546078c0e27cc25789ec8c0f12ac25a89f8821b03f4085810d162d173e20085ce8563097415845ff8bfe12345e5847317e917fe5e2847317b116a633a842b0ce102ae05580ea822b123408a815a8b1b05940b1862e85230294076416f85320a7c415414182de1fb42d4814082df16a43d8816f017a153c3e382910ca905be2c787e30b1a1fac2bb84490fbe) (q (ReplayFast.packedGroup 6 0x5460e38150840709b433c419f8d7625ec1f986bc831f067c0c7801e81e301ec06780f1040503ce187832c81e312e425882a90dd9038607880f30a560382101c07b019e0a9c10142298a46088e25d85b08407191c256864a81f713dc31640cf800a154c1a4407b800a1344351807a816f0fec19a407b800a134407d841b035a004c03d8313185a02dc0618420816f001403d85e70a46134407d831318761c140d68013083630b405b80cf01be15dc32a8909050d02de002807b0bce148c18987050caa0a2a03dc00509a203ec03d82510332088c11b850480f703ec00284d1083606b400d807b0a2a0ae400284d101f606b400d8559040610dc1a68407023a0a843368c23184a0d545b98077066902ae18b81ac80f703ec2ac80050406134403d803b8f5a09440cc803b045101ee2ae800501f609b42ac82b9000a134407d81ad04061564203801300f605ac05b80ab071d02de2ac8407071e0f2c178829f075e0ecc39f80b70ce10f2e26880f50e0a0cdc291857a8573001426880fb035a039c2ad82c30582162421282cc8257118c2f540fb800a03ec2f383130e5e1c140d282b881f7156407d84070c0902ae055812a81f70014268872f01f606940c9831f062f155409840fb800a1cbc26880f3062e03ec15cc3cb05710c7e28e827101e90c7611d862684e7154c27681c90939080e187832d061e134431784b7063a1eb41378465040601cc1398407063e0f1a25bc26f08ca0c3c10180bf0c050c7e203826f08ca148c293852b0a62039c2f28602819f0294067803d01e603ec18f8270879715cc13842b98a4616c2098c0e70b61027e1e58136800b04c404f86330009027e0988629095200140b98564800b04c404f800502ce0ae2083c1070d62258a098c2a702621b5435b855d04c210d436843338c621aa4032865e857b0af44b283eb0d710af61f883e30d8d04c625486290d6a18a42548005013e1acc2ae82a70d560bdc09886d284130284199416387e60f9c363414d87960af204fc1630eea18440b1863302c6027c09a82a70d8a243c318409f8c22027c2998163096e0fdc14f82090126066c0c6816d117a0532319c29f02e60822308c1630eea058c30845dd8db60fb435b409f82c60a9c34e82c5013e1b421aec0e70e6d058e25486290d8212a425b86290d861574153835d07ee077c355829f0cf2024c2d28173033619840b5863300f6058c2ee46c3854e1ae414f86790e4a1b4a360c2a70db9159614f856486bb0d7436346b5854e1ae233dca1d0b0d12de314867b0c5212a425b82a70c8d19ee153867a8d03007400b81aa8cf7191425886e48a8f151c4db42a184560a8421f46778b7a316a006c00d009d122616084888cab0284198462d8ef20f9c3bd462983920014276849e8c4b010401f80da83c7005c0f1461798b618b439b4605866a242c02c45bd819a1812217c591085d145617e8c5a80a30144227437b86f619bc1f5885486f70f8c1f88670843b094410e426b8b2210ec135414f89a60c342de4005829e001425984a906f5053e00284b70966003c0a7437b854e1bb20a7c2a70c9500162f684ad0df6053c00284b907f618a40fac555038e17642f5851506f6166400f805704620ccc02081f4800b00142f64605818a007a002c0050c0914661ca851883770e54312410787d60f8c35b4005800a0a9c36240058376185c25c878b020e1e2c2198005117a317c15d82c50ed1185e36a85fb838e154c14585f181d615ce0528c5a837706ec30285ec837715cc0dd85f08ae712e431481bb8daa154c62d85730126071c0dd828b06a203aa007c1c70bd6145411e800e8bd30a7c434414f829e276425c8795095a27542fd877e829f157430b85e9029d185e30b84b90c530a9c32246178daa17ec302c4ad0df517ee049819b0b4a154c0e3828b036a17d612b8a548257029409545f1854a1e7a2f6c2a70dcd0d161a2848e8bd7071c52a45e988522712070c57901c116de0b68c5b06a7029c06842cb8596166a05dc3f50175083e1ce85c4841b083407f820f0b6e0d4c1ac8b0c828b049c0a244db81561c7a183c4db060d17760328b6088bb021c011441788ba105a221c06306720d9a183c44309f9097e183825e85fb031c17e420f841e2c2a2e8cb1b02162e422e0c0ff01fa2c92038c07109b608a22d9c33f070516ae20c844e8573106415c43438626100c62985750aee0d0a2cecc1f181613145f245738036142e62d81bb012510fe2ce843f10e113a616a8bb4829b15541ec85b30a520532123c241048e20a210ec4d50bc50396200841901c9053610e8680823b053408e420d89d208345aa83591745140611c8233013913de1f183ed0f0513061528628897b1eac1228740897702940754499900e316a1dac2d717e50e9e1da83a6892f0a7c51644958dea0a7444b4493985e279c4da83e1131d119e16a82c105a61c5c2f8445f8ed6278a030c3e300c110fe2198866886300d4190442d90521804411436b86d610b434983e30d0910b61f283f1119d0dae34188b707d6230a1b2c36b19820d92207c5410c390f4e0898c94878717441e142b182260ac201cc2c500710f1e2aa8183058502ee1ce8376816b02ec36080b7016a218a05dc6bf0c6a02ec33f43c390860a7434f43bd8bea22121c8c9e707de263a1c7c5ab071e0a9c383438f853a) (ReplayFast.packedGroup 6 0x43408e81f104c5043e0498121080e154408780a108cd033e0678093033604842db426789661b8a067c093032a0f3c049819505a204840cd818d02d6043c0f884a104ce11ac258857304c6033c29f86010721099e168816b080e103425885730b46316c05482a704ce10941ee85370b0e13cc14b88f2881b186c168816b0a3e172420644a1812607c4168816b0242128423583a5023a098a250c09301420484203855108cf127c250846b09be14ac1ee80c9084a051c2c5410f82d60484168846b021e042a206c467081a1652233c16b08ce00e22e7c69b194a1a5a2e2c2c7007209f428c87491175170630a8519052e2302258c2a7028d0486049818d03360484071cc2d01c5117e32784b1028d0e8616885730c9e0e0c02641218126048462d80c5031a0e84181832c8243316c062812107ee100c064814705d6117a2dfc6910c021a322ddcc0917c2131460c45b1931a0abc481410f8192051a07fc10f172e03fc597410f8202043c58a457b85a205ac15084b90c9e15ec5df43cf81921a7c349825d01920024333869f055e1bca124c24907920f3a124c8f7049225121e7c3cf16cd168e5ca80fd1771167e2b9831b173203f45de410b8b3e042c07e8b148b3f2e2c07f8b1e8b2f1ba414c868a824304840b64595854e0a5c3864581886e08ac60a457b975e13e45dc4573973603f45df44558de61b6434f86e90d5e115433343c5878a0eb22aec36108be279421589b280870f6c021431b8636049203ec07d000d117e0888588856318d436c869305621a7a03ec4ef00fa07c402240dd91be1b8422f89a301ba2e922adc8c311b21a644704547988e082425041c5838a183a29fc6ef13120fbc4f0439187221bd228dc5770aea186c195836e89ef1b6c25386dc863713dc0a584a7063513de0a584a70a8d13d6172832c89db20a44fd892509e223ca165c6510ca61974165865a897312e440e44c791b624444eb84c7102112e647289ef09e2245a25bc20118b512ce65286cc887710ec22940b391ce26ac05989c6895b0b9433b42798a4a0bba13bcca50c8509d613b827904ea2e5a13bc27717b512a62e085d0893b006c00b80d0824b1a9c4d18433024911ae0498c5b007a31121d2c55107b2024c62d83a50df9104637588e901ba26b21f6c97f07c226a21ddc3bb07c218044d643bb8c0226121cdc9e3194a26c216fc927086624a2089c11908ad020e0898082855314f41f3855e842b0e6c42a83e710b1039607282a90322036a064c3bb0192156410a826d03a1032614c82a701921a2a0b7c4250615032610a816f0ee1030e06480c304e1011e16f851b008d0f2e4f785b913d1027e04f80d082cf059c3a843bb853216fa1d3c19d0c5d0cee2688c3a856f14d415b424b9412092a0a2c2e7074d04de232813681030204017c0130b2a15c42b5802f0062051215ec2bd0c450ab619d80928543210431881650e45092e2f98700846f08dc1f183f10d2d08de34a83eb11f107ce1778525094101c6125807082ff092c0f9403f988e00fc19040b784da096405b40e385520ab205bc23702fe038c05b816f0542156418a40b78b220fec196877d016d096e29a839d09020c6406285c4846f038c0bf825b04d5038e11b80e302de067c1ef8135053216fc1d7c4910b2d038e071819f82de15fa071c3df02de0a642df819f0b2e0bc4071417f82fe09662a981c7051609642f8417f82fe0ae21d0c5bd0776036a12cc553038e0a2c2ec80e70f2d05fe0bf85fb04b10d761ef8457023905fe12c85d902fe17ac2358515038e154c1ae828a873f0b9c198425984b205fc0b78559053216fc1cf853906d6157a1cfc16f0d5a0bc42cb819e862b0a641b5425982fe08de0b78299075e15fa0e0c411038a28fa0bfc25902fe0ab407285250a560e841cf80cd003e0eec11b417f855211ac0c681c1147e05fa154c315060616f461685ce84b3003c0b7825907da0a862af853d0a7e0a9c3424259801e096211bc1c102fe08dc24e425987be124415040e38aa20e7412c80e285430a841f6813485430a6430588dd07e61a3a0b7c2a9000a0624136800502de12cc150425b88320f2a09ac13504b510c6180850a82df05bc00282b887db0e741fb855104b2316a16ec3f705b9065e173832080c301844b483f10d9502de01080b707f615440cb8430875f0ebc1f683f30d050e6e1f683e310cd0c8e04981910a290c7e12881950cae08cc0f943098636151a0cbc2e700d101b6036819680770b8401d416f87360c24268816f09ea0c8c0c9831f00360cea1d7c68907e222ea0a5c14b085219aa137c51d052505be1378005075e12b42f7858108c205ba137c39b06120014317826f08ca0cec10a415382a612a420d44b189520132184c39b055209b4184439b875e12c2184c3af000a0a641cd83088963001414c82a70b3d107e269841f061a227a256c299053e20ca1cdc005012201d662d807502d90c261528309073610243b0441b8de217721e5c55107ee0e7412c85f8875f093c00281888693024c62d81e10df90c2614c875e8077135401d42b98532168a107c533041d0aa6002821485430a640cf42038b2217820cfc2a70d1504de18485ba81e304dc06840cf82a612b40cf407b862610041568a3101c1001615380cf000a03c414f807b095a080a03dc00500f603c414f826d0cf9)))) (q (q (ReplayFast.packedGroup 6 0x1c425c408f804200a41688009009a01dc06482c9089204dc21b808f18362fe42398471021d023e0928601029501de09b82d1183e01dc18d8437183901de064844900ed002601c81730192051c12e8449001101de16482b280e3138c1e588e280b71d9c3b64055832a01c2026c029004200e42348301014e1e34024400984fa00240b9826105bd00261f280088053169401c8021005201dc09084490036007428e82f102e6016c168820b009a024c62d818101da02c402a808f066a07c406784b9098e0fb42ce84e3182613e45f640cf88f20efc22d839b07762772047cc1718322e5c2dd8c01090e104202ac25d04fa00241f28054809b006c00e80290a3a00e403b812108920bc40b982d100b6001c29a83df0656089c0c0804d18b6311c0588537055d013632781e7009901de01482e9019200843c689050936051c2d285370aba13b2014c03902e6016c0108093033a029c03b8029011e3192014c03900b6024c2d28021014e0cc400d8173033a01dc22480ed0051029e23482790935023e292852305dd01de06482c9028e0b445fe85a50eae1804276405b89ea169402d406997fa11cc5e74067983e30145e680f917b9016e172802105da016c3c6833104da006c22480ed007205cc014c3df0051016e01c802102420126172817305da127c4828093080e0822014c43705a204a403b8c5b01620b7c014831b1806303c5fc8c1d16de121c279835912ad00a621b8c1f180a30445fd8b7118362e6c024838100b6023c0148159029216b2010c0390042019c03484d308621d62035c3b307520eaa034c0390a1600e4010806700d213bc62a857506021d62034c2d100ce0324277814700d200e4218802080d300e40b981690a16006c234854901d2101c08e8b970b0203f45dd4067804200e4033806904aa148406c4069807203240b9833909be0ae42ad40678072142c00d84ef0476019c034854b049101a62c9800b0945019e093836302d2050a010c4df00720d2c0338021035203641ef85250a46153462d80b10196142c17782f100aa033a010c06704da0b441a58007007205cc03486250642008417384ef0a6a152c2e3405584ba015413e40698126316c0cd80c100d206c4292865500d501a612b84ee80cf169401c80a702e60d2c26f80ef00ae01dc0338093031a06740f8802106420b9c064820b028e0504034811c82830b440a08be916da08445f0406781de00e40538067069605cc04980a1039a04741e885490a15073619d81730a160b440e680c9028e30045fb8c1717b612343ab41cd88d207ca0d8c2ef0a1503be053833480cf00e405381730696137c19a805700ee0cb4178809303020674050802106420b9c033811d04f601a6067806880cf0b4407781b11812303460b806716d906c622f834081df00e40b982d106a203bc62d827501620c9415381b082830b440e68c09181a305c5b6835502810d0623d864e814f169405343258766230a053c3df09be00e40b98c5b019202c40a385870a1e14441d680a6862b161c16fc25d129e09f215cc54505710b2e180832c8573161c2c2861f0852176c47042b1876a2f0a157c3b30533090c2c4429189be045a13fc0c901e3051c0784263923227cc04c89ec8243032416481470782048212ec2c5058e226a124c4690681089e0fd822d03ed048606482c90bb623b2078c91911ce27c412e80f08223177c2e540f7920e09fc40140f192320abc40f40a78b621fda01cc1210072024c0cd85b68073029c029803901921a7c349863507a61b6201cc0a7007203c406481470222162408b842509be03dc2828453047e0c92078c121014e00e404982d107f611ac0648167028e15e407f81f10bc500e60538121012606040ce803901e20024158831503630ae40d8859681e300241fd846b074a03c40a9c6f50c021bba078c2990b7d00e60908093030206740788039019206d40a9811106c226cc3998519131906d614b836a82a726d44c785190e6904ee0da80ec822f04442c3405f982e2fa45ed8c0d00be300201cc0390c9e051c08b82c706d5045e0d885c081e30484049819d03020b4405383fb08d60e940788101819213bc1648c1902022e72078c64f009a117c1c140dd8de61a7c37a83870ccd029e0908093033616dc04980dd032a029c224818d041600242e7800905a210dc11582cb01e22f8c0ff868e81e308ac62c40dd8126066c09085b701e2029c049812118b60b44224816b0522037406c8537022e042c0f8867a822f112421b81a907be0b44224816b0276045c0f88226827700e409d851904f903760ce8449030213bc14882d102d610dc2cf83a10b8a054c30a831b07d20372087c4770636043a0a9c64f0bbe0132087c5890a8615142a088c881e3029c2248093033604842a5810318aa036462d835302da0654168819d0ada0f7c0cd818102d614d4058849d052203c422c85c50216186c0f880a10a3615ec2d1849f069a137c23c83c90b0e162c0b882de814f024c0cd81210b6e029a067c5370b0d029e0498195079e043c04982d1019e0674090816b09620f740f8846b0ae6029c13181530a7e141426f83c0814f0b440b5812101260654258819b07ba11ac30d832b0b46316c05880d1093a029c064834f06ce09242ca43dd88d6042a087c093032a0f3c04982d102d60484087846b074a) (q (ReplayFast.packedGroup 6 0x153c01f81330a9e195424740698026019c62d8093033a16940b9856b0a6a00240348555007e1ab40084069805a019c2d28093033a004c62d80b1030205cc2b5853505f605b4008813d016601a422e859106b901a603480d502120af4122821703fa02742ef82c1138e1cac4d54069878a26244c185df131d019e00480670a9e319429a8013001209b462d81730126030403383ff0a9e123c05089ff0ada00fc19840678026024c0c08c5b016209b40b9802d00ce1244053406787be00a4033806880e70f14014c38b0051004e03a800900e6004c2aa81c30133185c004407380260fdc1968c5b018a03ba010c31301c1004e004853518b60084136854f00e627fc2b6809f00261cda039c009133e008600485a500e6024c0ce802d18b606040588099016e1a8424e845508d60d341ed8021014207c414284890a09008619b820d07be008204cc2f1014d01ce01685a518b61a840668093031a067422a80e305d610dc0b5806b01322d8c039806507b60f342c440a7814e01a205bc263016e032e23c851308b60ec44c440b78eae177c4fd895d0816263a059c983135611f437440a788f20efc22d89f6813301ac38e87270e420fa421340739006203c40b8a29084d01c62008334806f00dc22b402d8b4a09b405b8099001200b4037c555059e1862016c02d00e2032c004806f0aaa00b4038853500e6316c06080930f2e023e26983010eb206dc2b685a680e701bc016807100121554269808f00e614d4053408f8622015c198407386ca01cc65e836e80df00b403880cb00de023a038c009016605cc04c802d01ba01c462d86a1000a03a407640ef86061e5a076c16b05422d94153833281d30014049818108fe0e0c37583f313b9037620c8166813300b4059826b0012037400281350b66026206ec009012b001404a40b38a6a0024049818101d203b406e83df005a02cc28585910aaa3134196856f188d02ce06e80050165037600280dc81db002407485550126066c0c08005005a14d40768167014f15c405340ed81ba02ce059841a80df156406a82bd046e01bc08384e7082d03a600480050126060429c855f00de11fc08340dd8abe143429d84770df5033e236873c819705cc20f407d83d6140a030c2c5056500b605b800900c2032c047809318b606340628555000a14d450184ad00fa00b2065c093033606340c0808f001201840028c2d18b601541ef8377026a11dc22d809982c61b02030c0b7011e0f7c004853500c2155404c856b029a1e5c623832c81330024002809303020264059c47f08ee116c15386ea80c30cfc03040a7813e316a030c559020e01842ef82bc81331bec04c85ec812b02542af40998132139425f87d8812b14ec29e82a70d8d023e038800880ef139425f4071800a15fa035c15f02ca1c9a034c9f112a627b423089c680cf10d41d982f71289017e1ce825f0b7a16ba02ac3030b790126030810880730fec2414023819a038a00dc509003d002601c8009083a006c01182fb0ea210ea011c0090a6a006c064859105a2024c01181dd0a4203640a3804b03e21782011cc5b0036024c0cd8049004600240298557033a00e40b985350192051c16880b100aa07c42f1856f0a16311c19683df028e0f14014405580960cc4623866506690126127801a8047002400d86b3001200e41fd84b70126067412683fd0192051c0cd81950302316c13f80b1004600a4024839710360cb2024c9d108162512014c98d08122622011c3fb0d5a065c241401b807200a42d280930036067400480530192012402a817300460af41b585b90211008e01180b280ab00e400480530036316c100850b07460fec1ec83d50a6e109406482c90b0901361fd82ca8093054c1638692805300e42858009003600a40648053028e0b2408b402981920024029814705a2006c277801d07f6169410580dd096e0402010c93d129e24ca00dc1c10072142c0048329007203240a380930b4a05e462d80cb003609b409d82d1004200a424f80dd014203fa014c04909be00a405083348053051c168804d036a10f402f40218b4a00e4049804900360024194826d027603240a3817905a214d401480a10042127a026c6f30d3e1ba420b86668053107402581f900520374085844d07121372024c1eb0462127a014c39f012900860a38290803700e40498c5b033603040e24009807200242d28010801300e42858009063e00240148039004205cc03b801b050206a406c844907be14dc2a5809318b602c418a81810532012402682f700d501364a789a7081226a2024c04909ce253c49c404992aa1f9c47a84f1116500a6182833a803700e41688021003a082c03b801b019203c401482f105ca0c04508804905b2013422d847508f2121c5ff8bdf16d21314109882680930b4460f8c0700e2122c2c340298072008400480c902e603c41688077003a082c00d82db039600a41c4850503e208b403380690bfe013416c402985a203c402482d90052013422d805505ee0cfc23c4055916a1fb4278895a80932ff41e085ca803703240b9801b0236012424f809301420474076840700a901de01c8009019205cc0a3825d035211241ef81bb04f901c6026891e80ab03fc2dd86f2809b208c4fb84f111d900a64c684e7131100260148301004200a401c8055026e01340048077011e) (ReplayFast.packedGroup 6 0x319422483df022a175c0844123853a18f2090c2a30cf1046e08a8746822f0a8c3384115853a18fa087c647053a1d3a075c48f047203ac144410b8126316c06380c10116123a084c2ff0c7d041e08382a3053619d2083c643053a1d2a072c2ff0e8d035e2a0854312c9030e40b866702c21bfa052c43705d6309a007c00f0892003c029800f06e2002423780918fa20f7c061822b01ae015c052802509ee024206bc22b00ae029436f848505e50296052844505aa0bca061c29d039e10fc2b380410ac6219a05dc4e70b09029617f86c880bf0a7443640578dc20bfc3654041853a220a012c95f10fd003e007803300120104012837500ae03e404683fb09ce1504230858502de19b202bc04100be003a012c00900660dd402f8024801f00cc004805701fe003c07d804106ea02340048433072a30d4336842f09be282a02bc0330012015c04cc0f9092a03fc2728a0b0119015e019800906ea071c2a9849509c600cc00480ff0a86161c1608286801f0104004803308de14cc02b855507ea120405d8375001e164405280c3078615ac3818c4708da05f404c81548187002401980f909ce030a052c3190902071c052860e801f010402b80bb05e200240198495001e1ebc07c40578066002407f804106ea02342198399186a015a061c417043a03f202bc0c30cd90106019804101ca041c00480f9077a002407d808d081e035c225402581f2125402b87af004a138427d80fd060e19b2083c0330082039400480f9078603ec1de808d01df0e5c21485410c3a294415584ea81cb002407780e500660024020810701f103be00480ef0066010407c83bd01fe10ac2a080090066162416082bb088e0232077c0ef0066002402080f903be19b4083c3750203118404640ef801200cc07783bc81ff21bc14e86cc81f31bbc14e889081df03bc1e1829d0c261b3202bc49501f2129c14e86ee808303fc0e38a1301ce183c02b8331008207da07fc0330012154c0e382870582283c2a981c7050e0b04019829d04cd03f6333829d0f8503ee38886be814b029407640f9912e129c44840f793ce26d424982fe81e325a44bd8613120103be442886f0c26210a076c1c7142500ce01980090126060400282a7054a11fc32440e99426029424740e583be19b204fc29f013e1ecc03b858281c31d540e7408f8aa6151a01fc045011e00fa02fc3fb03e900de0e1817e800f164426a80930322316c1fa80bb0832075c02f8037095a174c00340df8aaa024c0c88c5b093a11ac0c1818a80ab0fdc049803d00aa016419740478182011a015c2a50055037621c82dc81b7139436b82d31031033e2af829f0429033614f8a3681870c34200832c817f08fc141409189ca0d1c300402f812600ba03ec2a700f900be010802f0da9020615382a50c7500d615384c0805f024c0178033800a15fc1ef83af056900be0178093012100c626f84fc805f15640048268802f087c2fe401580b2020405f8033002a048c01880db0ae214a401a80df147218ac2b5820b151e2a4c00b856f06de0d3454b8a2106ae00bc532812f0e2607fc38740b780ce06e2010c0210192024c2ac8205016718341188a22814f0a7c51d409f853e217204cc41d0e720afa010c0990042067a04ec29f06f5026604984150ab219b40cf83f1053e073c33c84610ce5025e29580c30841023e1198235050d00861ef802080fb0a943224073848e12f2037c4b50c9901a617a828a80cf002429a81bc80c313442f1404d88161dda01fc0bf01460892016c02b0c9a1e1c1f4879a80471e044c184b5131d004e00989f0803b0394011801d005900a6014863e805b024c0c886768033064c00c402b80560fcc1f3863e80571e0c1f5864280530f8c31e401b81f61e6c3c383e10f010066138826e802727dc25587a88013004c12c8008802700a4009854d18ca00a41ff8013805209b400985350032108c004817306e2153c62d8093016203040c084cd091e07ac28589ff18ca13bc2ba856d07be026c284836d027e006c02d894f075a0e5c04b81d30bbe265200dc43705620c6c5f882d7178100660048c5b003600a42a7826d0a6a27fc2b68018803700a42a780130a6a0314066848f037e27fc632856d076e006a014c029001201bc0148c5b016209b42d28013005a00fc0b9802b016500fe03a8029802614d4014803f0012024c2aa818d009a023c28a404d81260604136802d009a0b24030809c809b00a4049818d007e004c0268514807f00fc0098029005a00242d28c5b04da024c058818100ce01a408e807280d3134c62d80c101260adc05b8521091d019e1648067124a20a44f9841713f5019e164806700d2177c26189f680d30274162842d0c0207fc4fb40679232207c35289f0807f05cc014c067014e00a401f80930012316c0cd85550026134c29a809f08d602642b682c3047a01f2014c0a700ce1694016801318b602c4359811d00d200a416283ad129e145c07b40a78b4a029c03340b783d6080a033c009005a14d427782c9016e15540338c5b012606040ce819b013a0b1456f809e80cf019c05bc02d012606040ce82c9013a0f6c38c4019893a006406740a7883e004a04ec91f1232177c49240699206241c1bf89148037006c08a406783be004a01fc3a7002714d400980670ad6024c62d81730b4a067406080690012))) (q (ReplayFast.packedGroup 6 0x112405e85750ada001c2318569003616d2003c001001a0dcc224854f017a15b42bb8c6507be0d0c1b88107000e14bc00780ea801b11241b88007001a267c2a78c6507be27fc2bb8575002a208429781ad001e009401684e50a8200444778288802315dc25d84da801f003c0ae80af0a5a1164008800f006610fc07081cf0b0a132c2a08662806700cc02b80f1020a017a019c29d00661cb43d384e508821962019c6b9022a1b1a006c44900020b8c3e883df05fe21a414e86c4800f153c297800d000e118c63280bd0aea15b42da8569002a069c04d8069068900562a78150800f112400a802d004a13942a0816b133e001c16a8586800f034c21b84ef000e2e045e080b9045500b602086e0803b046c14d81168037069c04d8344802b11243e883df001e0bfc2c6400f888a08ac14e843e801b0004171800d0892000408183df05c60a841848444801b112400082a102d6267c00085a101a61f441ef8b7f06361112003c0d700b6090c2c24001824a001c2a9800118b6081c0e48287047a1292000c015000e0004092800d18b6024c0d08191015200742358038801b00540038001024a003c23783490aa61064240825b06320fd42b6880701261a04045834f050e044c0064015800e049462d81c901d1004e32680130df1001e000812501ca14d40078033008e001c0b9809318b6030406381810162013400d80dd005a021c00a804480371e942ef87ab0b22135418e801a809b155409280e50a6a003c019846f009a022c14382c100ce0154035823d045e1f5a035c46f016e07741c981ed00c5019e3d284090f51001e0078125008e11bc00380df069101363038030800f003c0928001008e0394019804d000e024c0c0802c809b00040238319073a120400781250aaa11bc049868100ce022c1a78287100e31dc0064047800203940928535001e00cc02381730126048c0c08521005a0774026806b00c6102c02ac2a30d7d01363d4804d0f01011e00080e5001e00cc0a0813f01ba049c32687870a0e1e044038070805b030c016811f00d500c60398253026500b62ef87a4803724240ba40138f0e141c3c04001824a316c00080130036081c139401b805a049400d846b078d004e0928031012606440d08c5b00360604072800f006611bc01680df027a037400987810816011c3bb402d824a00c4049819118b6006c0078054803700b40928031012606440d08c5b01ca14d4007803301d2028403a8407023a006c044808303d2079459582211622029417e8207011d02960b5846b06a62c840868b1d025a18d2041c0e5006604940188c5b0126064401680a500eb05cc0a3402d827e0394007803301ba1e1c01682ff0f3501be4c689b3022a2792031c2a30d5d00c60978001024a039429a800f006611bc09a86810062018c0b98c5b05fa05ec0bb82730aaa0a2c14380b1030201bc2b582f5065a0bc4065406f80de08bc403813880c700040978135001e0494237834901ca00cc0c0800f0046049403a808303ca0a8c03140838df21dbc3d480830f250376255813a806300cc00780e5024a11bc0188173021604742a9801b09561bdc17f89e08063003c23781e1006603940928031095603742a9848f011600f462d40dd8dee278437780d187d20bfa011c0230e8101be3cd87810f4a1e4c077876e80d70a8c379403f8f4a1dbc19e87a880630d7c3cd802d121a1e1a011c2a30ccd000609280e50a6a003c019846f0b2601bc01181730126316c01e80c300620c8c01f8607096a0d4410c879b0f2610e40508429000100fe29a80930aaa0c8c0c0817300d608642b7803e80d713bc1648b070e36311c0888c2080630604237808b035605ec0188a550c0d00c62aa828b04a601cc03580311079030e3d582a30de901ae56882f517de0e442ef853e804701bc0728125001e00cc237806b0c0e030c62d80b1012600f40c880a901ba034424e802308d60b340c58483084a0b041ef81710b11030e00780e508de01ac303812518b604d40f0803d011617d2035c06f0aaa0394092800f006601ac62d80930302064402a81090c9a1bd408f86f280d701bc09280e5001e00cc237807304a6050403580c30302078401e8737041e005404240c38066003c072825300e605ac5da8bc906be0614061406b84a601cc035406f824a14d4072800f08de04bc303855300de05cc0498c5b0182081c08580e9080e047401e8191003e0284094406f824a050c049819118b6003c072846f025e181c019816b01d202840a3840708d603dc086806e828f024c07480a10a6a16f421b82eb0002078a00dc79b00360bfc3c34143801e0394097846f0c0e049462d80e90bee04d2099c4ef026504be0078125012600cc072818108fe050a035c16b025e2ed4035815282871bcc15187a88283316c092413f801e04d40c0803301ca04f623b845b0f4a04ee15186ee826b024c09240e98aa603a2099c2c917e504be0b584e8825302242a340a5823a101c05241278df212ac398412581ca003c10240638c6a0a0c357821b00c6053a072c54f08a20392091c22318b504561f082fe81cb153c0728c5b0892088a084c09302d611ac14580a1095103964cf854f001e041c08480e518ca11241ef82ff022d04164868105129d03964cf8109001e1d14083863707de112407241098536003c083854f0246) (q (ReplayFast.packedGroup 6 0x190c0008639058e166c3204011802a19342c78329002600543268647002216e431c4007800e1932001c4050e16000c1be8638802b00040c440138c960a5c0008762801b005c00a80130cfa014c0064015802e014c00a4017800e19fa00ac0070cfe11243378671022a19d2006c0070cfe19d400b80150b520b043d38679058e19a40ab800c802f19cc1fe867508521e9c33c83f9020500566528670801f0a5c002c00f00020054002898110620a8c004875c800b001400a8001002e0a741518449105a00243ad401781a2005600280150806000400a80170d0a003c34481a902061a44396868c802f0fe44a84015800a0004341800f0d12112408a8684801f014c002400d8002003a002c00d0009004e0028053000a000433480d90a9a19c439d8674801f132400740118a9e009c0914003866a000c0048498801b002400640038c0a1644227841d0b560c2c008802f043a014c00140118022028c19a40118b220142007c669052a18da006c00103a1001e00080c8800b09a4000c007000a000462d81a3001200342938093007a064c02c800f002a0a4a007c253010a0b4c16b804b00fe0464027400d800e0004002809318b600f40c9800f00b90006002800700120004224801a800b0034002801f082600442b684cf045e0c9a008c00d003e001c00284130772051462d40058042001c004801f0346094c006855301d2024c05080110ada011404280bd000900461dc8145066100160028072801b00340038009002205cc00982a5054e00a2009cc5b018203ac00285370abd003600380110126316c060803d003a006400380090022316c06080eb0a9e00740d182ad02e6094c03980c3026e003415e84ef059200c42578013007d003600380090022316c06080eb0a9e007415681a3026e01cc12980b102e600c427782c9001a004e0048c5b018203ac2a78501002e07645eb400d807e00344a780548023001c004801f034600b401080250302069401c8011000a004c00c80c5010200d42bf802b01aa02fc0304013805a00440198007002214e4002801f004a06940c9800901c600ac2af40118072001c00f8025034a0604010802d034600240088019018a004a008c007003e068c0168039004a064c0d2801100120604009c0230026018c15180368023038c0084039803e008418784d7045203d201bc63504820a0a019c0950092036c15e402d8042153c11140258126001a010cc5b000d007e003801d80120004005801b80fa1e8415186e88017153c09140078016001c0164015862e1472005c00700160dc4102400b8016001c1028107002a112400e87bb09be175200ac007020e0de4102801b08921cb400e400f88ca1554098801e80170054003c007001e0944005802100da00cc0cc868706d209c40fd832b0b310086003800f007600ca007c007004a00840074025800e002c007802509b20ff401b866d07f601ec0d6837501f61a1c073808d07ae0e5c2128c34806f001c170800f801600941fe800e804b001c01b8021004a00de003800b006600dc2248369092a0ef4336837505e20e141ad808c806f001c170803380020a34224800b800e002c10e8039000e00cc010c199004100ce01c800100160dc401b8005055200ca01cc00b000e0874005837101fe00e4005800703320dc4170860900de02342e6866c8073002c1b8800e804318bc01040378bd226aa019c77f13b5002e003800b00a600cc0cc82e1004219b407f83750b9a0232019c00b00a6003e000828c8017001c005800101220a32005c199006d001e005800700021b5400784d10d45003e0058559040a000436a8039001e1594019800500ee125a01cc00b0a72000436a8005000e157c2ac820500f60272019c29f0c41002e0058007005b1334102401b821e0a6c09040178f0e1ddc3c985cd0f51005600083728017002c00a8017001f003c0594017802a001c00584cd06ea03e400b81010cd9005e1fd80f2802b002c00b80070b22005426680ff01f60e5400d866d06ea28bc046401b89a218bc18781b6802f002c298801b002d000e33680fd071e034c05a8002802f001c2668098802b002c03d800680170004003805303a9000e03280790005001e0058007040900461648042801700540538015000a00b400584d1002e155400881ad01ce0a2c0d9856502b60ad200bc015005a002c0198539000a033c15383130bce03342d4809704961112005c0150a72005c01680050016170c04f81af0af202aa00bc015005a002c0028017092d00ce14f8014801714c42a985d911d6071c2318a230016008200bc57f002e058a016c015004b000436a4015800e0ef40128015000e00b42688011035a039c16182c101f210241ba402d800e00040ea4025800e009400a886f08560004445802d082622440c381ce805b19fc1f48313020a03ea012c015000e009426880ff0a8610ac016841301f202ec1ba402d81fe0c4c08e826501f5009600080070e51005601280070002222c0958891112e1f0c000888b048a0052012c007004a04ac003849501fa03e41ba81ef071a0f0a012c0010e51006e2a985d9038e02cc2318a23001703b4143818f001602b40ed401589ca13fc1c28853061e18bc0c081cf0436110c2b04011904a003e0e383510afa063a006c9af120e0cf44d940078a9e14bc000800d06e6) (ReplayFast.packedGroup 1 0x40078003001900060048007000a0a5c0004007852a0012001c28f00090006003800105f218fc005863900060b1c13b40018022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22866 : (runProg 6 (evenMask 217) (s22866,get4 s22866 0) p22866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h58 h63 h64 h69 h76 h87 h89 h94 h96 h99 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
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
  have good : Claims4 f s22866 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5282,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1041,Z5968,Z1041,Z1041⟩,⟨(R u100 Z2279 100),(R Z7778 u99 99),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3689⟩,⟨⟨(R u7 Z306 7),(R Z5399 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1384,Z6304,Z1384,Z1384⟩,(R Z2610 u116 116),(R Z4799 u76 76)⟩,⟨⟨(R u28 Z556 28),Z5548,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u100 Z1739 100),Z6700,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R (R Z2925 u104 104) u116 116),Z4945⟩,⟨⟨Z864,Z5776,Z864,Z864⟩,⟨(R u7 Z1996 7),Z7081,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 Z3230 63),Z5155⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5303 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z6048,Z1114,Z1114⟩,⟨(R u126 Z2393 126),(R Z7817 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R u1 Z392 1),Z5424,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1410 28),Z6420,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R (R Z2663 u99 99) u116 116),(R Z4849 u76 76)⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5581 u117 117),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1763,Z6789,Z1763,Z1763⟩,(R u121 Z2954 121),(R Z5034 u109 109)⟩,⟨⟨Z907,(R Z5798 u117 117),Z907,Z907⟩,⟨(R u121 Z2119 121),(R Z7267 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3325,Z5181⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5336 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1193 32),Z6136,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2463,(R (R Z4760 u76 76) u109 109)⟩,⟨⟨Z472,Z5470,Z472,Z472⟩,⟨Z1553,Z6492,Z1553,Z1553⟩,(R Z2691 u36 36),(R (R Z4868 u76 76) u109 109)⟩,⟨⟨(R Z701 u94 94),(R Z5727 u109 109),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1895,Z6890,Z1895,Z1895⟩,(R u63 (R u57 Z3029 57) 63),Z5071⟩,⟨⟨Z947,(R Z5823 u109 109),Z947,Z947⟩,⟨Z2188,Z7487,Z2188,Z2188⟩,Z3412,Z5205⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5379,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1288,Z6232,Z1288,Z1288⟩,(R u57 Z2525 57),(R Z4779 u76 76)⟩,⟨⟨Z515,Z5492,Z515,Z515⟩,⟨(R u1 Z1672 1),(R Z6604 u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2826,(R Z4886 u76 76)⟩,⟨⟨Z771,Z5754,Z771,Z771⟩,⟨Z1957,Z6942,Z1957,Z1957⟩,(R Z3118 u116 116),(R Z5098 u117 117)⟩,⟨⟨(R u28 Z985 28),Z5845,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2243,Z7656,Z2243,Z2243⟩,Z3517,(R Z5260 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5287 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z1051 87),Z5988,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2308,Z7783,Z2308,Z2308⟩,Z3756⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5404 u117 117),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z6332 u104 104),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,Z2620,(R Z4806 u76 76)⟩,⟨⟨(R u28 Z562 28),(R Z5561 u109 109),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1744,Z6713,Z1744,Z1744⟩,(R (R Z2929 u104 104) u116 116),Z4952⟩,⟨⟨Z882,Z5781,Z882,Z882⟩,⟨(R Z2052 u36 36),Z7092,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z5165 u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5310,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1128 u94 94),Z6068,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u63 Z2404 63),(R Z4733 u76 76)⟩,⟨⟨(R u65 Z422 65),Z5428,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1414 28),Z6440,(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2668,(R Z4853 u76 76)⟩,⟨⟨Z652,(R Z5709 u109 109),Z652,Z652⟩,⟨Z1791,(R Z6816 u116 116),Z1791,Z1791⟩,(R u121 Z2959 121),Z5042⟩,⟨⟨Z912,(R Z5803 u117 117),Z912,Z912⟩,⟨Z2145,Z7298,Z2145,Z2145⟩,Z3353,(R Z5188 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5365 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1205 u23 23),Z6160,(R Z1205 u23 23),(R Z1205 u23 23)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z4764 u76 76) u117 117)⟩,⟨⟨Z484,Z5476,Z484,Z484⟩,⟨(R u63 (R u32 Z1563 32) 63),Z6512,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z4872 u76 76) u117 117)⟩,⟨⟨(R u7 Z707 7),(R Z5734 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6895,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u57 Z3034 57),(R Z5080 u109 109)⟩,⟨⟨(R u87 Z961 87),(R (R Z5828 u109 109) u117 117),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2207,(R Z7520 u116 116),Z2207,Z2207⟩,Z3425,Z5212⟩⟩,⟨⟨⟨Z269,Z5384,Z269,Z269⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z6248,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,(R u121 Z2547 121),(R Z4784 u76 76)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5499 u117 117),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u65 Z1695 65),(R Z6632 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u63 Z2839 63),(R Z4892 u76 76)⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),Z5758,(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96)⟩,⟨(R Z1973 u104 104),(R Z7002 u99 99),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R Z3123 u92 92) u116 116),Z5109⟩,⟨⟨(R u28 Z990 28),(R Z5853 u117 117),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2249,Z7701,Z2249,Z2249⟩,Z3547,(R Z5264 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5292,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,(R Z6012 u104 104),Z1079,Z1079⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z7789 u104 104) u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3823⟩,⟨⟨(R u7 Z339 7),Z5410,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1397 28),Z6368,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2631,(R Z4810 u76 76)⟩,⟨⟨Z599,Z5566,Z599,Z599⟩,⟨(R u100 Z1751 100),Z6727,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u57 Z2941 57),(R Z4975 u117 117)⟩,⟨⟨Z895,(R Z5789 u109 109),Z895,Z895⟩,⟨(R Z2056 u36 36),(R Z7200 u116 116),(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u126 Z3304 126),(R Z5169 u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5320,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z6100,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,(R u63 Z2411 63),(R Z4745 u76 76)⟩,⟨⟨Z440,Z5457,Z440,Z440⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6460,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2675,(R Z4859 u76 76)⟩,⟨⟨Z663,Z5714,Z663,Z663⟩,⟨(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),Z6857,(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116)⟩,(R u126 (R u121 Z2996 121) 126),Z5049⟩,⟨⟨Z916,(R Z5811 u117 117),Z916,Z916⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7440,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3375,Z5197⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5370,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1221,Z6180,Z1221,Z1221⟩,(R Z2502 u104 104),(R Z4769 u76 76)⟩,⟨⟨(R Z488 u76 76),(R Z5481 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z6528 u116 116),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,(R u126 Z2809 126),(R (R Z4877 u76 76) u109 109)⟩,⟨⟨(R u7 Z716 7),Z5740,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1924,Z6900,Z1924,Z1924⟩,(R u121 Z3058 121),(R Z5084 u117 117)⟩,⟨⟨(R u28 Z975 28),(R (R Z5833 u109 109) u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2225,Z7553,Z2225,Z2225⟩,Z3445,Z5216⟩⟩,⟨⟨⟨Z293,(R Z5390 u109 109),Z293,Z293⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z6268 u99 99),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2563,(R Z4790 u76 76)⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5504 u117 117),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1712,(R Z6652 u99 99),Z1712,Z1712⟩,Z2878,(R (R Z4898 u76 76) u117 117)⟩,⟨⟨(R u1 Z823 1),(R Z5765 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1981 7),(R Z7007 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3198 126),Z5138⟩,⟨⟨Z1008,(R Z5858 u117 117),Z1008,Z1008⟩,⟨Z2258,Z7731,Z2258,Z2258⟩,Z3632,Z5271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5298,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6028,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u126 Z2386 126),Z7793,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3868⟩,⟨⟨(R u7 Z343 7),Z5420,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6400,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,Z2657,(R (R Z4818 u76 76) u109 109)⟩,⟨⟨Z621,Z5575,Z621,Z621⟩,⟨Z1755,Z6761,Z1755,Z1755⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5019⟩,⟨⟨Z903,(R Z5793 u109 109),Z903,Z903⟩,⟨(R u57 Z2095 57),Z7262,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3319,Z5175⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5325,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z6116,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R Z4753 u76 76)⟩,⟨⟨Z456,(R Z5465 u109 109),Z456,Z456⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z6476 u104 104),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,Z2684,(R Z4863 u76 76)⟩,⟨⟨Z680,(R Z5721 u117 117),Z680,Z680⟩,⟨Z1871,Z6885,Z1871,Z1871⟩,(R u63 (R u57 Z3019 57) 63),(R Z5065 u109 109)⟩,⟨⟨Z941,(R Z5818 u109 109),Z941,Z941⟩,⟨Z2183,(R Z7456 u104 104),Z2183,Z2183⟩,Z3385,Z5201⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),Z5375,(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨(R u57 Z1244 57),Z6200,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2507,(R Z4775 u76 76)⟩,⟨⟨(R Z492 u76 76),(R Z5486 u109 109),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R Z6584 u104 104),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,(R u126 Z2816 126),(R (R Z4881 u76 76) u109 109)⟩,⟨⟨(R u7 Z723 7),Z5745,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1937,Z6923,Z1937,Z1937⟩,Z3071,Z5091⟩,⟨⟨(R u28 Z979 28),Z5840,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z2239 u99 99),Z7597,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3500,Z5229⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5394 u109 109),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u28 Z1349 28),(R Z6288 u116 116),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4794 u76 76)⟩,⟨⟨Z550,Z5542,Z550,Z550⟩,⟨Z1730,(R Z6676 u104 104),Z1730,Z1730⟩,Z2897,Z4919⟩,⟨⟨(R u65 Z843 65),(R Z5770 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1990 7),Z7071,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3207 126),Z5148⟩,⟨⟨(R (R Z1021 u92 92) u116 116),Z5866,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2271,Z7773,Z2271,Z2271⟩,Z3645,(R Z5277 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5283,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1044 u23 23),Z5972,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u100 Z2282 100),(R Z7779 u99 99),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3690⟩,⟨⟨(R u7 Z308 7),Z5400,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1386,Z6308,Z1386,Z1386⟩,(R Z2612 u116 116),(R Z4803 u76 76)⟩,⟨⟨Z557,Z5549,Z557,Z557⟩,⟨(R u100 Z1740 100),(R Z6704 u116 116),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R Z2926 u116 116),Z4946⟩,⟨⟨Z868,Z5777,Z868,Z868⟩,⟨(R u7 Z1997 7),Z7087,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 Z3231 63),Z5158⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5305,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1124 u94 94),Z6052,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u126 Z2394 126),Z7837,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R Z4641 u109 109)⟩,⟨⟨(R u1 Z398 1),Z5425,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z6424 u99 99),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R (R Z2664 u99 99) u116 116),(R Z4850 u76 76)⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R Z5582 u117 117),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R Z1787 u36 36),Z6790,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2955 121),Z5036⟩,⟨⟨Z908,Z5799,Z908,Z908⟩,⟨(R u121 Z2123 121),(R Z7278 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3326,Z5184⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5338,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1195,(R Z6144 u99 99),Z1195,Z1195⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z4761 u76 76)⟩,⟨⟨Z473,Z5471,Z473,Z473⟩,⟨(R u32 Z1554 32),Z6500,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2731,(R Z4869 u76 76)⟩,⟨⟨(R Z702 u94 94),(R (R Z5728 u109 109) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1897,Z6892,Z1897,Z1897⟩,(R u63 (R u57 Z3030 57) 63),Z5073⟩,⟨⟨(R u87 Z948 87),(R (R Z5824 u109 109) u117 117),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z2189,(R Z7488 u116 116),Z2189,Z2189⟩,Z3413,Z5206⟩⟩,⟨⟨⟨Z247,Z5380,Z247,Z247⟩,⟨(R u28 Z1290 28),Z6236,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u121 Z2535 121),(R (R Z4780 u76 76) u117 117)⟩,⟨⟨Z517,(R Z5495 u117 117),Z517,Z517⟩,⟨(R u1 Z1674 1),(R Z6612 u104 104),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u63 Z2827 63),(R Z4887 u76 76)⟩,⟨⟨(R u32 Z774 32),Z5755,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1960,Z6943,Z1960,Z1960⟩,(R (R Z3119 u92 92) u116 116),Z5099⟩,⟨⟨(R u28 Z987 28),(R Z5847 u117 117),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2245,Z7657,Z2245,Z2245⟩,Z3519,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5288 u109 109) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5996,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2310,(R Z7785 u116 116),Z2310,Z2310⟩,Z3794⟩,⟨⟨(R u7 Z335 7),Z5406,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1391 u89 89) u92 92),Z6348,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,Z2621,(R Z4807 u76 76)⟩,⟨⟨(R u28 Z563 28),(R (R Z5562 u109 109) u117 117),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1746,Z6723,Z1746,Z1746⟩,(R (R Z2930 u104 104) u116 116),(R Z4962 u117 117)⟩,⟨⟨Z888,(R Z5783 u117 117),Z888,Z888⟩,⟨(R Z2053 u36 36),Z7193,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z5166 u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5316,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z6080,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,(R u63 Z2407 63),(R Z4734 u76 76)⟩,⟨⟨(R u65 Z424 65),Z5429,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1459,(R Z6444 u116 116),Z1459,Z1459⟩,Z2670,(R Z4854 u76 76)⟩,⟨⟨Z653,Z5710,Z653,Z653⟩,⟨(R u100 Z1859 100),Z6835,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u121 Z2961 121),(R Z5043 u117 117)⟩,⟨⟨Z913,Z5805,Z913,Z913⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7303,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3357,Z5190⟩⟩,⟨⟨⟨Z141,Z5366,Z141,Z141⟩,⟨(R u87 Z1209 87),Z6168,(R u87 Z1209 87),(R u87 Z1209 87)⟩,Z2487,(R Z4765 u76 76)⟩,⟨⟨Z485,(R Z5477 u117 117),Z485,Z485⟩,⟨(R u63 Z1566 63),(R Z6516 u104 104),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4873 u76 76)⟩,⟨⟨(R u7 Z710 7),Z5735,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R Z6896 u104 104),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,(R u121 Z3046 121),Z5081⟩,⟨⟨Z970,(R Z5829 u109 109),Z970,Z970⟩,⟨(R Z2212 u171 171),(R Z7532 u99 99),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3427,Z5213⟩⟩,⟨⟨⟨Z270,(R Z5386 u117 117),Z270,Z270⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z6252,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,(R u121 Z2548 121),(R Z4785 u76 76)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z5500,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R u65 Z1703 65),(R (R Z6636 u99 99) u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2848 u23 23),(R (R Z4894 u76 76) u117 117)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),Z5759,(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨(R Z1974 u104 104),Z7003,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u126 (R u121 Z3157 121) 126),Z5110⟩,⟨⟨Z997,Z5854,Z997,Z997⟩,⟨Z2252,Z7702,Z2252,Z2252⟩,Z3550,Z5265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5294 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,Z6016,Z1082,Z1082⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7790 u104 104),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3824⟩,⟨⟨(R u7 Z340 7),(R Z5412 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1398 28),Z6372,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2632,(R Z4811 u76 76)⟩,⟨⟨Z609,(R Z5568 u117 117),Z609,Z609⟩,⟨(R u100 Z1752 100),Z6749,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u57 Z2945 57),(R Z5008 u117 117)⟩,⟨⟨Z899,(R Z5790 u109 109),Z899,Z899⟩,⟨Z2083,Z7223,Z2083,Z2083⟩,(R (R Z3315 u96 96) u127 127),(R Z5170 u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5322,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z6104,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,(R u63 Z2413 63),(R Z4746 u76 76)⟩,⟨⟨Z450,Z5459,Z450,Z450⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6464,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2677,(R (R Z4860 u76 76) u109 109)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5715,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u116 116),(R Z6858 u104 104),(R (R u100 (R Z1868 u99 99) 100) u116 116),(R (R u100 (R Z1868 u99 99) 100) u116 116)⟩,(R u126 (R u121 Z2997 121) 126),(R Z5052 u117 117)⟩,⟨⟨Z917,(R Z5812 u117 117),Z917,Z917⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7441,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3378,Z5198⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5371,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1234 u72 72) u96 96),Z6184,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,(R Z2504 u104 104),(R Z4770 u76 76)⟩,⟨⟨(R Z489 u76 76),(R Z5483 u109 109),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6532,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u126 Z2812 126),(R (R Z4878 u76 76) u109 109)⟩,⟨⟨(R u7 Z719 7),Z5741,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1925,Z6909,Z1925,Z1925⟩,(R u121 Z3059 121),Z5085⟩,⟨⟨Z976,(R Z5835 u109 109),Z976,Z976⟩,⟨(R Z2236 u99 99),Z7563,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3446,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5391 u109 109),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1341,Z6272,Z1341,Z1341⟩,Z2576,(R (R Z4791 u76 76) u109 109)⟩,⟨⟨Z547,Z5506,Z547,Z547⟩,⟨Z1717,(R Z6656 u104 104),Z1717,Z1717⟩,Z2884,(R (R Z4899 u76 76) u117 117)⟩,⟨⟨(R u1 Z828 1),(R Z5766 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1984 7),Z7031,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3200 126),(R Z5140 u109 109)⟩,⟨⟨(R (R Z1018 u92 92) u116 116),Z5860,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2261,(R Z7732 u116 116),Z2261,Z2261⟩,Z3633,(R Z5273 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5299 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6032,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u126 Z2388 126),(R Z7794 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R Z4221 u109 109)⟩,⟨⟨(R u7 Z344 7),Z5421,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6404,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R (R Z2660 u99 99) u116 116),(R Z4819 u76 76)⟩,⟨⟨Z624,(R Z5577 u117 117),Z624,Z624⟩,⟨Z1756,(R Z6762 u116 116),Z1756,Z1756⟩,(R u121 Z2949 121),(R Z5025 u117 117)⟩,⟨⟨Z904,(R Z5794 u109 109),Z904,Z904⟩,⟨(R u57 Z2102 57),(R Z7263 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3320,Z5176⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5332 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z6120,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R Z4757 u76 76)⟩,⟨⟨Z459,Z5466,Z459,Z459⟩,⟨(R (R Z1496 u89 89) u94 94),Z6480,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,(R Z2687 u36 36),(R (R Z4864 u76 76) u117 117)⟩,⟨⟨Z683,Z5722,Z683,Z683⟩,⟨Z1879,Z6887,Z1879,Z1879⟩,(R u57 Z3020 57),Z5067⟩,⟨⟨(R Z942 u23 23),(R (R Z5819 u109 109) u117 117),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2185,Z7457,Z2185,Z2185⟩,Z3386,Z5202⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5376,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1245 57),(R Z6208 u99 99),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u57 Z2509 57),(R (R Z4776 u76 76) u109 109)⟩,⟨⟨Z493,Z5488,Z493,Z493⟩,⟨Z1659,Z6592,Z1659,Z1659⟩,(R u126 Z2818 126),(R Z4883 u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z5748 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6928,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u28 Z3080 28),Z5093⟩,⟨⟨Z980,Z5841,Z980,Z980⟩,⟨(R Z2240 u99 99),Z7601,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3501,(R Z5231 u117 117)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5395 u109 109),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1352,Z6292,Z1352,Z1352⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z4795 u76 76) u117 117)⟩,⟨⟨Z551,(R Z5543 u109 109),Z551,Z551⟩,⟨Z1732,(R Z6680 u104 104),Z1732,Z1732⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),Z4921⟩,⟨⟨(R u65 Z847 65),Z5771,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1992 7),Z7073,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R Z3210 u94 94) 126),Z5150⟩,⟨⟨(R (R Z1022 u92 92) u116 116),(R Z5869 u117 117),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u100 Z2273 100),(R Z7774 u116 116),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3649,Z5278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5285 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1046 u23 23),Z5980,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u100 Z2285 100),(R (R Z7780 u99 99) u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3691⟩,⟨⟨(R u7 Z311 7),Z5401,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1388 u89 89) u92 92),Z6316,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,Z2613,(R Z4804 u76 76)⟩,⟨⟨(R u28 Z558 28),Z5556,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u100 Z1741 100),Z6708,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R (R Z2927 u104 104) u116 116),(R Z4948 u117 117)⟩,⟨⟨Z877,(R Z5779 u117 117),Z877,Z877⟩,⟨Z2044,(R Z7088 u99 99),Z2044,Z2044⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z5160⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5307 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1126 u94 94),Z6056,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2401,(R Z7843 u104 104),Z2401,Z2401⟩,(R Z4643 u109 109)⟩,⟨⟨(R u65 Z415 65),Z5426,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6428,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R Z2665 u99 99),(R (R Z4851 u76 76) u109 109)⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5584,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R Z1788 u36 36),(R Z6791 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2956 121),(R Z5038 u117 117)⟩,⟨⟨Z910,Z5800,Z910,Z910⟩,⟨(R u121 Z2125 121),Z7291,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3351,Z5185⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5363,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u32 Z1197 32),Z6148,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4762 u76 76)⟩,⟨⟨Z476,(R Z5473 u109 109),Z476,Z476⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6504,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,Z2735,(R Z4870 u76 76)⟩,⟨⟨(R Z703 u94 94),(R Z5730 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),Z6893,(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,(R u63 (R u57 Z3031 57) 63),Z5078⟩,⟨⟨(R u87 Z950 87),(R Z5825 u109 109),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2194,Z7492,Z2194,Z2194⟩,Z3415,Z5208⟩⟩,⟨⟨⟨Z267,(R Z5382 u109 109),Z267,Z267⟩,⟨(R u28 Z1291 28),Z6240,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u121 Z2541 121),(R Z4781 u76 76)⟩,⟨⟨Z519,Z5496,Z519,Z519⟩,⟨(R u65 Z1692 65),Z6620,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u63 Z2830 63),(R Z4889 u76 76)⟩,⟨⟨(R u32 Z777 32),Z5756,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1971 u104 104),(R Z6944 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z3120 u92 92),Z5100⟩,⟨⟨(R u28 Z988 28),(R Z5848 u117 117),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2246,(R Z7658 u116 116),Z2246,Z2246⟩,Z3545,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5289 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,(R Z6004 u99 99),Z1076,Z1076⟩,⟨Z2313,(R Z7787 u104 104),Z2313,Z2313⟩,Z3795⟩,⟨⟨(R u7 Z337 7),(R Z5408 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1393 u89 89),Z6352,(R Z1393 u89 89),(R Z1393 u89 89)⟩,Z2623,(R Z4808 u76 76)⟩,⟨⟨(R u28 Z565 28),(R Z5563 u109 109),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u100 Z1749 100),Z6725,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u57 Z2939 57),Z4964⟩,⟨⟨Z892,(R Z5784 u117 117),Z892,Z892⟩,⟨Z2054,Z7198,Z2054,Z2054⟩,(R u126 Z3301 126),(R Z5167 u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5318,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z6084 u104 104),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,Z2408,(R Z4735 u76 76)⟩,⟨⟨(R u65 Z428 65),Z5454,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,Z6448,Z1461,Z1461⟩,Z2671,(R Z4856 u76 76)⟩,⟨⟨Z654,Z5712,Z654,Z654⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R Z6837 u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116)⟩,(R u121 (R Z2964 u89 89) 121),Z5044⟩,⟨⟨Z914,(R Z5807 u117 117),Z914,Z914⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7362,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3372,Z5193⟩⟩,⟨⟨⟨Z158,Z5367,Z158,Z158⟩,⟨(R u87 Z1212 87),Z6172,(R u87 Z1212 87),(R u87 Z1212 87)⟩,Z2499,(R Z4766 u76 76)⟩,⟨⟨Z486,Z5478,Z486,Z486⟩,⟨(R u63 Z1569 63),Z6520,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4874 u76 76)⟩,⟨⟨(R u7 Z713 7),Z5736,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6897,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R u121 Z3047 121),Z5082⟩,⟨⟨(R u28 Z972 28),(R Z5830 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2219,(R Z7537 u116 116),Z2219,Z2219⟩,Z3428,(R Z5214 u109 109)⟩⟩,⟨⟨⟨Z290,Z5387,Z290,Z290⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z6260,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,(R Z2556 u117 117),(R Z4788 u76 76)⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5501,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u65 Z1704 65),(R Z6644 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u87 Z2858 87),(R Z4895 u76 76)⟩,⟨⟨Z811,(R Z5761 u109 109),Z811,Z811⟩,⟨Z1975,Z7005,Z1975,Z1975⟩,(R u126 Z3195 126),(R Z5111 u117 117)⟩,⟨⟨Z999,Z5855,Z999,Z999⟩,⟨Z2254,Z7704,Z2254,Z2254⟩,Z3551,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5295,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,Z6020,Z1088,Z1088⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7791,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3854⟩,⟨⟨(R u7 Z341 7),(R Z5413 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z6376 u99 99),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R Z2635 u179 179),(R Z4816 u76 76)⟩,⟨⟨Z615,Z5570,Z615,Z615⟩,⟨(R u100 Z1753 100),Z6755,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u57 Z2946 57),Z5015⟩,⟨⟨Z901,(R Z5791 u109 109),Z901,Z901⟩,⟨(R u57 Z2086 57),(R Z7260 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3317,Z5172⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5323 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z6108,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,(R u63 Z2417 63),(R Z4749 u76 76)⟩,⟨⟨Z452,Z5462,Z452,Z452⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6468 u99 99),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2679,(R Z4861 u76 76)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5717 u109 109),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R Z6869 u104 104),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116)⟩,(R u126 (R u121 Z2998 121) 126),Z5054⟩,⟨⟨(R Z938 u23 23),Z5814,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2171,(R Z7442 u116 116),Z2171,Z2171⟩,Z3382,Z5199⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5373,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u57 Z1239 57),Z6188,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2505 u104 104),(R Z4773 u76 76)⟩,⟨⟨(R Z490 u76 76),(R (R Z5484 u109 109) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6576 u99 99),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u126 Z2813 126),(R (R (R Z4879 u76 76) u109 109) u117 117)⟩,⟨⟨(R u7 Z720 7),(R Z5743 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1928,Z6911,Z1928,Z1928⟩,(R u121 Z3060 121),Z5086⟩,⟨⟨Z977,Z5838,Z977,Z977⟩,⟨(R Z2237 u99 99),(R Z7586 u116 116),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3489,Z5220⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5392 u109 109),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u28 Z1346 28),(R Z6276 u104 104),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4792 u76 76)⟩,⟨⟨Z548,Z5537,Z548,Z548⟩,⟨Z1720,Z6664,Z1720,Z1720⟩,Z2885,(R Z4901 u76 76)⟩,⟨⟨(R u1 Z830 1),Z5768,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1986 7),Z7059,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3201 126),Z5141⟩,⟨⟨(R Z1019 u116 116),(R Z5863 u117 117),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2269,(R Z7769 u99 99),Z2269,Z2269⟩,Z3642,Z5274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5300,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,Z6036,Z1103,Z1103⟩,⟨(R u126 Z2390 126),Z7795,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R Z4575 u117 117)⟩,⟨⟨Z387,Z5422,Z387,Z387⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6408,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R Z2661 u116 116),(R Z4820 u76 76)⟩,⟨⟨Z625,Z5578,Z625,Z625⟩,⟨Z1757,Z6775,Z1757,Z1757⟩,(R u121 Z2950 121),Z5027⟩,⟨⟨Z905,Z5796,Z905,Z905⟩,⟨(R u121 Z2112 121),Z7264,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3322,Z5178⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5334,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z6124,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,Z2454,(R Z4758 u76 76)⟩,⟨⟨Z461,Z5467,Z461,Z461⟩,⟨(R Z1497 u94 94),Z6484,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R Z2689 u36 36),(R Z4865 u76 76)⟩,⟨⟨Z685,Z5723,Z685,Z685⟩,⟨Z1885,Z6888,Z1885,Z1885⟩,(R u57 Z3021 57),(R Z5069 u117 117)⟩,⟨⟨(R Z943 u23 23),(R Z5820 u109 109),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2186,Z7458,Z2186,Z2186⟩,Z3388,Z5203⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5377,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),Z6212,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 Z2512 57),(R Z4777 u76 76)⟩,⟨⟨Z503,(R Z5490 u117 117),Z503,Z503⟩,⟨(R u1 Z1663 1),(R Z6596 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2821 u117 117),(R Z4884 u76 76)⟩,⟨⟨Z758,Z5750,Z758,Z758⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6935,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u28 Z3091 28),Z5095⟩,⟨⟨(R u28 Z981 28),(R Z5843 u117 117),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z2241 u99 99),(R Z7603 u116 116),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3503,Z5258⟩⟩,⟨⟨⟨(R u7 Z303 7),Z5397,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1358,Z6296,Z1358,Z1358⟩,(R Z2607 u116 116),(R Z4796 u76 76)⟩,⟨⟨(R u28 Z552 28),Z5545,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1734 u36 36),(R (R Z6684 u104 104) u116 116),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4927⟩,⟨⟨(R u65 Z856 65),Z5772,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1993 7),Z7078,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u63 Z3228 63),(R Z5153 u117 117)⟩,⟨⟨Z1023,Z5956,Z1023,Z1023⟩,⟨Z2274,Z7775,Z2274,Z2274⟩,Z3663,Z5279⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5286 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1049 u23 23),Z5984,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R Z2291 u76 76),(R Z7781 u99 99),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3696⟩,⟨⟨(R u7 Z315 7),Z5403,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1389 u89 89) u92 92),Z6328,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,Z2619,(R (R Z4805 u76 76) u109 109)⟩,⟨⟨(R u28 Z560 28),Z5557,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1743,(R Z6712 u116 116),Z1743,Z1743⟩,(R Z2928 u104 104),Z4950⟩,⟨⟨Z879,Z5780,Z879,Z879⟩,⟨(R Z2051 u36 36),(R Z7090 u104 104),(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z5163⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5308 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1127 u94 94),Z6060,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2402,(R Z7849 u116 116),Z2402,Z2402⟩,Z4699⟩,⟨⟨(R u65 Z418 65),(R Z5427 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z6432 u104 104),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,Z2667,(R Z4852 u76 76)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z5708,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R Z1790 u36 36),Z6807,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u121 Z2958 121),Z5040⟩,⟨⟨Z911,Z5802,Z911,Z911⟩,⟨(R Z2131 u109 109),Z7296,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3352,(R Z5187 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5364,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u32 Z1200 32),(R Z6152 u104 104),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z4763 u76 76)⟩,⟨⟨Z483,Z5474,Z483,Z483⟩,⟨(R u63 (R u32 Z1560 32) 63),(R Z6508 u99 99),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,Z2738,(R Z4871 u76 76)⟩,⟨⟨(R Z704 u94 94),Z5733,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z6894 u99 99),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,(R u57 Z3033 57),Z5079⟩,⟨⟨Z952,(R Z5826 u109 109),Z952,Z952⟩,⟨Z2198,Z7508,Z2198,Z2198⟩,Z3422,Z5211⟩⟩,⟨⟨⟨Z268,Z5383,Z268,Z268⟩,⟨(R u28 Z1302 28),Z6244,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u121 Z2542 121),(R Z4782 u76 76)⟩,⟨⟨Z535,Z5497,Z535,Z535⟩,⟨(R u65 Z1694 65),Z6628,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u63 Z2836 63),(R Z4891 u76 76)⟩,⟨⟨(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),(R Z5757 u117 117),(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96)⟩,⟨(R Z1972 u104 104),Z7001,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R Z3121 u92 92) u116 116),(R Z5107 u109 109)⟩,⟨⟨Z989,Z5850,Z989,Z989⟩,⟨Z2248,Z7659,Z2248,Z2248⟩,Z3546,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5290 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,Z6008,Z1077,Z1077⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7788 u104 104),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3799⟩,⟨⟨(R u7 Z338 7),Z5409,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6356,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2626,(R (R Z4809 u76 76) u117 117)⟩,⟨⟨(R u28 Z566 28),(R Z5564 u109 109),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u100 Z1750 100),(R Z6726 u104 104),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u57 Z2940 57),Z4968⟩,⟨⟨Z894,Z5786,Z894,Z894⟩,⟨(R Z2055 u36 36),Z7199,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u126 Z3302 126),(R (R Z5168 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5319 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z6096 u116 116),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,(R u63 Z2409 63),(R Z4742 u76 76)⟩,⟨⟨(R u65 Z431 65),Z5455,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6452,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2673,(R Z4857 u76 76)⟩,⟨⟨Z657,(R Z5713 u117 117),Z657,Z657⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u104 104),Z6852,(R (R u100 (R Z1866 u99 99) 100) u104 104),(R (R u100 (R Z1866 u99 99) 100) u104 104)⟩,(R u126 (R u121 Z2992 121) 126),(R Z5047 u117 117)⟩,⟨⟨Z915,Z5809,Z915,Z915⟩,⟨(R (R Z2160 u58 58) u170 170),Z7435,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3373,Z5194⟩⟩,⟨⟨⟨Z162,(R Z5369 u117 117),Z162,Z162⟩,⟨(R u87 Z1215 87),Z6176,(R u87 Z1215 87),(R u87 Z1215 87)⟩,(R Z2501 u104 104),(R Z4768 u76 76)⟩,⟨⟨(R Z487 u76 76),Z5479,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u87 Z1590 87),Z6524,(R u87 Z1590 87),(R u87 Z1590 87)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z4876 u76 76) u109 109)⟩,⟨⟨(R u7 Z714 7),Z5738,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R Z6899 u116 116),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,(R u121 Z3048 121),Z5083⟩,⟨⟨Z973,(R (R Z5832 u109 109) u117 117),Z973,Z973⟩,⟨Z2222,Z7538,Z2222,Z2222⟩,Z3443,Z5215⟩⟩,⟨⟨⟨Z291,Z5388,Z291,Z291⟩,⟨(R (R Z1339 u89 89) u94 94),Z6264,(R (R Z1339 u89 89) u94 94),(R (R Z1339 u89 89) u94 94)⟩,Z2560,(R Z4789 u76 76)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z5503 u117 117),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R Z1706 u99 99),(R (R Z6648 u99 99) u116 116),(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z4896 u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R Z5764 u109 109) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1976 u104 104),Z7006,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u126 Z3197 126),Z5113⟩,⟨⟨Z1002,(R Z5857 u117 117),Z1002,Z1002⟩,⟨Z2255,(R Z7728 u116 116),Z2255,Z2255⟩,Z3613,Z5268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5296,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6024 u116 116),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z7792 u116 116),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3866⟩,⟨⟨(R u7 Z342 7),Z5415,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6380,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2652,(R Z4817 u76 76)⟩,⟨⟨Z620,Z5574,Z620,Z620⟩,⟨(R u100 Z1754 100),Z6760,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u57 Z2947 57),(R Z5017 u117 117)⟩,⟨⟨Z902,(R (R Z5792 u109 109) u117 117),Z902,Z902⟩,⟨(R u57 Z2089 57),Z7261,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3318,(R Z5174 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5324,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z6112,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z4752 u76 76)⟩,⟨⟨Z453,Z5464,Z453,Z453⟩,⟨Z1487,Z6472,Z1487,Z1487⟩,Z2681,(R Z4862 u76 76)⟩,⟨⟨Z679,Z5718,Z679,Z679⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6884,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,Z3018,Z5062⟩,⟨⟨(R Z940 u23 23),(R Z5817 u109 109),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2177,Z7453,Z2177,Z2177⟩,Z3384,(R Z5200 u109 109)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5374 u109 109),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u57 Z1242 57),Z6192,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2506 u104 104),(R Z4774 u76 76)⟩,⟨⟨Z491,(R Z5485 u109 109),Z491,Z491⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6580,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u126 Z2815 126),(R (R Z4880 u76 76) u109 109)⟩,⟨⟨(R u7 Z722 7),Z5744,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1931,(R Z6912 u104 104),Z1931,Z1931⟩,(R Z3069 u127 127),Z5088⟩,⟨⟨(R u28 Z978 28),(R Z5839 u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2238,Z7587,Z2238,Z2238⟩,Z3498,(R Z5227 u109 109)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5393 u109 109) u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u28 Z1347 28),Z6284,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4793 u76 76)⟩,⟨⟨(R u28 Z549 28),Z5540,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1729,Z6672,Z1729,Z1729⟩,Z2888,Z4914⟩,⟨⟨(R u65 Z840 65),Z5769,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1987 7),Z7064,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3202 126),Z5146⟩,⟨⟨(R (R Z1020 u92 92) u116 116),(R Z5864 u117 117),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u100 Z2270 100),Z7772,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3644,Z5275⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5301,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1108,Z6040,Z1108,Z1108⟩,⟨(R u126 Z2391 126),(R Z7796 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z4603⟩,⟨⟨(R u1 Z389 1),(R Z5423 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6416,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R (R Z2662 u99 99) u116 116),(R Z4824 u76 76)⟩,⟨⟨Z631,Z5579,Z631,Z631⟩,⟨Z1758,Z6784,Z1758,Z1758⟩,(R u121 Z2952 121),(R (R Z5032 u109 109) u117 117)⟩,⟨⟨Z906,Z5797,Z906,Z906⟩,⟨(R u121 Z2117 121),Z7266,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3324,Z5180⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5335,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1182,Z6128,Z1182,Z1182⟩,Z2459,(R Z4759 u76 76)⟩,⟨⟨Z465,(R Z5469 u117 117),Z465,Z465⟩,⟨(R (R Z1498 u89 89) u94 94),(R Z6488 u116 116),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,(R Z2690 u36 36),(R Z4866 u76 76)⟩,⟨⟨Z689,(R Z5725 u109 109),Z689,Z689⟩,⟨Z1888,Z6889,Z1888,Z1888⟩,(R u57 Z3022 57),Z5070⟩,⟨⟨Z945,(R Z5821 u109 109),Z945,Z945⟩,⟨Z2187,(R Z7459 u116 116),Z2187,Z2187⟩,Z3390,(R Z5204 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5378 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1254 57),Z6224,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u57 Z2518 57),(R Z4778 u76 76)⟩,⟨⟨Z514,Z5491,Z514,Z514⟩,⟨(R u1 Z1668 1),Z6600,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2825,(R (R Z4885 u76 76) u117 117)⟩,⟨⟨(R u32 Z770 32),(R Z5753 u109 109),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1955,Z6937,Z1955,Z1955⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),Z5097⟩,⟨⟨Z982,Z5844,Z982,Z982⟩,⟨Z2242,(R Z7653 u99 99),Z2242,Z2242⟩,Z3505,Z5259⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5398,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1359,Z6300,Z1359,Z1359⟩,(R Z2608 u116 116),(R Z4797 u76 76)⟩,⟨⟨(R u28 Z554 28),(R Z5547 u117 117),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1735 u36 36),(R Z6688 u104 104),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),Z4935⟩,⟨⟨(R Z859 u89 89),(R Z5775 u117 117),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u7 Z1995 7),(R Z7080 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 Z3229 63),Z5154⟩,⟨⟨Z1032,Z5964,Z1032,Z1032⟩,⟨(R u100 Z2276 100),(R Z7776 u99 99),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3666,(R Z5281 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22866 ok22866)
