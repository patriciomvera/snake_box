import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s37426 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131950455947288) (lf 57349) (lf 57349)) (node (lf 11208532131) (lf 126455380754476) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 1080989262411546724) (lf 14161584323) (lf 14161584323)) (node (lf 55531981545509) (lf 828753600028393480) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 13490069641) (lf 900805692213133336) (lf 13490069641) (lf 13490069641)) (node (lf 102815948431523) (lf 12080463924) (lf 102815948431523) (lf 102815948431523)) (node (lf 5973286981) (lf 1103500665357533196) (lf 5973286981) (lf 5973286981)) (node (lf 13503521126143398363182) (lf 828744804740546580) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 792721505079361672) (lf 131948912230424) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 91882494649641645491191824) (lf 1080973869248593992) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6510207053) (lf 1103500666699710496) (lf 6510207053) (lf 6510207053)) (node (lf 1121531563521802424) (lf 101166076461092) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14698373267) (lf 1026906483659030556) (lf 14698373267) (lf 14698373267)) (node (lf 1581241) (lf 8486511196778003169364) (lf 1581241) (lf 1581241)) (node (lf 66526426865689) (lf 138003608961118) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309867) (lf 972886378143219782) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335429) (lf 98963160465419) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 8043681235024925491252) (lf 15369281699) (lf 15369281699)) (node (lf 97926681115943860034904068) (lf 1130480481410842632) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273252903) (lf 7969876220142187741192) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 95118293049477) (lf 1026915279751708696) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 1035930175722405946) (lf 97318390292645) (lf 97318390292645)) (node (lf 118760746303624) (lf 138001058529300) (lf 118760746303624) (lf 118760746303624)) (node (lf 16175186156) (lf 828759098391920660) (lf 16175186156) (lf 16175186156))) (node (node (lf 29139004497941) (lf 1080990361923141656) (lf 29139004497941) (lf 29139004497941)) (node (lf 8855301943827497320592) (lf 9150620998433449492552) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107619411) (lf 134701181108260) (lf 6107619411) (lf 6107619411)) (node (lf 3285391) (lf 891803992664358950) (lf 3285391) (lf 3285391))) (node (node (lf 12684861589) (lf 1116978477548781596) (lf 12684861589) (lf 12684861589)) (node (lf 9224227824150620029098) (lf 9150666041026793046100) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136354476007624) (lf 1130525565549002822) (lf 136354476007624) (lf 136354476007624)) (lf 3162439))) (node (node (node (lf 4630618117) (lf 1026932874287022156) (lf 4630618117) (lf 4630618117)) (node (lf 1324114368627269638) (lf 8486457135990288580660) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 125908377182341) (lf 1103486371437723656) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454243941) (lf 6493920523659648335884) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 385055) (lf 1035930175722176536) (lf 385055) (lf 385055)) (node (lf 8707709976289488486540) (lf 112163071557696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 1103472078725873686) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 720658410730946582) (lf 2007219) (lf 2007219))) (node (node (lf 954848892909928580) (lf 94568469331996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 29140413874196) (lf 119860458373196) (lf 29140413874196) (lf 29140413874196)) (node (lf 119311307530437) (lf 1103512761730449446) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211535) (lf 7305766433879904206896) (lf 3211535) (lf 3211535))) (node (node (lf 1302679) (lf 9150449846254446313516) (lf 1302679) (lf 1302679)) (node (lf 106115691405487) (lf 126450951569494) (lf 106115691405487) (lf 106115691405487)) (node (lf 12913153249393756454942) (lf 6051162634893771505672) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178841))) (node (node (node (lf 73735) (lf 1106006) (lf 73735) (lf 73735)) (node (lf 12416491657) (lf 9150566944242804670516) (lf 12416491657) (lf 12416491657)) (node (lf 927851487757353094) (lf 1103463281961631756) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 58830449360938) (lf 6051252709085342334988) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1140957193) (lf 1026932871938015256) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 131954281152576) (lf 12819243183) (lf 12819243183)) (node (lf 647239) (lf 137998776467478) (lf 647239) (lf 647239)) (node (lf 2023543) (lf 7969903249436533407766) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346069) (lf 105563585773596) (lf 48929945346069) (lf 48929945346069)) (node (lf 16577405095) (lf 9150666036628746534988) (lf 16577405095) (lf 16577405095)) (node (lf 1777753) (lf 1103489672657010736) (lf 1777753) (lf 1777753)) (node (lf 3178785) (lf 1071967774337515594) (lf 3178785) (lf 3178785))) (node (node (lf 123705863954589) (lf 1035922479141011500) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691323553) (lf 9150666044325327929434) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101313240) (lf 828744803935240200) (lf 15101313240) (lf 15101313240)) (lf 3187075)))) (node (node (node (node (lf 548869) (lf 900805696441352220) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 9150666019036560490540) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 136354743648356) (lf 15235342531) (lf 15235342531)) (node (lf 55531914428452) (lf 7305676339897124077576) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 614411) (lf 1026906483658555416) (lf 614411) (lf 614411)) (node (lf 102266259734699) (lf 7822284280641524072506) (lf 102266259734699) (lf 102266259734699)) (node (lf 48933166948361) (lf 1130534357749841932) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957436235950) (lf 6493974571253223391252) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10134659219) (lf 1117012562409111576) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 8855419050058031251528) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510190665) (lf 1103512761327796256) (lf 6510190665) (lf 6510190665)) (node (lf 2056429) (lf 891802893152731172) (lf 2056429) (lf 2056429))) (node (node (lf 119859250954386) (lf 8412724189696705167388) (lf 119859250954386) (lf 119859250954386)) (node (lf 136902151184565) (lf 123159530176596) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426767385) (lf 1130512370872401982) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244337) (lf 999917871512141912) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597575) (lf 954868683179196480) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 109963242962996) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289283) (lf 1130485978969063432) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 8191246156226359771144) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 774704907479523460) (lf 900818886352863256) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 95119232770189) (lf 9150593969139103825978) (lf 95119232770189) (lf 95119232770189)) (node (lf 99739700883462732043010058) (lf 1103490770289606676) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175169712) (lf 972878684514615316) (lf 16175169712) (lf 16175169712))) (node (node (lf 29139004465157) (lf 136347495776280) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550840499) (lf 13422641224) (lf 12550840499) (lf 12550840499)) (node (lf 14698586323) (lf 1130496976098770982) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 972878685991010346) (lf 3211529) (lf 3211529))) (node (node (lf 846764701413179532) (lf 7084360466799689891884) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12685107357) (lf 1035947767908483158) (lf 12685107357) (lf 12685107357)) (node (lf 6308978770) (lf 1130534361642156102) (lf 6308978770) (lf 6308978770)) (lf 3293511))) (node (node (node (lf 9463472261) (lf 1026937272333533268) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 116560312827956) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 1103490769484300296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243913) (lf 7305577262904345001996) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187975) (lf 12885426200) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 12885606464) (lf 3288719403) (lf 3288719403)) (node (lf 5167947789) (lf 1103478675795738646) (lf 5167947789) (lf 5167947789)) (node (lf 2023603) (lf 828753600967917590) (lf 2023603) (lf 2023603))) (node (node (lf 954862087519248516) (lf 8486313007608072929308) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 103915996881045) (lf 123158993305676) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098997070630109380) (lf 138001058709546) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3326223) (lf 972881985465417790) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 9150485875051465343020) (lf 14966579351) (lf 14966579351)) (node (lf 12819325103) (lf 136347495776342) (lf 12819325103) (lf 12819325103)) (node (lf 1008928926708908190) (lf 7305541231908302716936) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162463))) (node (node (node (lf 1122439) (lf 123152416636939) (lf 1122439) (lf 1122439)) (node (lf 96768164659336) (lf 1008905279691817012) (lf 96768164659336) (lf 96768164659336)) (node (lf 1035941177349128326) (lf 1130491476795719692) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676941) (lf 7305676342096147333132) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731785) (lf 13690830872) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 9150503904843137646664) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 1103473178908606496) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 972878685319921696) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619751945) (lf 7822338307344378200092) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819161239) (lf 1026937269984608340) (lf 12819161239) (lf 12819161239)) (node (lf 48934106603545) (lf 1103500667773452336) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326241) (lf 122058139566174) (lf 3326241) (lf 3326241))) (node (node (lf 123708011454621) (lf 9150566939844758159404) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115288670369) (lf 9150612004428334268512) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101264032) (lf 8191029983444245594120) (lf 15101264032) (lf 15101264032)) (lf 125353386082315)))) (node (node (node (node (lf 286731) (lf 85770967531548) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 9150422829054728552500) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 9150666050922397696102) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260036) (lf 882806691161735176) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 80999653353768227677749252) (lf 1116978477548142616) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 8043681238323460374586) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047028745) (lf 1130491477332590612) (lf 7047028745) (lf 7047028745)) (node (lf 131407076245678) (lf 720657311219318804) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1237139) (lf 1080987063388209176) (lf 1237139) (lf 1237139)) (node (lf 11879686289) (lf 123158724870216) (lf 11879686289) (lf 11879686289)) (node (lf 12396644405983100600336) (lf 1103475378200330276) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1941693) (lf 855785095410728998) (lf 1941693) (lf 1941693))) (node (node (lf 2147721236) (lf 8486529180390187106332) (lf 2147721236) (lf 2147721236)) (node (lf 4161232946) (lf 9150611997831264501844) (lf 4161232946) (lf 4161232946)) (node (lf 123709622493385) (lf 1130534361105285182) (lf 123709622493385) (lf 123709622493385)) (lf 3162431))) (node (node (node (lf 873787397950718084) (lf 981894678989979720) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369281669) (lf 8412634130898297126964) (lf 15369281669) (lf 15369281669)) (node (lf 125907840344261) (lf 1103473177297993736) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 972852293282758664) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828892453707908) (lf 1026919677798285336) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318390243469) (lf 8855473085556978401338) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416455883) (lf 1103503964429336596) (lf 120410416455883) (lf 120410416455883)) (node (lf 811091) (lf 7305793440084505690132) (lf 811091) (lf 811091))) (node (node (lf 99516339626131) (lf 16643981336) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466531) (lf 954875276960628812) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 1103486373450989606) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 7969876238833885413418) (lf 3326217) (lf 3326217))) (node (node (lf 6375612447) (lf 8412526040109193527340) (lf 6375612447) (lf 6375612447)) (node (lf 12685058221) (lf 1035951066443415638) (lf 12685058221) (lf 12685058221)) (node (lf 14967070923) (lf 1130534361910591562) (lf 14967070923) (lf 14967070923)) (lf 3244363))) (node (node (node (lf 10000375941) (lf 14228185172) (lf 10000375941) (lf 10000375941)) (node (lf 11879637157) (lf 1035926877187522612) (lf 11879637157) (lf 11879637157)) (node (lf 56630687899719) (lf 1103500665089097736) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 666609717644263436) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302663) (lf 1008916274136809496) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 9150611986836148224064) (lf 3154468903) (lf 3154468903)) (node (lf 130305886822541) (lf 1130507970141470742) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859795) (lf 6494019608349008805910) (lf 1859795) (lf 1859795))) (node (node (lf 84023517438318590189256710) (lf 98966515908636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857884217955877012) (lf 9150611993433217990732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098997070629994644) (lf 1130514568553513002) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3277077) (lf 999906881764573252) (lf 3277077) (lf 3277077))) (node (node (lf 53328528777241) (lf 112161729380396) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356162593) (lf 16643981398) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610177917086) (lf 828743704423596040) (lf 122610177917086) (lf 122610177917086)) (lf 3309929))) (node (node (node (lf 1122313) (lf 15435874315) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1026919678201331764) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 1103475376589717516) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 909828289194442764) (lf 1957999) (lf 1957999))) (node (node (lf 270353) (lf 1035944469373550616) (lf 270353) (lf 270353)) (node (lf 1450033) (lf 8265096218100487585864) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 1130500274231050272) (lf 7449862223) (lf 7449862223)) (node (lf 66528373178456) (lf 8191327234213792120864) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 396334361072533512) (lf 112160655638556) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 1107989974287270054) (lf 1117009263874195540) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526426882121) (lf 1103512762401538096) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211559) (lf 8191327250706466537534) (lf 3211559) (lf 3211559))) (node (node (lf 1008911880453079196) (lf 9150593961442522431532) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 869299194036617376) (lf 1117015860944126048) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7181492323) (lf 7305631303900850290696) (lf 7181492323) (lf 7181492323)) (lf 98965106622488)))) (node (node (node (node (lf 548899) (lf 954862086109429812) (lf 548899) (lf 548899)) (node (lf 10773348923200854310916) (lf 105565196386356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042086981) (lf 16107044970) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820014244) (lf 1071957875511640072) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 81000834017453136196747268) (lf 918828887084204056) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26391299309604) (lf 8265096210403906191418) (lf 26391299309604) (lf 26391299309604)) (node (lf 119310502125705) (lf 1130496974890811412) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584210993) (lf 7231862348601457147924) (lf 7584210993) (lf 7584210993))) (node (node (lf 1728659) (lf 1080989262411497496) (lf 1728659) (lf 1728659)) (node (lf 132503030833297) (lf 9150611991234194735176) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716473472743178256) (lf 1103486373316771876) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 3195139) (lf 972878685722574886) (lf 3195139) (lf 3195139))) (node (node (lf 10805813397) (lf 1035913683316555804) (lf 10805813397) (lf 10805813397)) (node (lf 105015911276715) (lf 126458065109076) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867454554312) (lf 134703328591940) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3195205))) (node (node (node (lf 2483101701) (lf 1117002667811340360) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 954862082821095476) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 1103478674856214536) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071983720075411622) (lf 5903624713299868942348) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647185) (lf 1116991671687872536) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 136351925076026) (lf 130303739076749) (lf 130303739076749)) (node (lf 113263389532354) (lf 1103512760522489876) (lf 113263389532354) (lf 113263389532354)) (node (lf 2023669) (lf 8191327227616722354196) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670533) (lf 8412490002516081475612) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 116561923440716) (lf 1482805) (lf 1482805)) (node (lf 48384216547396) (lf 1130514568285077542) (lf 48384216547396) (lf 48384216547396)) (node (lf 3260685) (lf 1071950177185366058) (lf 3260685) (lf 3260685))) (node (node (lf 1319071) (lf 9150422824656682041388) (lf 1319071) (lf 1319071)) (node (lf 35738356244527) (lf 15033172054) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034775) (lf 134705073422430) (lf 53332690034775) (lf 53332690034775)) (lf 3244369))) (node (node (node (lf 13221666949) (lf 126452897726550) (lf 13221666949) (lf 13221666949)) (node (lf 11879637129) (lf 12080300084) (lf 11879637129) (lf 11879637129)) (node (lf 98531217821735768159698950) (lf 134699302060040) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 6493929530858903093260) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 1117002666804314136) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 1080969471202246720) (lf 7449468967) (lf 7449468967)) (node (lf 1062962225558880396) (lf 1130514567211335702) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2040053) (lf 7453376400973216923670) (lf 2040053) (lf 2040053))) (node (node (lf 10671546515) (lf 102265050841116) (lf 10671546515) (lf 10671546515)) (node (lf 12819308711) (lf 126457528238156) (lf 12819308711) (lf 12819308711)) (node (lf 52232641470487) (lf 1130534359763107882) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227927) (lf 108864000032838) (lf 3227927) (lf 3227927))) (node (node (lf 87046200935750735069642768) (lf 954857686116761644) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691421873) (lf 125358956118106) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510338081) (lf 6051207670890045292552) (lf 6510338081) (lf 6510338081)) (lf 3285391))) (node (node (node (lf 9740205143286557491204) (lf 16643981319) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 58827831894059) (lf 8855473082258443518004) (lf 58827831894059) (lf 58827831894059)) (node (lf 4899528713) (lf 138001058463756) (lf 4899528713) (lf 4899528713)) (node (lf 62129856897071) (lf 1071957875780075532) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879456909) (lf 14227767320) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 1008916274136924232) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972615) (lf 1103489671583268896) (lf 14966972615) (lf 14966972615)) (node (lf 136905775325369) (lf 765702103586127908) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698127507) (lf 954848890023739420) (lf 14698127507) (lf 14698127507)) (node (lf 1107989973884518550) (lf 8855419056655101018196) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526963769429) (lf 134703731900490) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326247) (lf 972885278631592004) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 9150611975841031946284) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 136354475212896) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 6493992579054663139336) (lf 15504007363) (lf 15504007363)) (lf 116557292929048))))) (node (node (node (node (node (lf 90117) (lf 136348502523928) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 1080958476085968940) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 1117018059967381604) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 7305658325498614562824) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 900799099506311300) (lf 918820090991050776) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816082649251) (lf 9150666023434607001652) (lf 102816082649251) (lf 102816082649251)) (node (lf 7047028805) (lf 1103503963892465676) (lf 7047028805) (lf 7047028805)) (node (lf 132507192058063) (lf 7453160227091591118868) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1204243) (lf 136347495612440) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333678096) (lf 1117002666804428872) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6510207049) (lf 1130525562998865952) (lf 6510207049) (lf 6510207049)) (node (lf 136905573990584) (lf 1071957877390688292) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 102265185861778) (lf 85769021210652) (lf 102265185861778) (lf 102265185861778)) (node (lf 16711688377) (lf 1008922871877861460) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769417) (lf 16443179112) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326251) (lf 999907975907491910) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597573) (lf 1080962875676033076) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 8265042163909842763828) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713432342723) (lf 1103463281693196296) (lf 112713432342723) (lf 112713432342723)) (node (lf 65428391780423) (lf 882780300735184904) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 112710479093893) (lf 1035922479140667416) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511147) (lf 1116994970223034426) (lf 103915728511147) (lf 103915728511147)) (node (lf 118760746287240) (lf 1103486372243030036) (lf 118760746287240) (lf 118760746287240)) (node (lf 132507124990128) (lf 855785094202769428) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 46731190542357) (lf 1117019159478976536) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 126457259802696) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 137999715991588) (lf 5839151123) (lf 5839151123)) (node (lf 3318163) (lf 828759099868315690) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 10469851164) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559227) (lf 131955623329876) (lf 12953559227) (lf 12953559227)) (node (lf 1117015867454554312) (lf 134703462809670) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211591))) (node (node (node (lf 2483200005) (lf 13691314252) (lf 2483200005) (lf 2483200005)) (node (lf 1368227) (lf 954862084163272756) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 1130507969201946632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755045) (lf 828743704692031500) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647199) (lf 1080966172666970136) (lf 647199) (lf 647199)) (node (lf 8707709974640019669132) (lf 9150539929242110165056) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5167996997) (lf 1103473178237517846) (lf 5167996997) (lf 5167996997)) (node (lf 2056439) (lf 6272631657866327261206) (lf 2056439) (lf 2056439))) (node (node (lf 954862087519248530) (lf 7379508363183486566428) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3557064724) (lf 8412724216084984234060) (lf 3557064724) (lf 3557064724)) (node (lf 119311307530389) (lf 1130534359494672422) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244303) (lf 891809490222497840) (lf 3244303) (lf 3244303))) (node (node (lf 1564831) (lf 105564659515436) (lf 1564831) (lf 1564831)) (node (lf 106115691405471) (lf 1117019159478976598) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913153249393488019486) (lf 6272523563778688778248) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227993))) (node (node (node (lf 188423) (lf 704523) (lf 188423) (lf 188423)) (node (lf 12416589961) (lf 119858847760436) (lf 12416589961) (lf 12416589961)) (node (lf 8486430125394151096454) (lf 1130484879725854732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177957) (lf 738667311682322444) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731789) (lf 1035940071326973976) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 136352327729216) (lf 16040468655) (lf 16040468655)) (node (lf 778319) (lf 1103512760656707606) (lf 778319) (lf 778319)) (node (lf 8121147495) (lf 828753601639006240) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768329) (lf 900805694495195164) (lf 18143619768329) (lf 18143619768329)) (node (lf 16577405079) (lf 131955086458956) (lf 16577405079) (lf 16577405079)) (node (lf 53332287348821) (lf 1103490772168654896) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211553) (lf 999917876880851032) (lf 3211553) (lf 3211553))) (node (node (lf 123708011454623) (lf 94565114232876) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171377) (lf 131956025983066) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709958062240) (lf 7305586267904576503816) (lf 123709958062240) (lf 123709958062240)) (lf 3219847)))) (node (node (node (node (lf 155655) (lf 954848891969896476) (lf 155655) (lf 155655)) (node (lf 12013887651) (lf 131952938975276) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 1080990361923174502) (lf 14161633475) (lf 14161633475)) (node (lf 57181383196708) (lf 765686710423339016) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 1155085) (lf 1035913683047514136) (lf 1155085) (lf 1155085)) (node (lf 102266125508770) (lf 9150449853951027707962) (lf 102266125508770) (lf 102266125508770)) (node (lf 57729259970569) (lf 1103464382010146836) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080995317645164718) (lf 828750302298767380) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1220755) (lf 14630469656) (lf 1220755) (lf 1220755)) (node (lf 12953460911) (lf 119860189937736) (lf 12953460911) (lf 12953460911)) (node (lf 7583932489) (lf 1130534359092019232) (lf 7583932489) (lf 7583932489)) (node (lf 2056381) (lf 1071946878650482724) (lf 2056381) (lf 2056381))) (node (node (lf 119859250970770) (lf 1008892085552283676) (lf 119859250970770) (lf 119859250970770)) (node (lf 16711622837) (lf 8486529211176512684116) (lf 16711622837) (lf 16711622837)) (node (lf 103971162662587912732344344) (lf 1130514569895690302) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3260721) (lf 1071975465952804952) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335443) (lf 918844284206678088) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 7822338320538517733428) (lf 15369347237) (lf 15369347237)) (node (lf 125907840311491) (lf 1103469878763061256) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008828350631) (lf 891787499989942280) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 918820095555379332) (lf 954862082686615576) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130303739125925) (lf 123157785346106) (lf 130303739125925) (lf 130303739125925)) (node (lf 99740291179273090748661770) (lf 1130512368053829652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 999900282278887444) (lf 974947) (lf 974947))) (node (node (lf 46732801187861) (lf 868376) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 9150666034429723279432) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 1130500274633703462) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 999900283755282474) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 7527082324569524437036) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 1117012562409111638) (lf 12953559221) (lf 12953559221)) (node (lf 6107578442) (lf 1130525565817438282) (lf 6107578442) (lf 6107578442)) (lf 3342663))) (node (node (node (lf 10000343173) (lf 1026937269984591883) (lf 10000343173) (lf 10000343173)) (node (lf 1892519) (lf 981883680853770292) (lf 1892519) (lf 1892519)) (node (lf 8412670172895966150788) (lf 1130512367248523272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755017) (lf 7453151215494289850380) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302673) (lf 918844280247222296) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 119859653066816) (lf 3288719399) (lf 3288719399)) (node (lf 42336164282380) (lf 1130500273559961622) (lf 42336164282380) (lf 42336164282380)) (node (lf 2056419) (lf 7453232285785140805654) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 810733701947621404) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 8486529206778466173004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098997070630109332) (lf 1130507971483648042) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3178773) (lf 104465953521726) (lf 3178773) (lf 3178773))) (node (node (lf 14966841503) (lf 109962706092076) (lf 14966841503) (lf 14966841503)) (node (lf 12819325087) (lf 868438) (lf 12819325087) (lf 12819325087)) (node (lf 123160269373598) (lf 7453115184498247565320) (lf 123160269373598) (lf 123160269373598)) (lf 3244383))) (node (node (node (lf 1237127) (lf 1080987064931844192) (lf 1237127) (lf 1237127)) (node (lf 101166211170440) (lf 9150593965840568942644) (lf 101166211170440) (lf 101166211170440)) (node (lf 1646665) (lf 1103472078054785036) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 765688909446594572) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473609) (lf 116554004594712) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 112163608428616) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 1130494776672829472) (lf 7449731147) (lf 7449731147)) (node (lf 2040055) (lf 999900283084193824) (lf 2040055) (lf 2040055))) (node (node (lf 48930482233365) (lf 8412634117704157593628) (lf 48930482233365) (lf 48930482233365)) (node (lf 16577454247) (lf 1035944469373567060) (lf 16577454247) (lf 16577454247)) (node (lf 53332287348809) (lf 1130525564072607792) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195173) (lf 1071978769453793374) (lf 3195173) (lf 3195173))) (node (node (lf 123708011454609) (lf 119858310889516) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194305118384) (lf 125359358771296) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859683) (lf 675614717875765256) (lf 1859683) (lf 1859683)) (lf 9060565003)))) (node (node (node (node (lf 548875) (lf 85769020735499) (lf 548875) (lf 548875)) (node (lf 55528894275619) (lf 102266661453876) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734412161093) (lf 131956831289446) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008066820260004) (lf 891813890416492552) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 81000833945388945089052676) (lf 10469212184) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 8265042167208377647162) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333745161) (lf 1103472078591655956) (lf 57730333745161) (lf 57730333745161)) (node (lf 1974385) (lf 6272631656766815633428) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 1117015860944044056) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 8486529204579442917448) (lf 16174686381) (lf 16174686381)) (node (lf 12396716463577138528272) (lf 1130496975964553252) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 137455329968316) (lf 882806693175001126) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 2147721228) (lf 1026906484061798428) (lf 2147721228) (lf 2147721228)) (node (lf 3959832618) (lf 125358553464916) (lf 3959832618) (lf 3959832618)) (node (lf 136904298930389) (lf 1103490773510832196) (lf 136904298930389) (lf 136904298930389)) (lf 3277119))) (node (node (node (lf 1089541) (lf 1008916276754251848) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 918833287144243252) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342661) (lf 1130494775062216712) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805189808295) (lf 999873891047030792) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 139275) (lf 1035926877187244056) (lf 139275) (lf 139275)) (node (lf 103915728511117) (lf 126456320278586) (lf 103915728511117) (lf 103915728511117)) (node (lf 120410282221763) (lf 1130525562193559572) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 7453367392674450538516) (lf 811059) (lf 811059))) (node (node (lf 117108525670547) (lf 6641602571436743295004) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466515) (lf 954875278302806092) (lf 1466515) (lf 1466515)) (node (lf 981901281160872082) (lf 1130507971215212582) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178765) (lf 7453376411968333201450) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 810742498040643628) (lf 4228112407) (lf 4228112407)) (node (lf 12685058205) (lf 123152416637014) (lf 12685058205) (lf 12685058205)) (node (lf 14698569931) (lf 1103503968992739416) (lf 14698569931) (lf 14698569931)) (lf 3342667))) (node (node (node (lf 11074117765) (lf 123154362794070) (lf 11074117765) (lf 11074117765)) (node (lf 12416508069) (lf 98963160743988) (lf 12416508069) (lf 12416508069)) (node (lf 98530627489893313900199942) (lf 1130522262853320712) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 8781316788803793485836) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433735) (lf 1026930672914726936) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 125357211287616) (lf 4228243499) (lf 4228243499)) (node (lf 129756131049668) (lf 1103489670912180246) (lf 129756131049668) (lf 129756131049668)) (node (lf 1859763) (lf 972878684648833046) (lf 1859763) (lf 1859763))) (node (node (lf 10256777027746147745798) (lf 8264979100320919928860) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857885867424645268) (lf 125358016593996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775721031) (lf 1130525563669954602) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326229) (lf 107764488405060) (lf 3326229) (lf 3326229))) (node (node (lf 53330676293661) (lf 954857684774584364) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362584112) (lf 9150593986731289870426) (lf 4362584112) (lf 4362584112)) (node (lf 1843297) (lf 7305577260705321746440) (lf 1843297) (lf 1843297)) (lf 3342697))) (node (node (node (lf 9739988966106397196292) (lf 1106026) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827026571307) (lf 8855464075059188760628) (lf 58827026571307) (lf 58827026571307)) (node (lf 40136939708425) (lf 1130496974353940492) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929895) (lf 972878683977744396) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 401425) (lf 116555346771992) (lf 401425) (lf 401425)) (node (lf 35737416622125) (lf 8855392028460266979400) (lf 35737416622125) (lf 35737416622125)) (node (lf 13893198023) (lf 134702523744288) (lf 13893198023) (lf 13893198023)) (node (lf 8121139304) (lf 8781650066171335786528) (lf 8121139304) (lf 8121139304))) (node (node (lf 12550660253) (lf 954848888681562140) (lf 12550660253) (lf 12550660253)) (node (lf 1107989974287270038) (lf 14227783764) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 48934106505241) (lf 1130534360165761072) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227943) (lf 7969885260326791331908) (lf 3227943) (lf 3227943))) (node (node (lf 8265006124671624773776) (lf 123156845821996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 869298094524989600) (lf 15033253984) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15504023779) (lf 7969714090555602108424) (lf 15504023779) (lf 15504023779)) (lf 105562176487448)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008905281637974068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 7527172400960118521908) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926090784102505085681668) (lf 16643981418) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 7305766411889671651336) (lf 1892455) (lf 1892455))) (node (node (lf 95118293082253) (lf 954857684640038936) (lf 95118293082253) (lf 95118293082253)) (node (lf 26391299309580) (lf 9150539925943575281722) (lf 26391299309580) (lf 26391299309580)) (node (lf 119310502109321) (lf 1103478675661520916) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584161841) (lf 828753600833699860) (lf 7584161841) (lf 7584161841))) (node (node (lf 1220629) (lf 1117018059967332376) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 125357748158536) (lf 12953460881) (lf 12953460881)) (node (lf 1728595) (lf 1103490771363348516) (lf 1728595) (lf 1728595)) (node (lf 3219847) (lf 999900283486847014) (lf 3219847) (lf 3219847))) (node (node (lf 10805813389) (lf 9150620974244193681436) (lf 10805813389) (lf 10805813389)) (node (lf 12819325107) (lf 1080980466318524500) (lf 12819325107) (lf 12819325107)) (node (lf 123159866671304) (lf 1130514570432561222) (lf 123159866671304) (lf 123159866671304)) (lf 3227973))) (node (node (node (lf 4630585349) (lf 13422878792) (lf 4630585349) (lf 4630585349)) (node (lf 1324083581831888902) (lf 8043735278220454035508) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 125908377247941) (lf 1130500272620437512) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108012517094375590) (lf 6051198665889813790732) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 253963) (lf 12080021528) (lf 253963) (lf 253963)) (node (lf 6936768500368374268044) (lf 8486403099391829803072) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119860593524939) (lf 1130534358286712852) (lf 119860593524939) (lf 119860593524939)) (node (lf 2056437) (lf 6493974572352735019030) (lf 2056437) (lf 2056437))) (node (node (lf 117110136348821) (lf 8486276978811053899804) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140480991253) (lf 1035940071327055948) (lf 29140480991253) (lf 29140480991253)) (node (lf 48384216547348) (lf 1130525563401519142) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293453) (lf 972878686393663536) (lf 3293453) (lf 3293453))) (node (node (lf 10805829783) (lf 102266124582956) (lf 10805829783) (lf 10805829783)) (node (lf 35738356244511) (lf 125351439925334) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690034719) (lf 1130534363252768862) (lf 53332690034719) (lf 53332690034719)) (lf 3260753))) (node (node (node (lf 13221798021) (lf 131950455947350) (lf 13221798021) (lf 13221798021)) (node (lf 12416508041) (lf 8265123228703135580212) (lf 12416508041) (lf 12416508041)) (node (lf 113812943986883) (lf 137997836943368) (lf 113812943986883) (lf 113812943986883)) (node (lf 60480320979018) (lf 828744804203675660) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1695919) (lf 13422362648) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 1116998268758081600) (lf 7449600047) (lf 7449600047)) (node (lf 129756131000460) (lf 1103500666028621846) (lf 129756131000460) (lf 129756131000460)) (node (lf 2007269) (lf 7969885235038023893014) (lf 2007269) (lf 2007269))) (node (node (lf 86871553228934) (lf 7379562406379015110684) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819308695) (lf 1080976068272013388) (lf 12819308695) (lf 12819308695)) (node (lf 52232641372183) (lf 134702523875376) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 1071965575314260038) (lf 3277079) (lf 3277079))) (node (node (lf 87046201075363972919820304) (lf 8855392013067104190508) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691421857) (lf 8855473103149164445786) (lf 106115691421857) (lf 106115691421857)) (node (lf 6510288929) (lf 6124994647185017716744) (lf 6510288929) (lf 6510288929)) (lf 3309935))) (node (node (node (lf 9740205143287027277830) (lf 16644104312) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90067113590792198824411146) (lf 9150620987438333214772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333745223) (lf 1130507969470382092) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076833839) (lf 891789699013197836) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805715081) (lf 123151745466392) (lf 10805715081) (lf 10805715081)) (node (lf 62125695672337) (lf 1026930672914841672) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714439) (lf 1103490771094913056) (lf 16040714439) (lf 16040714439)) (node (lf 136905708437720) (lf 792723701350400036) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14698373277) (lf 8855392004271011168284) (lf 14698373277) (lf 14698373277)) (node (lf 12953526453) (lf 9150566961834990714964) (lf 12953526453) (lf 12953526453)) (node (lf 53332287332377) (lf 138002266783818) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162411) (lf 1071964470836527172) (lf 3162411) (lf 3162411))) (node (node (lf 2617548835) (lf 125355869110316) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 8855473108646722584676) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 7305649318299359805448) (lf 15504007331) (lf 15504007331)) (lf 9060401176))))) (node (node (node (node (node (lf 155653) (lf 810733703893778460) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 1116987273641803820) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 15301689444) (lf 13624729795) (lf 13624729795)) (node (lf 57181383442500) (lf 747672311913824264) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 106507) (lf 954848888546885656) (lf 106507) (lf 106507)) (node (lf 837765199746654370) (lf 131953475846196) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 4899512329) (lf 134699570495500) (lf 4899512329) (lf 4899512329)) (node (lf 132507192058031) (lf 7969669061156398088212) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675923) (lf 704536) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333661712) (lf 13422477384) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7583948873) (lf 134700912672800) (lf 7583948873) (lf 7583948873)) (node (lf 2056411) (lf 7305793448880598712356) (lf 2056411) (lf 2056411))) (node (node (lf 119857371906194) (lf 1116978477548617756) (lf 119857371906194) (lf 119857371906194)) (node (lf 2039993) (lf 8855446078252865290324) (lf 2039993) (lf 2039993)) (node (lf 53332287234073) (lf 134706147819630) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178801) (lf 8781650087062056714310) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204359) (lf 12080701492) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 8412616116499787612212) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111478853827) (lf 1130484879457419272) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808136231) (lf 7453376393276635529224) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552835717) (lf 1116987273641295896) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 12482953274) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 1130507970007253012) (lf 1663051) (lf 1663051)) (node (lf 132507124990128) (lf 882806691967041556) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 29138736029701) (lf 15435874328) (lf 29138736029701) (lf 29138736029701)) (node (lf 3959857203) (lf 1080973869248757832) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 1103512761596231716) (lf 6107586627) (lf 6107586627)) (node (lf 3350935) (lf 7305703380186586021930) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638221) (lf 9150666010240467468316) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107381) (lf 136353669906516) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 138001997692998) (lf 1794139) (lf 1794139)) (lf 3227975))) (node (node (node (lf 4630683653) (lf 116557292945492) (lf 4630683653) (lf 4630683653)) (node (lf 15503515811) (lf 8855392017465150701620) (lf 15503515811) (lf 15503515811)) (node (lf 7822338331541218279556) (lf 1103489669972656136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498697) (lf 7010429357724455305228) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647215) (lf 1116994970222805016) (lf 647215) (lf 647215)) (node (lf 8707709976289488437388) (lf 116561118134336) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5167996941) (lf 1130494776001740822) (lf 5167996941) (lf 5167996941)) (node (lf 2023651) (lf 6493992586751244533782) (lf 2023651) (lf 2023651))) (node (node (lf 954862087049461892) (lf 7527082315773431414812) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517816152213) (lf 1008918473831350348) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 1103478677137915946) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260687) (lf 8191327243009885143088) (lf 3260687) (lf 3260687))) (node (node (lf 1826975) (lf 8265042159511796252716) (lf 1826975) (lf 1826975)) (node (lf 12953575599) (lf 15435874390) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195727) (lf 6493884492663606050824) (lf 123710025195727) (lf 123710025195727)) (lf 3277145))) (node (node (node (lf 319495) (lf 14630838362) (lf 319495) (lf 319495)) (node (lf 828759099600830600) (lf 8412724202890844700724) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1035937878814244998) (lf 1103464381473275916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175177933) (lf 828753600296828940) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473613) (lf 1080976068271767576) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 918844280918343752) (lf 11745452199) (lf 11745452199)) (node (lf 909391) (lf 1130534358420930582) (lf 909391) (lf 909391)) (node (lf 8121147479) (lf 891813892027105312) (lf 8121147479) (lf 8121147479))) (node (node (lf 48930482233367) (lf 9150485866255372320796) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819259559) (lf 136353133035596) (lf 12819259559) (lf 12819259559)) (node (lf 48934106603593) (lf 1130512369932877872) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244321) (lf 118759604682840) (lf 3244321) (lf 3244321))) (node (node (lf 106113677893777) (lf 1116987273641639980) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557171361) (lf 136354072559706) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101313184) (lf 7453160220494521352200) (lf 15101313184) (lf 15101313184)) (lf 9059893259)))) (node (node (node (node (lf 286727) (lf 1008892087498440732) (lf 286727) (lf 286727)) (node (lf 15235113123) (lf 136350985551916) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 1117019159479009382) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 7305703361494888349704) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 42333143932933) (lf 85769020735512) (lf 42333143932933) (lf 42333143932933)) (node (lf 102266259726498) (lf 7527172404258653405242) (lf 102266259726498) (lf 102266259726498)) (node (lf 7047159881) (lf 1130485979774369812) (lf 7047159881) (lf 7047159881)) (node (lf 131957436039342) (lf 7969714097152671875092) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 12013707411) (lf 1026943867054456856) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 1008916274808094792) (lf 16174686383) (lf 16174686383)) (node (lf 7584096333) (lf 1103473179177041956) (lf 7584096333) (lf 7584096333)) (node (lf 2007277) (lf 828755801064947750) (lf 2007277) (lf 2007277))) (node (node (lf 1286173) (lf 9150593952646429409308) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 1026937270387376212) (lf 16711688377) (lf 16711688377)) (node (lf 103972048137830297584074776) (lf 1130525565012131902) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3309873))) (node (node (node (lf 1597587) (lf 954873081225707592) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 918833285802065972) (lf 12148056197) (lf 12148056197)) (node (lf 125908377182403) (lf 1130491476527284232) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 8781541966586139164680) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 918828891648401540) (lf 98961818288152) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460059277) (lf 9150611983537613340730) (lf 103915460059277) (lf 103915460059277)) (node (lf 99740291233317385788735498) (lf 1130514567077117972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 101165002719252) (lf 974931) (lf 974931))) (node (node (lf 83417800140907063963435012) (lf 1117024657037197336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170899) (lf 131954818023496) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 134702523793446) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 101166479114282) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 7822230229749414133804) (lf 2214846487) (lf 2214846487)) (node (lf 12953559213) (lf 14630469718) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066955) (lf 134703731245130) (lf 122610245066955) (lf 122610245066955)) (lf 3162443))) (node (node (node (lf 11074084997) (lf 116557293109332) (lf 11074084997) (lf 11074084997)) (node (lf 15503515811) (lf 1008905279020646452) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167501956) (lf 1103492968507588616) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66528037642341) (lf 7969660049559096819724) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433745) (lf 954873077803057176) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 9150593972437638709312) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871749) (lf 134702523662358) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056403) (lf 7969741119849947774998) (lf 2056403) (lf 2056403))) (node (node (lf 47830836387863) (lf 8855247889082935050268) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759956) (lf 1026932872340865100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9002984002601856041108) (lf 1130511270018580522) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195157) (lf 909834889216999492) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 918828889097732140) (lf 1318945) (lf 1318945)) (node (lf 864796144299262110) (lf 1117024657037197398) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1008928926708908190) (lf 630578721601978376) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3318163))) (node (node (node (lf 1368199) (lf 1117015861950873696) (lf 1368199) (lf 1368199)) (node (lf 101166882275464) (lf 123157382692916) (lf 101166882275464) (lf 101166882275464)) (node (lf 4899528773) (lf 1103473177566429196) (lf 4899528773) (lf 4899528773)) (node (lf 15906480301) (lf 792710507210866700) (lf 15906480301) (lf 15906480301))) (node (node (lf 139273) (lf 1008922871206674456) (lf 139273) (lf 139273)) (node (lf 16040452263) (lf 954873077937373256) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 1130496975696117792) (lf 6375989319) (lf 6375989319)) (node (lf 2023655) (lf 101165808025632) (lf 2023655) (lf 2023655))) (node (node (lf 48929945329673) (lf 918820093004709916) (lf 48929945329673) (lf 48929945329673)) (node (lf 16577454231) (lf 116555346788436) (lf 16577454231) (lf 16577454231)) (node (lf 66526963769431) (lf 134701986414640) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227941) (lf 130854232637544) (lf 3227941) (lf 3227941))) (node (node (lf 864779649745649808) (lf 8412724198492798189612) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 869299194305118368) (lf 126458870415456) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6913040483) (lf 6493974564656153624584) (lf 6913040483) (lf 6913040483)) (lf 85770966892568)))) (node (node (node (node (lf 286739) (lf 11543085063) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 7527136372163099492404) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 136354877866086) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099004218327990436) (lf 972878683709308936) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81000834017446539126980612) (lf 810742494416699416) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 8412616119798322495546) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502125765) (lf 1103473178103300116) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584211049) (lf 6493992585651732906004) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161207443) (lf 15033171992) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 1026930673317609544) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396716473472877428752) (lf 1103478676735262756) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 3162371) (lf 891813892429758502) (lf 3162371) (lf 3162371))) (node (node (lf 1946320908) (lf 9150611967044938924060) (lf 1946320908) (lf 1946320908)) (node (lf 105016045559979) (lf 8855473099850629562452) (lf 105016045559979) (lf 105016045559979)) (node (lf 136903762026697) (lf 1130514570298343492) (lf 136903762026697) (lf 136903762026697)) (lf 3350935))) (node (node (node (lf 872488965) (lf 1026930675263766600) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 9150503893848021368884) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 1103475376321282056) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846534) (lf 1071931485487693832) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 139271) (lf 98963160465432) (lf 139271) (lf 139271)) (node (lf 130304007577741) (lf 12483117114) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410416439491) (lf 134700107366420) (lf 120410416439491) (lf 120410416439491)) (node (lf 679987) (lf 891794097059708948) (lf 679987) (lf 679987))) (node (node (lf 117110136283283) (lf 7527046286976412385308) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824099) (lf 8855392030659290234956) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 1103490771497566246) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 891806191687614506) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 9150395803058917769260) (lf 6375596055) (lf 6375596055)) (node (lf 12684992669) (lf 1080987063388209238) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967331868874) (lf 134704670769240) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 123151745466379) (lf 13221601413) (lf 13221601413)) (node (lf 11208532105) (lf 1080962874132316212) (lf 11208532105) (lf 11208532105)) (node (lf 98531217785703672605851654) (lf 1103503963624030216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960349040712) (lf 6051207673089068548108) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1695879) (lf 1035937872303685656) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 9150620994035402981440) (lf 7449468971) (lf 7449468971)) (node (lf 112713499443340) (lf 1103490770423824406) (lf 112713499443340) (lf 112713499443340)) (node (lf 1728691) (lf 101165136936982) (lf 1728691) (lf 1728691))) (node (node (lf 10256777031044749778950) (lf 8412553052910864777244) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819308723) (lf 8855473095452583051340) (lf 12819308723) (lf 12819308723)) (node (lf 52232775720983) (lf 134701583761450) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162391) (lf 1071964475802632260) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293657) (lf 8043735273822407524396) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362584096) (lf 123159932829786) (lf 4362584096) (lf 4362584096)) (node (lf 6510338137) (lf 7969660047360073564168) (lf 6510338137) (lf 6510338137)) (lf 3162479))) (node (node (node (lf 79791760533807327459983364) (lf 1117024657037197319) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58826892337187) (lf 9150611980239078457396) (lf 58826892337187) (lf 58826892337187)) (node (lf 5973286983) (lf 1103478675124649996) (lf 5973286983) (lf 5973286983)) (node (lf 62129856929871) (lf 999900281742016524) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9731940489) (lf 1080980466318344216) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446959) (lf 9150539933640156676168) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972619) (lf 138001058627616) (lf 14966972619) (lf 14966972619)) (node (lf 8121139288) (lf 828753601907441700) (lf 8121139288) (lf 8121139288))) (node (node (lf 14698143901) (lf 8412670146501176623132) (lf 14698143901) (lf 14698143901)) (node (lf 1107986675349635222) (lf 8265123246295321624660) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526426882073) (lf 134703329247300) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260711) (lf 8191246189211708604484) (lf 3260711) (lf 3260711))) (node (node (lf 1008911880453079184) (lf 8486529189186280128556) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1597507) (lf 9150666047623862812768) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 720650714149552136) (lf 15369789635) (lf 15369789635)) (lf 109960223064088)))) (node (node (node (node (lf 1106053) (lf 1026919680147488820) (lf 1106053) (lf 1106053)) (node (lf 11611185315) (lf 7822320306140008218676) (lf 11611185315) (lf 11611185315)) (node (lf 97926681079912863791333380) (lf 136355548954736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 7305793433487435923464) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112710479126669) (lf 94563771711512) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741830492172) (lf 116560715481146) (lf 24741830492172) (lf 24741830492172)) (node (lf 118760746303684) (lf 1130500273425743892) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129789796400) (lf 6494019607249497178132) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 29138736029715) (lf 15301640216) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174817457) (lf 1035937872572366920) (lf 16174817457) (lf 16174817457)) (node (lf 5839167571) (lf 1130514568150859812) (lf 5839167571) (lf 5839167571)) (node (lf 3252619) (lf 101166210678822) (lf 3252619) (lf 3252619))) (node (node (lf 12684894365) (lf 126454307012636) (lf 12684894365) (lf 12684894365)) (node (lf 12819325099) (lf 1117009263874359380) (lf 12819325099) (lf 12819325099)) (node (lf 136354476007636) (lf 1103500669249847366) (lf 136354476007636) (lf 136354476007636)) (lf 3260741))) (node (node (node (lf 1409392645) (lf 954875280248963148) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 8265096207105371308084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289221) (lf 134702523547656) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720617126) (lf 6124985642184786214924) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 385035) (lf 918836583665713176) (lf 385035) (lf 385035)) (node (lf 8707709976289488486564) (lf 109964048269376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119860459299010) (lf 1103469879702585366) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007267) (lf 828750302432985110) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283269) (lf 774704904928591900) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557179428) (lf 13690912844) (lf 3557179428) (lf 3557179428)) (node (lf 46734747664404) (lf 134701315325990) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326221) (lf 101166881767472) (lf 3326221) (lf 3326221))) (node (node (lf 12819112095) (lf 7527136367765052981292) (lf 12819112095) (lf 12819112095)) (node (lf 1432179870104141854) (lf 1117018059967332438) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 53332690001999) (lf 134706147213416) (lf 53332690001999) (lf 53332690001999)) (lf 3293521))) (node (node (node (lf 7231862348606289805445) (lf 136348502523990) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589989) (lf 8412697181293080428596) (lf 12416589989) (lf 12416589989)) (node (lf 127007083520195) (lf 1103512759717183496) (lf 127007083520195) (lf 127007083520195)) (node (lf 60480320978986) (lf 7231799293808627335180) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 927837191354318982) (lf 112155958018072) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 12885770304) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 1130525562327777302) (lf 1695823) (lf 1695823)) (node (lf 2007253) (lf 8191246163922941165590) (lf 2007253) (lf 2007253))) (node (node (lf 18143619768341) (lf 8486367050803601473564) (lf 18143619768341) (lf 18143619768341)) (node (lf 16577454265) (lf 1117004865827848268) (lf 16577454265) (lf 16577454265)) (node (lf 65427317907479) (lf 138001058758704) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293463) (lf 972888582535184458) (lf 3293463) (lf 3293463))) (node (node (lf 87046201075363972919787536) (lf 9150539918246993887276) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691389105) (lf 126458467762266) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332622901280) (lf 6272568599774962565128) (lf 53332622901280) (lf 53332622901280)) (lf 3342703))) (node (node (node (lf 9731907717) (lf 16643981323) (lf 9731907717) (lf 9731907717)) (node (lf 90068884478223274941366282) (lf 126455917625396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166964745) (lf 1103489670241091596) (lf 48933166964745) (lf 48933166964745)) (node (lf 110620845065368920025317422) (lf 1071933684510949388) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456905) (lf 125351037157400) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 1035937872303800392) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040845519) (lf 1103492970118201376) (lf 16040845519) (lf 16040845519)) (node (lf 136905708437688) (lf 972878685588357156) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14698143891) (lf 9150539909450900865052) (lf 14698143891) (lf 14698143891)) (node (lf 1515701) (lf 119860995244116) (lf 1515701) (lf 1515701)) (node (lf 66526426865737) (lf 134704671424600) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195179) (lf 909835983359918150) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 8855473077860397006892) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 9150621013826612281444) (lf 13356277955) (lf 13356277955)) (node (lf 1035953273856082082) (lf 8191093033839028895752) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 123154362794008))))) (node (node (node (node (node (lf 286725) (lf 837755296490422283) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 11543593004) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 9150666049822886068324) (lf 14161600707) (lf 14161600707)) (node (lf 57181383442468) (lf 6494019600652427411464) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 352267) (lf 85767678558232) (lf 352267) (lf 352267)) (node (lf 95669055742114) (lf 136351522422836) (lf 95669055742114) (lf 95669055742114)) (node (lf 57730333745221) (lf 137998105378828) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957436235982) (lf 675621314945531924) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 3422740499) (lf 1035947767908483096) (lf 3422740499) (lf 3422740499)) (node (lf 11879702701) (lf 8265123239698251857992) (lf 11879702701) (lf 11879702701)) (node (lf 7584096335) (lf 137999447556128) (lf 7584096335) (lf 7584096335)) (node (lf 2056379) (lf 8191237164420267802660) (lf 2056379) (lf 2056379))) (node (node (lf 119859250970780) (lf 9150566931048665137180) (lf 119859250970780) (lf 119859250970780)) (node (lf 12953526453) (lf 9150593983432754987092) (lf 12953526453) (lf 12953526453)) (node (lf 66526963769369) (lf 138004682702958) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211569) (lf 1071965570348154950) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335431) (lf 900825483422728203) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 9150485879449511854132) (lf 12148121765) (lf 12148121765)) (node (lf 125907571876035) (lf 1103464381204840456) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526599) (lf 7969885227341442498568) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552966797) (lf 11543085080) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460059301) (lf 8412724206189379584058) (lf 103915460059301) (lf 103915460059301)) (node (lf 58829979623499) (lf 1103489670777962516) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175186096) (lf 891813891221798932) (lf 16175186096) (lf 16175186096))) (node (node (lf 46732801155093) (lf 131948912394264) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482931) (lf 1117002666804592712) (lf 1482931) (lf 1482931)) (node (lf 6107586579) (lf 1130534359360454692) (lf 6107586579) (lf 6107586579)) (node (lf 3178761) (lf 792726999885283370) (lf 3178761) (lf 3178761))) (node (node (lf 103914386137229) (lf 136349911810076) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107373) (lf 1008926169741606998) (lf 12685107373) (lf 12685107373)) (node (lf 51683154083914) (lf 1103512763877933126) (lf 51683154083914) (lf 51683154083914)) (lf 3260743))) (node (node (node (lf 4630814725) (lf 1008922873824018516) (lf 4630814725) (lf 4630814725)) (node (lf 1433767) (lf 9150539922645040398388) (lf 1433767) (lf 1433767)) (node (lf 8412634141899923931268) (lf 1130511267736879112) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642343) (lf 7231790286609372577804) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81605370723245044590002182) (lf 1116998268757737496) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 1116998268757917760) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 1130496975025029142) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 7231862349700968775702) (lf 2023635) (lf 2023635))) (node (node (lf 7822230220957683957892) (lf 8412526031313100505116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 9150593979034708475980) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 1130500274902138922) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293455) (lf 999895881279586352) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 8486403088396713525292) (lf 12819095703) (lf 12819095703)) (node (lf 12953575583) (lf 131948912394326) (lf 12953575583) (lf 12953575583)) (node (lf 123160269373646) (lf 7231754255613330292744) (lf 123160269373646) (lf 123160269373646)) (lf 3342681))) (node (node (node (lf 581639) (lf 123154362876000) (lf 581639) (lf 581639)) (node (lf 101166882275492) (lf 8486511179185817124916) (lf 101166882275492) (lf 101166882275492)) (node (lf 1035941177416278150) (lf 1103469879031496716) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175177901) (lf 828755799320117260) (lf 16175177901) (lf 16175177901))) (node (node (lf 139277) (lf 1117004865827602456) (lf 139277) (lf 139277)) (node (lf 12819226795) (lf 8855355999663247949896) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 1103472079396962336) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 909828290536620064) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945346057) (lf 109961632350236) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819259543) (lf 1008922871206690900) (lf 12819259543) (lf 12819259543)) (node (lf 66526426882133) (lf 1130514568956166192) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277089) (lf 1071975470918910040) (lf 3277089) (lf 3277089))) (node (node (lf 123705863938193) (lf 11543429164) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557105825) (lf 1026943867457142880) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709958062240) (lf 7969669054559328321544) (lf 123709958062240) (lf 123709958062240)) (lf 9060401163)))) (node (node (node (node (lf 155659) (lf 1026906486007955484) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 8412553066105004310580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 15435907174) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497435301) (lf 792708308187611144) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 42334217805837) (lf 1080949679992307736) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 7822320309438543102010) (lf 1417261) (lf 1417261)) (node (lf 5973286921) (lf 1103469879568367636) (lf 5973286921) (lf 5973286921)) (node (lf 1080995317645164718) (lf 8191075026037589147668) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14161191059) (lf 1035951066443415576) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 9150593976835685220424) (lf 12953460909) (lf 12953460909)) (node (lf 7584096329) (lf 1130494776941264932) (lf 7584096329) (lf 7584096329)) (node (lf 2007229) (lf 828759099599880230) (lf 2007229) (lf 2007229))) (node (node (lf 18143888187405) (lf 123155772080156) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 8855464092651374805076) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297449857048) (lf 134702925938750) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3326257))) (node (node (node (lf 1597603) (lf 109960223178824) (lf 1597603) (lf 1597603)) (node (lf 15369412773) (lf 8265060178308352278580) (lf 15369412773) (lf 15369412773)) (node (lf 117111747322053) (lf 1103472077786349576) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805726941351) (lf 909801898499457032) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 918828892453732493) (lf 1008905279020367896) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130303739125901) (lf 125356808634426) (lf 130303739125901) (lf 130303739125901)) (node (lf 113813212455107) (lf 1103500665894404116) (lf 113813212455107) (lf 113813212455107)) (node (lf 974899) (lf 1071957876316946452) (lf 974899) (lf 974899))) (node (node (lf 83418980732527781374738436) (lf 16107044888) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1532083) (lf 136352864600136) (lf 1532083) (lf 1532083)) (node (lf 14698569923) (lf 138001058676774) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 1071957877793341482) (lf 3293449) (lf 3293449))) (node (node (lf 4228128799) (lf 8264952087519248678956) (lf 4228128799) (lf 4228128799)) (node (lf 12953559197) (lf 1026943867054456918) (lf 12953559197) (lf 12953559197)) (node (lf 14967070931) (lf 138002266128458) (lf 14967070931) (lf 14967070931)) (lf 3195211))) (node (node (node (lf 13221568645) (lf 116555346771979) (lf 13221568645) (lf 13221568645)) (node (lf 15503581351) (lf 1026919677798563892) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 1130514566271811592) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 8191020978444014092300) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1695889) (lf 109956934729752) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 123158187999296) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 138001058545686) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056371) (lf 8191102048734865047574) (lf 2056371) (lf 2056371))) (node (node (lf 10256524826167014998022) (lf 9150395794262824747036) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9002839869819446395028) (lf 8855464088253328293964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 1130512369530224682) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227925) (lf 972885284000301124) (lf 3227925) (lf 3227925))) (node (node (lf 35736342732825) (lf 9150503889449974857772) (lf 35736342732825) (lf 35736342732825)) (node (lf 1581121) (lf 16107044950) (lf 1581121) (lf 1581121)) (node (lf 123160269275294) (lf 6493920521460625080328) (lf 123160269275294) (lf 123160269275294)) (lf 3342687))) (node (node (node (lf 1630343) (lf 15301927012) (lf 1630343) (lf 1630343)) (node (lf 101166882259080) (lf 8486529193584326639668) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933166964805) (lf 1130494775330652172) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080994217999302828) (lf 882806691430170636) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3288604689) (lf 1026937269984591896) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 8043735289215570313288) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 1103478676466827296) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 891800694129475616) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233353) (lf 9150503880653881835548) (lf 48930482233353) (lf 48930482233353)) (node (lf 855785096216887446) (lf 1080980466318360660) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332287348761) (lf 138000521297968) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162407) (lf 891817186803892286) (lf 3162407) (lf 3162407))) (node (node (lf 1008894837821505680) (lf 1008900881645305900) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 869299194305052832) (lf 1080987063388291168) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7181475939) (lf 828750301493461000) (lf 7181475939) (lf 7181475939)) (lf 94567060045848)))) (node (node (node (node (lf 548883) (lf 900818890580885556) (lf 548883) (lf 548883)) (node (lf 10773132750418740527108) (lf 9150449850652492824628) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042054213) (lf 1117024657037197418) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 101164197412872) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017453136398098442) (lf 837764092583575576) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 9150503897146556252218) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 1130494775867523092) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856913457) (lf 828752501322055700) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1466515) (lf 1035953265466703896) (lf 1466515) (lf 1466515)) (node (lf 132504104607917) (lf 8855464086054305038408) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396716473472877395984) (lf 134702523777060) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 3187075) (lf 909828290939273254) (lf 3187075) (lf 3187075))) (node (node (lf 17594132365324) (lf 125354795368476) (lf 17594132365324) (lf 17594132365324)) (node (lf 12685107379) (lf 9150621005030519259220) (lf 12685107379) (lf 12685107379)) (node (lf 136904298930377) (lf 1103500669115629636) (lf 136904298930377) (lf 136904298930377)) (lf 3178821))) (node (node (node (lf 1409359877) (lf 109960223342664) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 112162266251316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 1130496974085505032) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720846502) (lf 5534689831825006821388) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 253969) (lf 1080962874132037656) (lf 253969) (lf 253969)) (node (lf 103915460010125) (lf 9150666026733141884986) (lf 103915460010125) (lf 103915460010125)) (node (lf 981897982156300482) (lf 137998642249748) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 64877763379250) (lf 7969903248337021779988) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 99516339626117) (lf 7822194192156302082076) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824083) (lf 9150539935839179931724) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 1130512369261789222) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244301) (lf 8781541985277836836906) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 98967589650476) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 1117015860944044118) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1103512765085892696) (lf 1826911) (lf 1826911)) (lf 3211601))) (node (node (node (lf 11074183301) (lf 125353386082390) (lf 11074183301) (lf 11074183301)) (node (lf 12416589991) (lf 1116991671688151092) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768226848774) (lf 1130525561388253192) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282196226605860044872) (lf 6272568601973985820684) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1433759) (lf 1080973869248479256) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 126456722931776) (lf 4228243495) (lf 4228243495)) (node (lf 129756131049612) (lf 1130512368188047382) (lf 129756131049612) (lf 129756131049612)) (node (lf 9224480056518695862450) (lf 7453367393773962166294) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256777031044682629126) (lf 837755299711893532) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416606375) (lf 9150621000632472748108) (lf 12416606375) (lf 12416606375)) (node (lf 48934106488855) (lf 138000118644778) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211543) (lf 972886383511928902) (lf 3211543) (lf 3211543))) (node (node (lf 87045020344130017658339344) (lf 8265096202707324796972) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4362469408) (lf 9150612001129799385178) (lf 4362469408) (lf 4362469408)) (node (lf 53332690018337) (lf 666607518621007880) (lf 53332690018337) (lf 53332690018337)) (lf 3244399))) (node (node (node (lf 9740205138888510980100) (lf 1117024657037197323) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 125356405981236) (lf 58827831877675) (lf 58827831877675)) (node (lf 7047028807) (lf 1130500272888872972) (lf 7047028807) (lf 7047028807)) (node (lf 62129856929839) (lf 101164465848332) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10805715085) (lf 1117009263874179096) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605713) (lf 116561655005256) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714443) (lf 1130507970812559392) (lf 16040714443) (lf 16040714443)) (node (lf 8121024600) (lf 828755800930730020) (lf 8121024600) (lf 8121024600))) (node (node (lf 12550643859) (lf 8486457122796149047324) (lf 12550643859) (lf 12550643859)) (node (lf 1107989974287171734) (lf 8486484175180238897236) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 53332287332425) (lf 134703463465030) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309863) (lf 891820485338775620) (lf 3309863) (lf 3309863))) (node (node (lf 1008911880453062800) (lf 1026915280154820652) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 4765294659) (lf 131956428636256) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 6272631650169745866760) (lf 15369789603) (lf 15369789603)) (lf 112159246352408)))) (node (node (node (node (lf 1204357) (lf 98965107064884) (lf 1204357) (lf 1204357)) (node (lf 12148056227) (lf 900818887292551220) (lf 12148056227) (lf 12148056227)) (node (lf 97926681115941660810297348) (lf 1103458883646619656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616103) (lf 7453367386077380771848) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552868493) (lf 1008900880973791256) (lf 112711552868493) (lf 112711552868493)) (node (lf 26391299260428) (lf 1008908577555529786) (lf 26391299260428) (lf 26391299260428)) (node (lf 110514207752328) (lf 134702523645972) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507192107185) (lf 828755799856988180) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46730922074131) (lf 126450951569432) (lf 46730922074131) (lf 46730922074131)) (node (lf 16174686353) (lf 8855473093253559795784) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 1103500666968145956) (lf 6107603027) (lf 6107603027)) (node (lf 3260675) (lf 1071957877524906022) (lf 3260675) (lf 3260675))) (node (node (lf 10537312397) (lf 1080949679992946716) (lf 10537312397) (lf 10537312397)) (node (lf 12550824107) (lf 14227947604) (lf 12550824107) (lf 12550824107)) (node (lf 136354006204616) (lf 1103503967784779846) (lf 136354006204616) (lf 136354006204616)) (lf 3342661))) (node (node (node (lf 2483134469) (lf 112159246434380) (lf 2483134469) (lf 2483134469)) (node (lf 1324114368157466630) (lf 8412670159695316156468) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 125907840311429) (lf 138001058430984) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 6272559594774731063308) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647179) (lf 1008908577555300376) (lf 647179) (lf 647179)) (node (lf 8707655931444491223180) (lf 9150503900445091135552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119860593516738) (lf 1130491477466808342) (lf 119860593516738) (lf 119860593516738)) (node (lf 2007251) (lf 7969714098252183502870) (lf 2007251) (lf 2007251))) (node (node (lf 810733704834072708) (lf 9150359765465805717532) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557179412) (lf 9150566957436944203852) (lf 3557179412) (lf 3557179412)) (node (lf 48384216432660) (lf 137999850209318) (lf 48384216432660) (lf 48384216432660)) (node (lf 3162383) (lf 1071957878195994672) (lf 3162383) (lf 3162383))) (node (node (lf 14966595743) (lf 8486367059599694495788) (lf 14966595743) (lf 14966595743)) (node (lf 12953575611) (lf 15301640278) (lf 12953575611) (lf 12953575611)) (node (lf 105784551419033653416149022) (lf 5460866824533992112136) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342673))) (node (node (node (lf 1105927) (lf 704519) (lf 1105927) (lf 1105927)) (node (lf 11879620745) (lf 981883681927544884) (lf 11879620745) (lf 11879620745)) (node (lf 127007486189767) (lf 1130534357481406472) (lf 127007486189767) (lf 127007486189767)) (node (lf 60480320782378) (lf 7453160222693544607756) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1187857) (lf 1008918473160097816) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 9150666030031676768320) (lf 11879702695) (lf 11879702695)) (node (lf 647243) (lf 134700241584150) (lf 647243) (lf 647243)) (node (lf 2007221) (lf 891795196571336726) (lf 2007221) (lf 2007221))) (node (node (lf 13745439023113) (lf 9150449837458353291292) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416508055) (lf 13691076684) (lf 12416508055) (lf 12416508055)) (node (lf 4353854988144777773078) (lf 1130507971886301232) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3326231) (lf 999910180299456586) (lf 3326231) (lf 3326231))) (node (node (lf 106113677910173) (lf 116559775957036) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691389089) (lf 14630600794) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025179297) (lf 6493929528659879837704) (lf 123710025179297) (lf 123710025179297)) (lf 3252619))) (node (node (node (lf 13490004101) (lf 774704900767711256) (lf 13490004101) (lf 13490004101)) (node (lf 102816082665643) (lf 1116991671688314932) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259986953) (lf 1103490769752735756) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503521126143666798638) (lf 6493929535256949604372) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 11879587985) (lf 126450683002904) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795126800) (lf 109958277021768) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1071978770998051014) (lf 1130514567882424352) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1121531563521802424) (lf 999900283352629284) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14698373279) (lf 116558702215196) (lf 14698373279) (lf 14698373279)) (node (lf 16711622837) (lf 8412724220483030745172) (lf 16711622837) (lf 16711622837)) (node (lf 48933972287513) (lf 134705074077790) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244331) (lf 8191327255104513048646) (lf 3244331) (lf 3244331))) (node (node (lf 2886000675) (lf 9150620983040286703660) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 126459138850916) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 738665112659066888) (lf 1876069) (lf 1876069)) (lf 126452897726488))))))
set_option maxRecDepth 524288 in
private def p37426 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a40b18d7380e6350e0638d27a0661c9a685c69905fd1dd61ac8d488e431a5c6ab4315a0461dd46938d4303f60194390828f0e161c243838315016e03040d5903b1a1641846b982bd05ce0f341e7906e93773f8c17e43158eea349c6a181fb00ca26ec18a87210e0e41ac6b982e1054a356404382d120e241d41e683dd04761dcc3ef90570e86037426e80c6a0eb1c844dd82a51ab20b440438065039636ec8169073818e1d0c38e8773208541c6390906b1ae6418468580e918be41c40e386cf0d86098c1ba507185c21c1c18783cca0d71dd4390870b0e121c1c17882bd20630b9c818504f859640f6032904f018d1dd64dd872105520ac46ac8d73010e0b243ba81ab0396071c0de8dbb19ca342c816806301de031c3a1871d0ee6408c8218d42a04340843b7477593761c841588d7320e2317c07580610eea342c1548d5905920c54383903d079a07b417581a31a8632ec82180370ede1c5c39380731b0e057c1ad8ce4a07b1dd481e503f8336416a3bac77520e2317a3bad06b05d6350c4dd8721056235cc1548d5903fe0b243ba903ea0e309846c3506f85fa3f8c11d506d8fc21dba835c1cd13761c84158870b0e0e0f34834c38107e526ee0e187211b620b8438389bb079940c6146802b20b136c638587090e0e0b0416282e720610c56390870b0e121c1c06580cd079a0c546d882c120cf0b14818c203051936c63908707019603341e683151ae60f3c067828f0e161c1404f80f701ea12ec68583f318be36c481d835900c202246a182cb206141960de87070e0a17442e380db03d20f32831c4f50ba11e863f087a0a0c306f438382e107c20f32390c7211b0d417e3b081d8a09f413c3a3505d8e0e0f3406e83cf09ba075c06390330ec1416e3838705030d415e36786c300d601b41ba4721a0a6356482b88151a161c846b9835b06b233946a1806303fe0b4412e82630476349c62f876f007203a40b18c898e2e1c9c03948158e0e06f41ef83cc8e43414c6ac88150522349c1498c8900a6415c38387051a16098462f8721031a02a406581868e43070c16480870e0e0f341ad8359079e33946a181630e4141660e190288e4303bc81d806503ae1d843b287670e2e1c74390873f0e561e2c063807b0a0a0c0a82bc0cd20a6356440a82e11ae60a4469382931912014c05482eb1a8607fc163835b19ca098462f87750336342a3bac06504761dbc38b872701d640ec3ba8163000a01ca3bac06502c6053c11d875b8eb61f643ba5055829e01cc828c75520431f84393474d8fc61d3240ac815204140f668583df1b0d4086810870720a635640e183cd05d640f436786c319ca0dd48288385141a3e6c4534815902a26ee1ee8d86902b0f3c8298d590e0e26ec5038279102a021c81e90311ae5414e3839044a0a341440819028a0a3018c38383cd058e0bac0ab8d430eba07fc827c23b209b1c8c3bb504b8bde196a824c777018e1c8c3a350478e0e1c1481c504585ce0a2281ed03b1a1606ac05d80b70e0e1c140c38199031a066c65d8c89007a024439a871b0f0e40ec68581ab018202dc383903d079a0f3c1f082fd1ae540ee0d587070e0a06b481d504383fe08ea81ec1ab0e0a036c81e90418ba236ea81fd02119c940f63838705036a40ee67290398222062a81bc2fd206b031c3c290338fc21cfa818c70501e60bf43c287170e7e031c26f84e11b5140be02880a8a05b1c1427684e91b5336a45aa8db0a0571b3435d84350a9140a638387050315409e27c85d0a04b15c44f3502386b2361a810c35b1b0d407e38382ef0d2203641e6501d8e12406e18e86a8a033194c37850178dba10bc2a450158822136a809c6e30c961bc2805c6df2015404617883d2a01f147429d500d8dd61bf636c83830df9402e193834ca013072c1e680db0b9d1bfe37586fea00f1b6437e500583aa1772801c207006140060ea83d49fff14842d446ff8db20e3437f46fb8db21bea7fec1e90bd13fee015802d0bf93fe636586bd1f4d3fde17382849feb0b941434ff38cd210ec26945278a3e149c7f8c41b00361e5c3f087149fdf007c01684449fdb080c15382849fd713e47e04fad880a3eb25aac4f3080a12fa5a5cb4b16aa19043268b5696ab2d843218b5496972d445a7864716953fa67ec84771c4d3f9e0038001059608f47f2c2ff1fc71dbc7f0c7e10f093f7e06580cf0b911e463f087909fbb0eb43894fdb819e03640f74fd9891a11d4715446180de11827ebc06901f6020a7eac7a71fa71f643ad4fd1874a0ca41a54fcf81aa00c2103c205040e1b5a7e6c06f09e611827e5c4f5097d3f2607d81bb03d93f1e35086a905c63f1627e80dc9f87043c2994fc1837e1722380c6e90e013efe26f85149f7b03ec0dd81ee9f7703ec034849b01051f263f087c89f7304240a041f7819203440f941f183ee032c0f847038b2e1c0a7dbc6d90e053ed63838ab49f6714443d08fb18fc21ed27d7c2e30d1d3eb627984b68b971b7c11786188b8f172c06c85c69f5708d411280309f530ed43894fa7875e1c4a7d2c4a70b4d3e8e10482849f4319b43894f9f8daa1b1c0e081c306e53e7625385aa9f371b947ccc5750de92ed608c8184970b3e645c2856717693e662b6857916dd3e5e295852d00613e5637a8f938d5e0cf27c8c5b90a42169a7c7c2f905313e36285850f168d) (ReplayFast.packedGroup 6 0x3436786c306ea019438d82f71a160c543ba82cf001a1c2436586c30e2e098435186370e4233646278daf0d2e187c490816319fe20541738d512122423a390c2110e0e1c145aa90a10e4228041138699156229e43bec32506791c863828b5521421dbc6098697156609dc6ab47178e360bdc6858775001a0c5438587090d961b0c35186370e2e3474691876f0d2e187c15e8d132122280238bc6cb0d761c2430982690e161c8438b876f057a1df434b86731aae0a44500477d94160a4414b8d4f18e6355c31280f500922fec0568603099e35323b7c7070e0a0b9c146802f097e036438ec38107991c5e0fd8065059e1c2c38490a51b5e1c7411e8a010d2e1dbc15e871705ce1e1485382ff01de33fa390c0690e0a2d546d7871d0d2e187c5058bfb1b62180c07a80491b2a125c041471d851e0a448298d508e37342c18a8775001a1c6c6708cc48e3700343ba82f70d860c5438286cb190e2d5431f871b0e121a8c38e471b801a1b0c3658705062a1dd417b87211a162b640318c8716aa18fc04382cf03fe410c3b8871b0efa09f438486a315ba42bc17c8da50c4a302a643c7090d961b0c69c86a30c6e42bc6d74ad98e0e321c56c8d5105ce40c60e183cc95b30c5438286cb0d862d5431f8ad91a0f036c25f802d20b12b663828b550e0e0f3406c81cb097e00bc1468ad91a51321e383870519b2331c173828d079a00bc570c0d9097d1c86685800d0e412b666a78d530c4a156c5e047218702420a38ec7051a7234fc5aa86971a6e187460542fb81de03ac61642f78eea003418a8ae1215a1c7432c872101de0bdc1ef8d0685ef1c84570871d03fe0c5432c806501121dd4167870920861dc438d877d04fa0bdc17d86a315b11c8618a871d0cb240c48568ae109d602243ba82cf001a1c840d581ad209e0a4c68383df0e121b2c36186a30c6e2b7417c8c0b0c3e40fc643504f83fe019413e877d0e361dc48214d078e121b2c36186a30c6e42bc683472183fe413a38ed031215a2b84032831509d602243ba82cf2152414c079872119da06b406387430e3a1dcc8588c3704c2355c689861f03f608f2858c065035a031c3a1871d0ee61cfc38b872702c601cc0038d570c3e08f2390c3150eea02242758ae1215a40c485480f30e42414c00687090d961b0c0de881507be03340f6903f033231cc64c82971a26098435186371aae30dc34b861f02be2482390d0530e4206b48588cec8e4301941678721206942c682981c32052042c64c905b031a0194167903f18e600f404887330e6a1c5c38d876f0f0e090417f8673140d42a681890ad15c2019418a84eb01121dd4167870b0e120a3c6d890a9057a09846ab8c370d2e03ac81a81ab035a40fc676503195c20c546858775001a1c1c8589031198d42c632c8ce0a0f31df483c82fe99c31c2436586c30d4618dc67090af8d2e187c60550ad801a342c84150ab80963f5a570c00d15c234ba687c03700e52b8618a800d0eea0edc6878ceb07be1c243518d3f0d2e0f545704d0f862a00343ba8d0b215234a432c8cc500c613ac04482cf0e1203bc0d686a31a7e1a5c81a82911a1e09846198163124d42a63839030a14f1b3c361881506e9429669c86251b35428e3f18734a06b40d417f50a18c4a187c6d2509f80a602a284ec0c70e861c743b98240a137021c03281ff1aba09f43b890998fc61df284bc1e907e542560328d5ca12703cc06350918e0e422c605508f9a72313c6ae80eb1fc9423639f87e10e65264602480a8927724ec4a4821513212ace3838ab2a0af1eac392c0c70e4a1d22391c76f0eee1c5c39187270f52415a844c743018d1e96063873f0e861c5c38e87270f4a415e82b8076a10f1f7c3d24d6f8eee1f343d44d6780ca019c69b4d5d83fe08f2685c1c7208d1dd66b38775210e342c61d80e92075342e00683150eea421c8448d5d1a56351c0ff8d0b05b2019438587090e0e1b2c36182610d4618dc6b782bd0c3e08f43b9871d0fae1a544fe867d211709dc55850879ace06f40788cf0a1071b3c36183749acf070c3ba800d1a560c548438d672105422638382e705120aa41e6838104cd421e38380871a8e40a4173908580560a32841cd0b05b2019406387430e3a1dcc03287070476410c0fc8d4720cb0b9c1464d679ace40ee81f8cf09acf06b48238cca8eeb00343ba83149a171c1427584ef18f3359c5aa8d648eeb34ac6d890531a8e07fc16c806504761dcc38e874318ee021407384e5018e06ac82381ab199606b40da905b19e241946b5400d862a1c1c175903b1b621dd400681ab079a0e046ae8c7905261c2435286991415003618a8775207636c482982eb0e0e342c0de8815079a0da46ae8c79079e13940064d0b85d61c2c383835907e60f341b481cb1aba0b540438c79052603946c08ccf09e2018c063873f0e2e1e14685400d810e0a4c072800ca1032d546d04775a07636c48298774a0ff1d640a7507d80e600140a7506ba0d6031a6bdc6591af541ee04882fd0e6a41e63f18786a0ef41c4063506fa0de031a83ac7df0eb141c63ac87df0e8541be3a28fd3029d41ae3a383010f1b1c8c3c6505780121152006c2cf0e0a0bf481b8785001a018c0338717198e335c3bd8b5504fa196466c503b85d61c2c38381c3079a0d6481f83f2a067068c81747558fc21d52811c0630072)) (q (ReplayFast.packedGroup 6 0x448682d818b004a042c89080dca24700dc0af8072a24303e407f81a8a23f1e84393508584721c1438390851a95447611c87050e0e3544842d0850315446e0d981b71aae337288cc0610112415c87651178ba2363283bc70520ed43d626e90f498f31c1463c4d659aca13ec69b51138d32444a87ec70921f944566b5855b1995444e3828be29a5734741688d2aa2231aa43444d0b9a160772256c3fb0959443e16890428f5f1f8c3d7510d85ba0372885c50d17c5442603080c70e7e1f843938077000e412218cc31901b9441e07f81eea20b0fa40f65071818e41c40a84d378e120bbc69b51038e0a12fa880c06d05be037287fc4850a21434e17690d2a1c7018487150fd85da34da87dc3d112b543e607f85e8a1ef0b3416b8d2aa1eb1c241748d36a1e713f42e850e7a1ce12fa6c8c3151b2143c601a8094a1df018482150ed89be01841fd847908a943ae07580e118ed43a63da8512a1cf00a406e507385a241ca872c0f90d51438e30d9048954b1c1c55247498e92031a870ccd121c136a63828da8a1c3352c16a8d90a1bf031c39f87e10e4e01da86ec15f02a1436e030816302a112b632c84ac99a30b4c66850d18bb23ec2858c72b0f712a962ad8aa48f4b01843d250af82c642c2840c73f018d41fe86b82cd1a9541de8408daaa093412411e4ccf80c2333a6d0c2d720a9353e395878899eb03a403dc06100f5333e01c807298d3058c07482cb20a908e636786c31aae070c1bc8239037207148598da110aa138c6344855810e02246768c0b0ab617942ec885498d336848598239037207140e181ab00c231a46a58ced01d2058c67a80c70e86333c3ef800520fd33d68598ced01b2035c16d8d590d2218c42f28d4f0bb2156c5dc4ccf847206e48598ced02c603a46444c69847206e40e18d5703560184382870701da41dc857816319ea33dc6348c9105a600d408580c703121cfc0c687e10e6602441498ccea0ef03b411c81c30356018486880051a9a053c1699076a1b301846b950d785a60b246af50d19b4208e41c881b9038a070c0d580d901ae018438380ed1912031c16982d504f233dc6c886910c6217946c485d90ab62a7a644c061191131a66348d3f192136868598239037207140e181ab00c236346818d5301d2021c1698da1018e1cfc3a187e10fbe1d843ac90d107a2360412b8d6a9b43071438290d71b562d542708da0a1af036406b84e709d636846dd90d38c621a42637c035006e31bc69f8c9699e3018401d848b00e91c86382872099a30b6c6ac4ccf84ae33c23c9c3d1060508e66ab81c519ba434c0e18cd1047233148598cc705a606e465f80e90356018404380c70e8a1f643c983bd07a2333c12b8ccaa1ab176428b505580c241f43e68777047600540039054a0fb0184397875d20f940b6278902c8473355c0e186cf0d8608e41bc50d183560184382870702c6053c0eb810321a13226644873ea1a71c1427484ed19b22d5466b50d1831a06223c0c7cd0f01433e08490caa19b0b8c34850cb80d607240ad479b8fbe1e6a864c20305811eae3ca87aaa11b423406350c78e82031a7d8c0c70a2e3ec439f50c585c61a82861c4271f5542be0af90aea1832ac40eb50bd80c2038485e50bf82be328285ec09100ea42ee3958736a17314842dc85a8a16f1c1c0e190b585c20f3213dc08704f542ce38390a4a163018407481ad03ae053c685d0750ec9323638587050e0e061c814810b0352022c6ab8d0b191a42be0b48cbea15b1efc3ca873ca1531e043e6873aa13f03e4158909e8e4b1c943df50a584120b9414650a1a14204840938978a14323cc095888ca12311e4693c0c71a4e01d2847c51f0b0214ea3a3c747018d420e6ab8cd0a09f355c6675047864a0cfa7f0c7091a6d1dee3bd8fe105f940ce19283929f6b3e6c5e5439187223ed280fc25106e1407636786c31aae0dcc6ab86cf0d86095c1bc4d958e0e0a2c144802b01ae40a21c8c3911aae0edc6ca4daf84a60de26d2cd570d9e1b0c1b94d958d761b3c36586c30e120dcc1bc838504a6092c60d8613181e1b8c60286430de50e4638586bb0d9e1b0c1c8832515020df41a68d071aae0dca6b3cd1307e5355e0e090469a7f1c143838d3e9a9b1c143838035006e31ec6528d3f8216067c0c44d0f85de0b8417b471d8386411c36786c30e0e0bc417b82ef0e3a0f3468783749a2703dc8194d0b82c6057c648903f18c533fe8298cff1a160bc417b82ef0d9e1b0c384870706ea071c1e683cf1a2613ec69bc6a90d19344e68e80f31a25348e36586c30c761a4268ec2c9059634a2689cd6705fa1e243ef87731a26410c6974d139ace34a46a782410c42355a685c2f105ee0bbc6858d0f849640743444d0b8496407a390c4ed09d21c824c8c0f51321341e085905899ff33ac17781c30e3b1c1c38e4ceb85e20bda670ccff035a3362643c1ab19da06b48238cc698271f843bd4c0b8e0a35445aa8d4e95b31f7c3b94ab381d603946104ab18eca1cae3ef872a94171c146278b5518951dd60328d0e8edf058c0eb47219a722d5469b471b80c6031c83881568e2f1c1439042f7801a0c5438286cb0d861dd468582f70e2e34e466280f316aa18fc69b90830ede34a438d8ceb1a0e2052390c55b0ba234ea38dc08709de018c1678709035a1a8c69f86970c3a424481a47179a16) (q (ReplayFast.packedGroup 6 0xf446448c25020a057406381c518ae13a483740c7801a355c614806301121c1482d818d03ae1d9c3ec8745018e137427485d118ad32260068c3718761c2c3848d3f18420b0414989c2990f04140ae814e98f700b42254c3f801a30fa63cc10b006131de0318065198931ce0dd80dc98df00bc2254c0b85d21a42552c4f90c7d230e14b80e5206d22fe2ec81da917b180c5fd423d80ca08f244bc70b0e121c1c8338288847313ec36586c30e121aa411c477387a240da3acc745018d1d0e26f90928e7f019484e47218a423e9238ed08d01291c5e18580dc84e70c3406e42398c761a22006c70704721c5c39082eb079a0f3c006827320c21cfc27a911884e7003439087590e2d003638b871d0e421c5c3a1800d04720bac036905b0e0e0f34385835907e6079406e84fd06d209cc66581b51ad51d0e38b872104721c1c1758369079a0f3c859906122321dcc39f84fd06291c8639087170e860bda3a8c7d90ea11dce1398391190e196467047438e2e08e46ab87050e0e0bbc1e690a7079e43cc39fc7050e0e08e40c5810320b606346ab82730e7e42bc0da8d028e7f32fc0d88cdc84e71c5c13980ed0e7e1d0c3accc9700191d0e38b827301da1cfc11c870705d60da41e683cf21661c14830905b03162a9488c818d020613dc67682d5062909ce07687170ee608e438382eb06d20d641e690b30e161d0c82d8d07031a1d6400683f3207e225c38e80bd0e2e0e4464e8d4718ee359401b815f04e611e485e489799960b2466347598e0a1c1c11c818b0206416c0c687171a0e0f341e783910e16418488c8c8d19da06a416a827904e60c5444b84fd014e0c5c2f288bd1186143445f47438e2e1dcc11c870705d60d641e6806d00c21c2c382905b0316341c0818aa507e6079406e84dd0e86031c043808922391d0e38b835900c21d0c3ef8759181642fc0a74c0b8e2e0d648274aa58e0a1c1c11c818b0206416c0c687171a0e0bac1b483cd079e42cc036806120c244646468ced019e1374043905d018e324401b8c888ee71c5c36786c30e7e355c3b98855a16e0f741ba473f8e2e08e438286cf0d861c1c39f82c7079a0f3c6ab905b0316429c1ba818d0056040c1ee828d1a5633b239fc7210e2e0bdc39f84dd0e2e1c8469b473f8e2e343c38287070472062c081802b20b606346ab871700c20f34853828d079e32346768087018e1cfc3a187e10fbe1d843ac81d7029e32fa390c71704721b3c361870705c20f341ee8d5706e91c5e11c80610e0a1c1c80e87171abe420c0c58773005600b43908d8b16aa12fc25e8d8901b6137427b84f50982421414690e11b22363404381b51956031a390c71721061c1438382390316042c652815f203a1dcc6a6839101121c8469990b31a9641fc32c8d9110aa43640da8d8d09fa43f242ac4dd09ce434c6c4472181121c5c84187050e0e08e40c5810b194a057c82d818d203a1dcc6a687750e521f8c39a8721035a33dc81f8c7b098a024a390d01d0e2e357c84187050e0e08e40c5810b194a057c3b987750e4e1f8439f82cb0112018406384dd09d2445a38bd01d04721c1438b9125216641fc64b87210e0a129411c80610e121c1c42a8da918f2302c075818b010e00b425f84bd09ba13d426080c70d4a41dc39f869922261f845e787b50b72145242ac705047201843838d5720b6062c3b9802d021612fc25e84dd09ea13045528c6f1956031c0438085198e354c639903f10a932ae39f87e10f6a11e464cc6990a2531be0308d5919ca31bc65d4aa5831a0e446b58ccb222a32746a38aa5006e057c043847904ee42f44f380a718ed325e27b90fc8e43418c88d471787221c5c89290b31aae44a438b912521661c1438382390316042c80e87731aae3344030872119b232b46a8803702be021c64480c709ba40b42e88daa8e431c5c89290b30e0a1c1c11c818b021640743b98d5719a201840448721018e137427484eb20811c861c890b30e42018439f87e10e4e325c32c91231931325e39f87e10e4e01848918cba98df021c01b815f21211dde1e881d68e43449c6724717a03a349c87e8d271b36349c11c87050ba240746938d5704721dcc38287070316042c7f082e921ee018438b8d2918de331464b8d3b010e057c3908d728e2f407469387171aae08e43b987050e0e062c012810b1fc20ba401690f71a4632ac23490d703fe021c030861b21c63574274877719ba32cc3e6815f20f932ae66b903b1955348e64c903b198d1c5e693901d21fa349c6ab8d9b203a1dcc38287070472062c08590f71a460ba438b8d3921af3364656903b82be41526cdc2390e0a174488d4773847203a4075903b21d51c5e273808921ee1c1438382390316042c0818d5700c2031c39f87430fc21f7c39387590ee6366c8778cc5192e1c5c86e4d9b8e0a1c1c11c818b0216355c64c8cc7224234a2691c44f1a45349e80e823900c21c1438380db09ba13f427d80ed2236355c0c5802b02160a3483f8d271b36335c6558089006e057c6b94d27a03a1c1c06d87050472062c015828d20fe042c6ab84fd2236444430d8d26a0ff435c83f8d46a2231c24888512182be1dd288cc70b0e0a1c1c8904ced998e42bc6764d2788f203b426e80db00c2446488e8cd9195a021c01b815f1a4d44a60d98ce519b2449e32c8cc6a24b1b3c3618d5706f1) (ReplayFast.packedGroup 6 0x193437951658ace14ea8b1c1e907d945862c386f4a2bf0c8c19f515d8bee00c28adc7110d41456618e83f2a2af14ec8aac6ad0de9454e09c854ea2a317dc2fa8030a02b405429c43198a5216d2184c3090631453e1d38712a29b1b9437a514b83ce078406e514981fe07b28a3c5610de9451609d8350a28704ac0ca51418ace1bd289fc22f069544f61db83d4a277080c1435139870e32ea89bc6e10de944d618783eaa267074c0c951318bde1982897c51f0b5544b603287a9210e41348448011047944ae04484eb0fa944a607b80dca24f0ff424a8460a24b01540555123897612fc1ff84daa243428c3d1511f87f611fc88ec4552233447c03b511789f206e487b85af03ce172288ac03d00c6038c88a87e30eaa1cca88ac18f0121444e01d80eb091601da888c0e5098e010404a510fa23e01d2882c049015543fe0e08111030543de2d78bb4a07f024481f81d8a1e7045c1948182a1e31b5c10380310bea08da877c1b3029d43ae08581b90332060a874c0e70082132404a50e38306061c08c85b49a670a440fe8d32a1c31b7438950dd8d721c4a86dc1c702b5436601c8076a1af00b4086810f08d24356313862d0dad3b862fe86d69d6f1a7c1904e839d06057c0b68ee09d073a0c0b38eb6a1a7199419044098812101c36b50c187660d2a85fd021047942f61f38712a14f0694389509d8566069c4c8509b9f8e178283cc0ff20f1424e193834aa1231264041508d8e4e421627187d4a10701ac0e380dc87c70f8c3895081806a1214264807520ff42ec049507b8e621efc28b50798376441281ec2d103fe021c81e4c7380d631ca83bc0d703d9419e16a9088a0bf1994389505d837a07b21e1c3c301b9416e0e58fc4a09f176c288504987ee114a821c61b08c541060ec8093207f428c3b1503b847a006422a502d89f211a2811c2cb0c3e1a5c33e4fc585de3f1280ec4f908cd3fe603d90b10a213f960e38ce09fc3123c2ed807b1fb32ac40ec4fd187fa3f3627c84609f7713240494ed98cd2135a6d5c5db03b136a61fe84609b4b0ff42224d9b805e111a6c8c00908a5363636c87129b170b2c30f86971fca08f26c4c55b02ad35be3ea905e9ad71f548744d65805608da6afc131043e00c26aec537025d35661fe84688573186c23442b785720ada6a9c207046d354639580769a9b13ec1fe84629a971c9c6a3d06d047534fe3108cd7212934ee1fb84549a730bbc15fc4fb01b90aee15f8711057534de21784d29a670b2483c827c9a571ed42884d298056044c1a682369a4f10c43348ff90c21348e83a814e9a071cac03d4cf78e5601ca676c3fd08911dfe20184010dad085e10b876d0efd33961658cd181ca00fc14b8cd099c304240ad4cdd8efe2b646624cd988d616821bbcad904750dbe1b786c906ed335e6b784548e8301943a0477b85921dea668c08520f5230e04288c28e3b021438e452780ca4122292c5250a4d1c8e0338722999706b48114cc781da43fa643c4e321a91e4e1668792895b02242564c69810a42f23f1c1ad190d08e606d82388fc306b486d47df835a31a23eec08521e11f6e168909a8fb3123c7ec47038db21c0a03bc06100ed01ce030807280f3018403c407580c201d211dc0650475025604280948133021404c427d810e09f222ac06708a90246042809089570224255445380ce114a22cc06708b1115e0338456847f019411f424180ca09020abc06302ad0546031815082a7018c0a9415580c605520a7c063029d12a604484a8812702140494097810a025a3e1c7df0f851db63ef876c8e9f1f7c3a747d58fc2420238ac7e10e291f4e3f087d48f5b1f843d647958f2a1f723e8c7950fa51f3e3ca87ce8f8f1e543e347bf8f2a1efa3cfc7950f3d1f363e687da8f8b1f343e847998fb21f123b3c7d90ecd1c663f187188ed71f8c3cc471f8fc61daa00dc71f00351c6638c801a8e2b1c5400d4ca581d201846524cc580ca443a505c5df1fd51c0636c87008c271b6c309434f8dbe0d3a1a8c6df06a1152e36e854a8b6b1c142da446380de118a041c0690105056e035815a8c231b6c30846198db6186230ac6db0c29185e36d86168aa31b742a8454d8dba15322a4c6dd0a91153e36e854e869b1b7c1a643538dbe0d4a1a5c6df06950e8638383a088cb01bc232446780de119a3a2c4a50e8900360068a0a997f1ba437d4cbb8dbe3f42659c4051f9932b60278fba98bf003462f4c57801a315a629c00d18a5313e0068c4e989700346254c47801a311a61dc00d187530de0068c36986700346194c2d801a30b2614c00d185130860068c20988700346214c5b801a316a3bdc77b04f932ae0b781d8994b4304039477581d61dd264ec7130cd20e1c11b42b7856e1c4a64bc2cd01de0f4417e4c918cda134a646c6211db132260df85df03dd11a60378468984b06fc2e84ab38bbe26ee0df85ce90ab3f6c2e747b3836641523a2c0c70d9e1b0c6ab88548e871e543d94741a08609dc4dd40c79b4a4074063800d189e096c89240c79aae1b3c36180c70e6b096c1bc40c79aae003438586cf0d86310c61d8735059a0fbc06390b306f11cd604481b920b606640c6903f1aae003461d8c291566308461282cd00c606cc01e874501221cd43f187410e851d16006828f0526365461b40c78112355c0068c3b05f630a461680630366)))) (q (q (ReplayFast.packedGroup 6 0xa400e87f7088a104c70e52cf8da2153a966c43b258b463c2a7529d88224b2a3fec06900de11ac3fe929d1c4d374e9628dd3259701bc03492cb1c3a120c71552cb80d211b423b8e22906b11ac41a502981a2009481452c982c63f6403952c5890a4b12963c29701294b1623c8dd300de4aaa960c66324613dde0378f76a55f16fc3e7875ea5471bb49384dd3a5264a9c2358029004a00746e98547255e11240a283470c261b2c9514dd39ba601a423c84771bad1c9639285149ba701bc03492c11ba54b0e0fd823aa58301bc0348c4b254e11ac9515293a58211e494945c38ebe1f3c2e152c180d201bc9568e12a57f03ac16587d520e21c9c0028072a57b01bc0348c4b0e25205606a80d30052440c40a80c6a54f01bc03487d9254e11e495b52a780de01a495352bb83fe149a95cc215068542561689094a56f01bc75a52b5874e060a959c71f0f0d4ac6014801d0dba1b6c22452a38a8e4a8c957c547255120f6012801d0dbe1b740a247458e8a313a41ac835107a105442452ad89223d62955c4911eed4aa6014801d089219a422252a79fd238c27c0c6af067d3ad624784911f01374e6e984911d694a962f98612a547009400e81450282201636f88048c7b06b482a46398c7a1b1431c52a181a203240fa4cd9a54212442478cd908d60e1403785a11f014a861c292a10b0615ac42e52a180de33640348e2708d64a7294fc66d014e136a94ec3850b4133661c28cd8a53700a400e86650cc6111a66cc06908ee11e423a8cd91c614a5606a802925294a661fd84a8a52f085430552958cca12e2949c06f00d2384c23b8e16a23b0064003911ca52301bc03580691bd611dc6f1528f80de01a46fa84771be14a363318610a51700ec03a9289883a4a1e3b58728a50b17b43025283a242024a719c47908ee38ca940c66b0e2549ce375837f24e5214e6a782fe8ffb1ff494088530b0a20ba940c56f0ae620ca3fec7fd0fea15ac3fd527f8ed6106a93ece1502ca378293dc15d1bc149e693c816302d23a0293cce8b02be3af23adc23d0eb6055a8c9c0d1019207d41d781ee870b0e148c9519f876a467a93bc3a50e2520161d987128fdb20143f652758ffe1fd422887faa4e701b4035832706e949c6037806d24df17cc31d519b8dce466a936c72d0f4e11e4229800900e949ae16585268e471c8c11e52698da21b5410752678382056a932c3f708de114a931c1fb24c30b6411e525f8a2235466a887b8a4bb012407a8082a4b7137c26184a908361e6c3d8525989f6118a92bc0d9019e07d292ac0cf019a1a42929c4cf24a30ffc25b45af8b5e062a927c3a90e25493603181b50e8d492e07b819b0151492620686d6a48f16c47d651a385be0a94104828692eb13dc20684b89113056c1bc48198746468a3f8c7f11032222409389749033048409588ee8fe322c44a38123147d1fb63f687f902561fc2402c819100a049c40548198246048440c524580d60372921c08f032d490638383a30e2548fe37186f0a47b165480b523b882e48e62f78604a46f181c91ac6ab0de548ce18a82ef0d1148c62f98610a307184c308805b230548be33985f10cb548b61da866d014e0b02915c427087200c263dc01f18f548a602a80b0a44f3c3478b86591e3d489611382baa17f42fc03b52238b061bd2910cf2d1cee0a4c79e521f82464822733c2971ccd397626284c31cb9487616887d4a4371ba480352198832181290bc6630e2548562bc86f4a42716442a452118bde181a907c57922ad4836253865aa41715ec8fe52098a3a15a429d52078bde09dc902c4a70cc1480e28f857b024e14ea900c5b70b5147fe01a911f89ce447a8b7c6df22dd42ee01a807521761f728cbc3ad232d47f628f853a99e333c48fdd051029d47e602a80aca3ef082c10686d6a3eb021c1648746a3e7022427487d4a3e30b5c0db9088a3df03e415280aca3db070c1ce8182a3d703fc8f4c1bd01b9479e2668712a3cb03fc8f1c1bf01b9478627d8466a3bf0b7415091dd84060a128edc3e907be3d028ecc04d01052c7e328864d163d2c5e323864b0c862c5a8ebc64d0c1521062f78608906b20d44158417108120d620c84131069475626284c31c8d474e17c83d2a21f443c22951d19c9a059c71b511989c211e488c8456a39f1a64699c6591a65473601a84c501251e0e3ca8782a397015c0a251c9a162144a8e3ccf70e6d471685d80909abb01146ae467f8cb219fa8e1c2e701b947060758072a37f045c0c5507180c641c28dec29303fe09ea8ddc05b006146e60fe829504f546de2fc91b58dda1b5a8d9c0cf019a1a328d8c09f058146be16481fd052209f28d6c4ef0c3a11528c4c4f3231146ae19383b3069946a61ce8ff6a34f0ad48d2c0f90159468e1df91a1865e0e828cfc0a70351467628e85630a75466e2f686b6a33317b43035197861e0fca8cac2270695464e37590068293042c0c141438292007c0a151918dd61bea8c7c6d10c2146362949016a31714a42a45189880a118a8c3c38b1f6d113633186a88887110c011844ca30b1b2c389518387fe11128c0c6c50c2545fe294854aa2fb14a42a7517b8876153a8bcc31d0d4545de1d5822f06a545d607f85e1037e3f1a8b9c6d10c26184402d8401088945c61108030a2df0eac389516d864e0d3a8b5c43b0c2d45a62b085e0a2cf) (ReplayFast.packedGroup 6 0x1f9639b876d0431069623c81a48037069423c801a87c7066c055401b80364b2a1bbc51f0a71017e28d8538803711ac0d28dd3005200741bb815d0036111c9519274803711ac6e9837702ba1ff43f280f1035a069423b847925624a4c036806909821f9c6e68e05099e1344717805f1c1e006c021825d1bfd017e0ae82cb1001006e0d283fb00d211e423b806d1c0a374c0ae8c5b0fca0414949805f1c1e0f8c12e87f31bfe07ec00d8fd321de0f4a3f3c03d20810dde0d2847708f211ac94983770fce4a3c95880c900d200a400e88152326200c22387130cd602b46e64803902a4ac4034871309a237323f3c377034a11dc23c846b25624a4c0348859102a216c6e687e709a207a4401485ba52611ac0d2847708f24ac40348029003a111c6e68815019200743f380ad03d219ac40148578ee208ea41fc77104790dde0d28479254e374c0829293007a215c1bb928f0bbe216c23b847900d238bc71984c50ab620fa42dc5df01ce022c042847709c211e4069806d00d2017c01384d70cda0a1c7028e2f1c1638cc1fd82d10a0a06d4863437788d64ac4014801d004e216440a92a123260fa4389885b088e13043368c9d01ce11dc23c806d00d2381470783771bfd216e073847708f201b4034860f1c0a38bc7078dff098a0dda42cc479251d215e0d2929308f211ac95880d500524a3c42b84b886ef07ec1658377258d215e01480d522060344064901923cd200607881ad09c2041402f906e8fdf16c40c24395872a3fb23c0c27b0f0247d237cc1b50ab605420d2c1a500de4ab437c92b703491dd68bf84448df3374c0d287750df10dde1bb87368fcf0344064801d03da02a405584d11fb91ece0da814e8eeb1fbc3f3815f0fca1ecc1ef92a10bbe12440af806f00da017c7908f431f060b2c0768775036a42323d9c7e700de01b42488f211e863dbc16580ed0f651f9e037806b0fcd1fe617c83d68fdf1fe440087ee8ff30fa4235806f0ff220d624292aa8ff3034c0648029003a4a6c190866d0cd6111a3f7c7f907d201bc0348c4b01a60344064802703da1c4c1d483b5050a0974248806f00d63b7c7848f351cf6057c14a87ee8ff30fa4037806918961fe441a8801100520d606980c9056a434a401c0d10192429c0f6480188d601bc9588da30fff122c6c947f988d60324037801d0156469c05683b5257a1b7436d92b1106a364a37cc1a50df201bc2488eee8fcf124476f46f98ffa069424887e71ba603a401b86f90ff11ff62e98cd88ff301bc0358ede8fef06b465247e7834a01bc03584911dbe0694248806f00da3c846e9818d034a12440c7806f1cf603440128185034a374c064801d015602a43fb909f054a1244242806f0ffa1ffc26787f91e123cd404487e68fff12442428f768ffb01bc27184df0ff2133c2d88f748ff301bc7be47f7835a05a4074905500de009416582d705a23d048f68f248fcf0b4466546f9835a4b222aec1ad01d24b221f2ccf70ec9069603780691ba6384c0d283e51be21ff42e9806900de01ac6f181ad020a05740a890750eca312462580c9003a03c40ec92b5031a063c6e480ab1f4202a2281c18f0a05141604381ff0e31140e071809287cb01bc03483e51c4e01ac6f181050df24a84034806f00d6378c1ef8e1b036601b470183e91c1a0b2c2ae80f30a061c6c042819b1b91140e8c9806900de3124625850309be1414712886b252a1c4a37cc06900de01ac6f1810507ca389c23585df1c5206d437c87e710ba4b2c3fb8e0d1c561944325865310ae216442d825d0be64a6c30947f780d201bc0358de3036a138c0368e03059603cc38d455d80da01bc0348e0300d6378c06880c9191207b471483e9036a383416580f309c61f9c38d43e580d201bc0358de302c21fea0d2c06900de06943ec8e26834b01a403787fd1ba601ac6f18e131892312c2358029003a15740ae814d1be2177c71484e3034a1c4c1f2866d0cd6111c96543e589c601b403780691c06034c06483e50fee0b2c16b82d91c1a476c75b8e2c8fef1fe4036806f00d2380c069805f004e422456c8cc50fed1fe6069806f00d2009c04387f7850e38221f2c0d3019201bc034801d01ce03cc6e48e0d015a19941f48320834b01b403780691c06034c06880c900be009c1f281ed034a0ea41da8dc9050a021407390731c111be6034806f0bbe38a4271806d1c063124625846b01a60344064805f00520074013859325964aa4222871309820f940f6818d034a0ea41da8dc9050a021401e80e70126382490e87328abb1584034806f0ffa174c0368e0300d6378c709846b01a60344064805f0052007401387e50fee177c71481b50aba138c40086f90b2638ac96587f925a2112426083e524e207b43ff81a507520ed43248dc9050a039c70482d10e49200603780691c26312462580d10192200c400871320330f940ce81ec900311ac0378069253a387480c929b10011fde2b0806900de1ff42e98dd31be203c495a92d10b26374c034806f0ffa174c6f880f1256a3124625846b0e264b4c3fb850b10024a6c94a8e1d09863892969c8030dca199480c8800a5a301a40378c49189611ac96592a90e254ad6034806f00d6378c0d6805f256a07643b290750fc54ad60378069031e372406880c9004a00740c692b5015141060c790408ff31fe4235806f00d2)) (q (ReplayFast.packedGroup 6 0x4aae1018612a3db47b494992a98ace4532949d13118114a3e5e59165183547b68988bbe95ff15dc2b18afe846708cc30b41f3854e07ca8c0c53f0a7204ac28e898290df10c424f481f8d660cfa153c81f10de129413892930e0a1c4c15385b3096609c42528a13226247b48c0827114262a8c25291f7051a034c0188117251e1b5a953c9a502562e82949c6db142644c48f6d033155d284e8198ab490df12c4259870504e212941d3871310de0a040c083a7252521be36d886f10e5207e40f884923da4a8a1c9c6610d660e4c50952a38bca06e40f64c83909217940dc818300560094146910d19054a760dc80dca3db1c147ee86c10962207c42491ed0d7243fc8528378903f12c4259870504e212941d3818105021c4c40f929384fe00c404f85e509b603fc949481f8db62074898881ea53710fc26d529380b60b12555c211068526268988bea8ee744c43308b7f13121acc94941f383e61dcc536827120662aaa949c12b067d2a9e8198aa6a51f17ac330527582560d0a40bc01b102d49b637186f4a4cf08ac30c4eb9a2622e4a437d13110dd21762bc856310b9256611582c4905b006c41647ed8fda2562658c1d3032107ce3b98849154607ca641c2e90d452a8e010801f051a035c0c14849819a032c146802b030507ce3b984b109661c140f986db0e260a9c42441478216051a544c5770af2158c5814849a3da46044244a658aee158c46748498db643fc2d9870519050ab62cd86fa83e712c415684db0ee61c141388849075a0a8c53281f3153920462b688ea83e712c425981f314ca16cc382827123262044387841104e204ac5448cb102162a8a658c12b082209c40a38aa39546158429f4aa392b215e42b190331545320e8fb828d01a60b94018811706f12a2694784490dd647dc14680d305ca00c408b86d70bfa18e424a86fa94cb09c42528a0f150107ce0dc81f292a70c4c35448498e26254c16e884892a71ae436091ed21fe0a341048378909347b438986c121fe0b14101926c8ee70ab425884b30e0a0e9c0c0839f073a0a04389877304fe00c426d805b06220b12407cc830bb2319a3b9c6b900d601b41bc42ad896212cc04582a5099e0ab4052809f101e1c1413884a5051e1c4c36d880d04fe206c3b9903315311dce406827110921dcc095903312a51dce8f68a6501ae0b1c17482e5029207cc65c8c951962328c64d8c8f09e201940db80f30ee529968f6828d01ba00ac10481ab0372051c64a8c8f1962328c64d806505ae03c42718772909347b493a481b94ca44c4534427f84fe05fc06e480d903620348a18846901f0ab415282a90116203c424861904e21294544884c953b40cc54e4a89a3da09c475c8811206644cc54451ed85ce47b40e1802501b93ae613883ef039a064c408484d947e44c4521484984e212940c082810062213489886191091203e1548619101d256674685d91d71203e045880f24cd255e29d89558d6a0cfa408d03312b1203e13884a5101e450c819895722622552407c271094a09fc0bf80dd1022450c898880ea5230b3407990349023450c408528f85d21a3293ad25f07dd499e156870524ce00ac0128181022205f408b91c324db0a34172926c941f198435985ef0726283a936c7130d720de2933c2ad0e261ae436091ed104a00c4104828121fe0de2930c5770af2289a92fc1b903dd496e076925ea07f038c81f4d5f845a357a7f0c0ed1fc134a60848d288ef7021c3bd521d8c861fca3f3c0e30fcd47d6076926ca3e30fe492d51eb80ca47c2655c0e9195544660769118a1af13ec86b51db807e4b1a282c0650a092c7e3218b1e9f77039c7dd51c185c247aa8c9c6650d5142060739080990f03c4643479381de1e4a256c4e7095931a601a8c689997137c6655177838a173288ec1c50fdd205607c88148a0700f428151058376056a87bc11124cd434e3209198a11b0e1c8bb47e380c61f8a3eec0e10fb93b7e1948ede8b5f07142d7439585ce0e52839c1c521ed3e8e1728fa2a083199c3329041019e02bc056817b004612f2820c6670cca12ec25c817b004602c280cc053046d3fd625d84b90a520ffc2a74fed84c61a9a7f4c02100460a1c06d84b89f8b18943914fb18d6216aa7d0cfa1015a02c4067817b09753e86011805122fa12f27c1c0cd019e0a1c01784b89efb13f417480dc9eef16c425d4f7589f2449a7b7c41909953d0e08d83429e8316442f04f3583d21792792c32f06e13c8609392089e131ba437e4eef8b2a152436386fa9dbf0e941d04eb7a23a08fa75ac6d30c7539ee0b18da09c6703ac3914e2f8daa0dd2716d05100e938a627b8e2785d21a2a391d11d0e45389620c88409c373e544a84e0f8dce1b9460a4e0d8c9e19243298bfc9c1711e441a4e09964619cc5944e059c063fa23ecce030fb238c2701c4791d692c865cb841916ad2c5e320864f0c9a2c82589cb19162e2c4a2d7c1190b5d37fe03480f51f8937c60fd82d70475374e07a91049b9b012c7dc4dc9838a052267bc6d70efe33662fd803099970fe426184a8994b08247fa4c9d808e120c301841c8b9b13d42d885cc8d1300dc8e046878d0e036c344486b9d42374412f8e9690b70b3407988598d363ec240ac2a51007015405448018ad215bc2ba8b868ffb3f740f647f38dc61bca0d2c62524c1006e00d81a52521) (q (ReplayFast.packedGroup 6 0x27dc20c853f0ace278a990c4a50cbe26ca10bc65f042d4c1e952863904a21a9a426c2112549085e10b8953109a04ac96c9305811e450a426c4a510994bb69078beaa5b34ae45a952aba2d21bd2426c95513f5085e10b865fa6022132046c08d2261085e4a9838f094a197c53b8a37011b106482582d509963894047808d03fa085c8dc528f894a25564aa904a8cbf44c432f8a31136219c4047829b05e21a9291fc2f10d5147b627b80dca3631bb4792429d811e0a724d9c9b314e228cc20c8eb9811e132a55ac05301552a76321923e9313084430c49818256206a4aac6710d4121a637a86ad0dee3e5429c8603132d21763728ac8909f10342fe484d8972212e27b86a0908f084419e482984de374c16248218ace260240dc9550a79204e2b09190901f300c5dd92ad1325203628e880b883214e2403c707065e46da3f6c40509e612e23f5c49d009e12823f4c4f70d210e4e11582bc83ef0e9c0f9839303ed1dce5658f9115910e4e197830987960e820fbc1f7030a00b496f84be84ff0c243b98223057907de0f983a702fe060425884b3054e1fac0fb827f108e0e4a13fc3a704fe20a4405880f0fd909fe1d3830904fe1dcc15e82050fd20e820fbc1f309620e9c0bf82a70fd61c1c6c68807003a051c3f6808b03ee20323f6c313058107de42e81f70b3a1fb23f5c3a70bca4bac36083a10fd603240f6480f811644ca403c1f3074e12c40bf832f07421fae184827f0fd30bbc3534773861200c405282c087270c2415e82c1014a087401842a7862e1aa213fc309236203720f9c27f054e07cc99092aa83e70a9c13f81f304e212941c98ab5109644c4427439387260a9c426827e87270a9c8f6827e854f4b6413fc1f304fe1294153827107261fa43b98a9c8fd340cc4034773810a450a153c0851042204c8a1884e84ff4c1c13f82a7074e1c1c6c681f304e2129475c8821251e213a13fd30725da09fc13884a5131109fe1d38707260a060425884b305020e9c38381f304e212943f4803104fe029426d805b058a03fc3898085101e21a43b9881a8fd31fa489887eaa5930eb496453379f2e15242a583ff266b04cc018533387fe4c6e0bb8030a6271b749754c0f981e00c2965c43d014a136a95ec4f70d4d31e62a4854b07fe31e295acbbf1f222f62949c01f00462b865708184a44719343278b26a29f008c607c3ff181d320e327860a954f008c1ff8a12954710f48a94a9587020dba509c54f1093042c09f42a383da1792106c42f2626042c2a74027a29e12c44248027041a00ac0be828d221a0ba4353420d8a52453c5519313096612c436e8705256a47dc3708203041a45ac13884a50e26320c15192bd2596284c8989293152a488c5534a95a0662a5295ec6e92579453e38286dd229d20e600d8838a62b006c41b5313885e303e09f854e941f0604140827f0062027c21e84da83e707cc5078c0f2336062a55ad333156a09c4252931aa33700ac016828d01b612fa55acab5124e2f7a607c0d701b24c4a55ad31516aa2f7c9558c1b0a3e42941da8d8d0d861b2c31f8ab5180a303c5e5832523354bbe5ef84a525de2fca999d2ab04e21294965531994fe44c453a52e18056062a507ca0f03e64b84426c707076a4c144268271094a3ec498c532f823614ea426c84d173d423e35a85aa909b1c1c1da93051099249e847892a909b21349978bdf124e301432686f7266316044954927a11e249a98fc029263d4cbe38383b5265b363460d532b85e20f5a847c127211d4ca63728bbea5c307cc50791eda3da4b82993c31305894c961258638a64700b40118144909b1c1c1da930510994c861da870726094c7e06a84be94bb103425f484d84e2129442684a504e244bc52e531d88224a7a8f6c4f7097e0ffc94f4a5d94be44c452e4a0f83e647b413884a5141e4c6e7d88271094a4aac98cd13117b1283e8f68a0f04e2284a98bc12b208d4c5627b82e926253ec67d88660941f07cc8f68a0f25574aac14680db097e4c062069300a55708349554a0f84e212944268a0f225e297a989c28d005e12fa988c56717654c3e323923ea3db4c1c8f6530d886248c2985c4110c214c260e0811103094c1e38383a7260b1b6c38953038b721772980c3ff0c2147b697681f304e212949808eb9a3da3ae2980ca81251e2e7a97fc4f70d1947f62b3898293134b2c8fe8eb913124bfc8988996a5ff04ac94986610af21ac429d51fd973e2fcc4d1812b183615e48fe8bdea5974b2c54052fd8c9a1bda97dcf810de54be67c88bcea5ef10c493352f58be64b9a979c1d3032d4bc62f686410c094bbe7c88bca92b30c3c4ac52ed8db24bae1d387070e254ade4d18b9f256e2f2a974c26d054209aa973c6e90c694b964cf812b17354b8e0958127112529962bd8a64a5c30c4c35252df89ee381618986a68fb338143ec4f7f97ca30545978bd108a216e47bf528f97be147c94752dd81e635aa956c51d25594b6e27b86a483e74b640f951658a3a459296cc17b096212cc0bc8175014e0ed496c82c5004e0c448864027804e034c14652d9840608a495a52d781ae07d296ac67317314b4e2b6914ca5a31bc43728a58a59744c453b52c9861e0b12947c9a302564a3a963cc190a1e2ca295ecc0b0d494ade095919ca56b0a340698030a563165c2f052ad82564592907c12b241d) (ReplayFast.packedGroup 6 0x3e540fb480b9016274290ad12f17b146c651b8a7714c645c620c8376a2d3017c0f98665097a12ec27b8023005a036406790410e2226ac0c281f5028a06a229ec9eb101e2d020f9d16903e614f436c91571345249e5ef8a81124e306a4f1ca81140e306c4f18bf2a2d307cc29e805f011a1b64252923f22af1c1c92749bd927e25544ca41f383e626f402f85e51096428625f91230046492a7f4c05b089126f602f808d137932fe9368bdc9777097c3534b1b882629c62bb8376947f092c8d849f79f2229624dec1f300be12944de912f17aa2f945ec89eb13c715e44ecc2151f2926f68978a6283ef3024506880f16c907ce02f81f325be12ea0f9c1f703e620824d9c567177125e6093915692d716e45df4821862648b229ec05f011a14f44108a810256301495c8a069043017c0c681f71041207e5a98bbf17fe2c6c22884131d6114f629e812b094a1a84338881f0cb5255610a9210929703dc0544947824622ea49ac6b90d7a18d2441c2ad0fd1208642584ba8a7b12944aa805f14ee0236980884b097d017e046805f0cca199c0bd853d10422ccc4bc89d9011e42840ca482182f60234410897e90df0a7c90a865a904314f4046805f0cca198c2528b931042085459c808f2641208633389de8a7b2924046c05f0cca198c33384a502f6023429e8993129624f465f896c8a7b199433186670a7a26cc09592b90256278a29ecb4d14e227dc047812b032e2eec0e6919d10dd0236252853d1106203c02f86630cca05ec49a808d0a7a251c2528820926b220c04693050a7922663e287a8910714f4046805f02f62264331866512d608541a1812711052266046853d00be1994331812b25b114f602f866702f6250451f853d011a04ac20c881a8a7b017c333866502f6023429e92950e1a24d40958181032216cc4de81cf113128fe51f805e8a7b199c51f8fe91282199c500853d22d2270a1c1c32f10320efc3758383194a0dc28b4c12b083217bc302853f0c86158437f8a0c8a7b1064095853f0a7a158428e8cb10bc22ee27f4c6650cce274251fc6630cce27ea4d5c31d0d4d16ce3768707103216cc7f491f7100e00c2046ca3f02f6017c33384a5071e198c3328933136202344d54a3f894a017c3328663146e203c53b49538ae21bd2437c5e517cd085e18f86a880bf017c10b817b12fd21a612b9006842f21a402f8953042e060443784b3105a45740c686a9213e28fc26d50c587ae431414f515d8c32184c21f915c86470cf435983230cc2196c138867120230e8435383b72021433699586a4a18b063c1a14869894a017c4344e1b863a0faa434cb9f12aa2e4a02fc86902f61b6c920916900bd0ab686286a880bf254c10b8869030221bc156805e92e31a844b3d0cd0d51017e4a9821710d205ec0c0886f00be263c4b389a70aee25c495282111c3545a68b485e490df1c1c0bd886e80bf017c2f288690db649040c69169a546405607f86a88d631bb41ba405f90d21b6c920805f02561ac4567919d15911ac602f8953094a1ac2156c6eb05591ac63588bf322d227ca358c1d30256064202fc70712a6085c02f818110d2063443784b1094a06345438a6d150228a46c6857722b61aa433882e30cb61a4435892a5213e40524c4c53b0a7e1ad420889890681017e02f812b0e0e254c10b818110d20634437920f22ae26662b3857d15f1017e3838953042e0604434818d10de1b6c3838a6d145215e4197901314fa17cc37686110dae104402f486f8862136c30889910da621bc0378998947f10fc8b849998db610c426d86110c321b44362805321e121a64348a3f042e254c383933f268626641d4932c9333252c49e89a1042a2664208919309b60bc4045829ea6871c1c6018993075236324a3c385132921a651f8947267e4d0c2f0817b0ac221a29a2c31d23254d0e0bd898b0af221a299fca3f094a05ec91fc955132d251e51f894702f6252a4a3ca3f094a25544a34b8d863e1a9a53fc0f90d4d251e0bd8946947f254c51f8a7f171a48fc99f9341842a49d299fc38514094bb65f8919d179148fe1c28c02971b04ac90791570ac2159c2f08bb294ff254c51f8a7f094a25542528b8d22d304ac1a1833f0d66198414a9142971b0e144fc4a7f947e04ac53f8343067e1ad4357853d0c061bca53fca3f02564bb48b49156947f28fc5404a43870a29fa139c31f04e528fe252895514ed1bee2cb86fa842f05ec10b897f0cbe254c10b8a3f13b22ccc0478a43171a085491f829e947f197c10b8953147d4cf602980b0947f129499e8955147d4cf659c89df17264cee04782152643412c14f92158ce247f617886a692731a9c31c8259093d085e0bd8953042e254449c896d127a32fc32f8992997f085420c91fd1342266630486b10bda14e44cc8561197d47f630486b123fa14e249cc65f127125c64ce898f0dc6485249cc95302f6085c49c84a512e2203c4cb4939894a24e2410d321101e2084434532192d6085495c88691edf14dc420493992aa24e2407c4192262132c14a8e24842f197c4a9821726421294407812b0fda12944f1933b011e3dbc265841108262c5424e8bbb0ac2403a99dc70716ba1b6419786eb10964ce625c9249881649224f1c9cd13ee106429e851d13c5203e377812b031a4ce499d808f09961064407533ba5722d3299cc12b139a))))) (q (q (q (ReplayFast.packedGroup 6 0x136c2a7805114fe02a23b9c4a513621dcc252904b0ce219940e990cc93e714ac2968ae0938b15244dec54f0ac2046c4a149b1894a412c3388acf13e608548ad832292df264426d4817804e205a4b2c1d307ad205e40b818d12bb12f425d802d01b2061240bc05f0dba1994975881692b7136c4c8849e902f06342d984a5011a197e95a8bea8b6719942f290a109970364996402780be1b74252852902f6009c92086670cca16cc265894f146a4c844da44cb8b66017c01386dd2482198c0bd84a50996197c4ca44cb8b66017c01386dd2482199433190410cce06040bd84ca86830d049808608899714a42528a0d16ca302410a808f0996104420a85490a9e2cbc2c88bf9126204fc0e88023251e12e47ed8e608b6705ec2d989510b66009c252805f0a521b7492086670cc6199440b89b1260a28c22d9c02700be16cc36e92410cc605ec4cb84a5102f412c33889aa8b67009c2d9805e8cbf44c413888188b6714a436e92410cca198c94a86670302129432f85b30dba49043328667102e4cec90e8a00902f2d648d889d08cbf2d4c99089fa825314a42a4917f07fe016422340278252197c02f852902f6083425884b3004e04a40c08817107209fa40bc17b15c6269c331843b0a52153c40b811b19622fe240ec5f70442184a013c12900be2074013817b08764b0429485490ac208344b2895b202625724b2c43b0a52153c08d8663032a022c26d427f8cc605fc1d38a0f04fd009e02f85290876153c08d85490ac2009c4a1cf810de9009e02f843b258214a42a7811b0a9215840bd820d0cc6009c40b89651962250c809894892cb299c8098a22902f179468984da804f017c294817b041a12c4259866302fe06041d38027102e09fa437c6e316b12076094865f8cc6197a3c1c5f70446184a094c05f02f64b7c294818102fe1e0c4e284a5142a21bc106812912ca26f482586450ce2266c1258cb30c7104a657184a502f614a40bf880909820e3c09489f1042a14a440e4129a09644c416a91331962046c094854f082221040738215237242a404a486f942a17bc02f817b25be14a40c0817f0f0627142528a2512de24fc10a886f09922102512c05f0a5205ec0c0817f229e285496f8783138a129454e8abf159a27040478215099610447d0854f03e2231c09f81d114492a7602f852902f606040bf914f142a4b7c3c189c5094a4b644f88b47042a023c26584111f42153c0f88913027e073c512d28f1cc128563c18c08938b12944da89c5142a202633288090bc928564a78a75142e29ac98c81d30322064c08d82950a9e27b62088840938b253c50b914f146a29ac4d7c08f226522861228638903b21049808342901340540f64783a5be017c3c1881d1142202249dc65112a9202602f817b0a5212944048997135244c490e856104e21524208843d108231e4108893b066a09142fd820e914314a40bd820d11422b4c4e189550ca22af2450c529094a22844d785610a9245fc208811b2472210465881910ca208540e685e7138926be7ca86f7042a19444e548a1935e17942f081cd0ac2064c0c883d71f2a048414b88a0935f14a44f6811b0a9615844d749ed832a32c41a1833f13da1acc14a8660935f1bd44fd8beb0d56074c899866105260f5a40ec05f02f64b7c3c18181103a265c4d48561142926a67ca82151281207696f878300be14a40bd818102fe453c40e88c91f362b2240ec05f030205ec252881d209619c44d48a150ac226ba50ac5290a9245fc02c813e935f3e5410a89f29353074c8fe83d6903b14a4252881d16864c844f6481d8a52074c8998cb107ae046c2a585611f2a0a5c4fd478382f6254496f805f02f614a40bf8181071e1e0c40e8a18841b1994217820d0a9e014426d481d8cca05fc0bd84a5103a22c4825867114da1a948a485e4916322c47cd8a4e903b14a40c086dd1962046c2a5854f0ac2104421e842f103a48e43288a28903b1c1c40e8a2520260cbc67b8a6e8f071a4c252914f135e26a48998cb11362046c82591310a96153c7fa82d50ac2104426e8a9d10821a043c191b89353285499089a8a29f4cb48a784b8a65b033c15149af935e28bc990c08f260b132c0ca93018822046c2a749b19462023c4d84809803a006c1068808a5cf15842a452df8cce4c4c02f52d999620484498515f8236457a67bc6ed19ed4a3e294923f80b6202e02b854e83e7198c980405f80be07cc5cf405fa51e202c02f8665109648fc25f52a38cc61a82947c05f1016493e25e923f8816103490ac6d90e0e0cbc37586d6a363190c4aa5169a3fa0f4a405c05f011a202a5c0c66316aa17cc983861109ee10ac25f481f903e2e02493c663260212f2405c1f3174a017c0f9880b124e1994947492796aa12ec27b9325124d3ac67c88b709d333e445b94927a43a2e6240fc56d16d5202e0f98b928a7b14845b841f78cca1a82046c663011907ce02f81f30cce198c33284bd005a008c8b481f72562051429e84bd004600bc11b8a81097a103425d84f716aa4b9c1ff84a51016207c10a8927083244bc74c81271215249e8978b40903f207c093891c901727ec4e889e7114e28044e5841908a2049c758453d80be07cc33286670cc6129490a912f0a7907de02f892700be07cc333866522d2198c2f08561094a46c42f08561242a14f428f880b042a) (ReplayFast.packedGroup 6 0xea41d08ca502e605dc444427f8cd210ec918408d811a197c13f8b9f12ce25b41c2886892cf27bc4c5934117cd258e17c90c490cf301420c8b5e8cbf09fc32f8411011a083425289631306259c433498393de262c75c8b4492c709fc32f8411011a10c44b18b9f15fe10448c0496da41e268a4b1cb831302262a49ec6db0cd2455a450c2f912c9219e4338b9b0a1a2cca32fc65f04fe023495b4869934204ac9764867a5ca46745e3465fa5de083413f808d17062fbc4c5812b0cbe1fb45a2850b161a12742b0853b0a3a2eca32fc6690302197c5f8866910ce1b6c383832f0dd6136c308861900a61b44878465f82564c444c4465b8be6185213fc17b25dd0236977817b0dba0834046827f0cbe21a4337865b12da14344cf486988221b74266842f10d2196e920865a90d324f44cf899310d2258a32fd2ef0a52153c08d827f011a197c45089830706196a4c1ca052572300a450d2ef02f6268a13fc08d0cbe4bbc0bd8529041a12945f789ef17e22f9c13f923d042a2c3432788a108224a5a450c529247a2c340bd817f0302153c509928f00962ecc659815b11423c1c2428dfc91432284242846d1bf52286782855b1d8d023610692ef02f60234450895d96be143460c48a1a5de14a4106817b0cbe023460d923d258d223614b8342811b14a4252827f0cd2023232fc20d25de05ec29484a5111a2fcc4e28411114225742868b4d0cbe27324aecb5b14064c844cf48a1882210bc4108c05252e281a446c20d25de05ec29484a5111a09fc450843512ba259e2868b5e92bb2d6c49cc50916492286977852913892236294843b138921a610a8c82909f0ffc25e484b8cd2463a410c8210c9a194c58a48219802194459248178ada2f2a404c611081b10ec2a78669263e17dc20684bf021603644de81848ee708847cb465f842a475a2d9c5510ac21bda1cbc6e50de50c8e21d86690c21083602f820d263e0c8c1cb8027041a29a425285b314bd0e5e1068397004e197c25e840b081a485460d465f872e083440b45b39f22294a1cbc05f0b66083602f820d072e017c36e866102f6009c32f87731342260c7cd888c8ee722843b9465f80be0834294817f030205ec404914e841b0e1402f8027041a197c0bd89a30dba490433387738a5212945af9321140d197e013865f1501198633392ea8cbf009c0bd89a317e6196e56e8cb1024224aa13fcb4513164c844f7420d804e017c294817b041a12c4259818104fe2fcc60d8c05165219442c186f684ff14a410693150cca10ec13f92c10a9e136c02880a9019a03e434886a6872f164c2f04027872e017c013924f0b674c7c36e866522ae212c25f802f005a008c2058c0e872f017c0bd80270a522a9c1cb87ed097213dc2d986e90c7221a435345b380be009c1cb87ed02f614a455384b909ee16cc2ca8fb71fda12822d9c05f004e05ec29483970cb62a9c25c84f7254616cc223465b8a522a9c25c84f72546284c2d9c021109e48521cbc05f0a521b7401387070cca1c4c1cb84a50b661ba436b85eb0cb619c48ad45b380be12c436e87070cca1c4c4b3915a811b10ec30c928f1425009e02f8027263e0234191c5e5064612f4017802d0046102c1ff8773181d0c8e45085b2811b197c54380270cbe023425e83ff081a102c011802f097613dc98f8b5500be12941918821266e153c4e3895d04e224e489886610be22ff24aec66706260e9c0cf82c08647009c046865f104212f401781f30976036c14384a518122064191493992721682191c3a915c6283410a83229043009c4ae808d8cbe0234535802714c212947c88a56811b02344d4866500be009c965931f10424a7a4d4c08d00be197c01389a90a36009c32f84a50b562f924d4c4a5135230242f78a0d042a0d048478be493631bb42fd86d69353199421d89a8811b017c332865f004e023498989f3094a412c33889b108222104500c2151419217602880f90151023632f8027094a02345eb8be91f222ef232fc027140212ec27b89ab004e280425e83ff081612ec02f885d0cbd271e33386108cbf197c01389c69403009c02f88a10cbe16cc4e3c4a5138d27de65283a0938f298c4fb8a6c93871b4450749bf8bee18424decaa300620ffc4d4c4db1277067c2a7465f804e017c32f88a1097a00bc1ff840b00464c7c49d89bd266d24ee45084bd005e102c011802d263e303a450c6dd0cca490242ec5e509961dce0cc854e8cbf009c40b865f00be009c332877313524c4c4e3931f16aa217421e83ff085e4ccc25f84f7243a228449d485d90ba2d544e1493b937e24ec55d49c38bde270c10a86f514ce158424e8abc938f0ea42f78665263e1b74252904b226219c4138921d144a2a8c4e28411099e10bc999860510821944108821514020b0c4e34a2587522892410d33305022082533c6510c0d28c63728bac9353017c332931312c212948988271209619c402f931f135215848b483b722b627cc1d09293066a31e232fc05f004e197c2d9c6650dba455c2d9465f804e197c02f4a258daa404232fc4a50cbe199421d8b8113f6285637186e5178927ee8c789fa941f1b1c126863e94031c1c015833519ed27ee8a385488ee7009c3b98817897a0ffc20589c500bd1dce0c6802700be1b7433287730b674bac2d94773902e009c252904b0ce238143b949b18cca)) (q (ReplayFast.packedGroup 6 0x23a627a84ba908f0e2c89f457782ee430a191c93d011a15dc5c485770646286c5fc4577811a211c49583a906461abc1948b1513f6198c47485771636210c507930b06ed27ee49588e91636143c5b148e994762baa191ca1311d20c8c21589fb14da23a4191842b13f6284c0468a4911d20c8c21589fb0822284c5318a71142628a24fdc17713f60dfc65d49fba4e63eaa474c9fb169202344fd8b3913f62d0480689fb15d615dc5608b3d11d216e480249fb811a27ec5c48b43160e104c5868aee9687147c58884130a722c362b2857f11f527ee04689fb161a2cce85c8b72964b15ac2c288ea961b27ec51dca3d147527ee04689fb161a2c2a58ac137046a0d42586c4130aee2bbe29c851d175928ee58d8b2894270ce451d49fb8a122bba191c9fb0cd20c8c5094a3b870a28ea57fc4090c752b863398add85f21a72569c4390c292aee2088618953b049c19f4a5f969228f45ea4a5b819e173a51dc17b0d5d268627a84b8908f2ce42848af68d5f1abc4238a61011a28ec9548a4a908f023449e86af14b62922357c93d0d5e2f9452a808d170e2e7459b84a71d611abe4d08a5f153a15e48aa85790a72104437a86af0dc62f742f98846954f080c4c94a9d811a2df2544c58112f1297e0468b7525522e9a4d0c93d14be2684544851f21723e745e54a89a1722cf24d0cbf30a3e268253fc663254929a6331861894bf29a452f808d173e129c74c4a69811a2ce2533c1d507ad297e0468b8894b744bc51b84a7150124e65a3893917a63e745f84a55a25e2d942538c1a947b147c7ce4a33804200bc2224a2f894e3ec2511c6db0be646d250dcb1117aa286c2be8376944308c430c4a1b9692104c5884a138c22283e2fb85f52635267e4cf8836933315e44cc49fb8cd2028c94d499f8af615fc587498b8b0e23e249ccbd30a3e2e1a457c8af144e29ac2bb8a46915f22bc9308583143922be511857d147920de48988d90aee23da418c337074120be4178a8912da23dc4008b70905f20c44cc882e906722bc98d483196ce2e1c2b88af0905f2c3c2b28bb680bf017c269482b877e05cc411c15b06dd0c8e98f84d2811b0c8c0bd8441086a10b421d83a9011a0ca409d8351044a4c6c00d882b106e20cc41884a71f2220ba046c323087610d438383a902f6254c046882289b317c4339865c864705ec1d484d9064624e4194813b069a153c1a883890a5614b411a8fab01924a844fd493989b23bbc26c808d0e0e0ea44cf8323104729b454289390a1e208a49cc9391465209653185b914b1208e50d8a1f138a2882191c3231fe5136604688230276209454381390266136436a86c90da60cd42a485a1141e00c45098a850c8e262c53e4a13950e1dcc968498b88ba18ec31a840f04924bfa26cc08d104604ec5438773027204cc26c85490b42284c2fb85f50be6262c7e7846900d2127a509c6db0e0e44dc36b48af81a60a1a3b9ca25115e15d452644d990461b44363851b011a209409d84d914262a1c51287730c2928962c3856d1159284e52d8a2f1f3a29a2411c5510b42153c296852b0da22094046861510463eac507c06900de127a411ca870d8e15843b9c77324e208844114a0394aa3e6c45b47738ee64c3c53e482384623e5a3b9c23110461dca412c08d0cc6184436885f70bea153c09981390276209401849fb815a06a24f9c8a50ade27924f7c9ef0aea162457c49ef91a215c447d49cd819e47e219bc335066e00c24e2c4a71f21264e16e8286909708c430a4809881e00c226cc6691096153c404819f09b12026334880892a71b6c90b408d82f60232426c43b100f0ffc25c408d92a6201c046843b086a2134495cb410a122c2a426c43508760ea438390b9109a267c4e6843b167921365b28509165d023640383a90e0e02344268b4117ca267c885484d909a24ac2b085490a36264c7ce8b3c932716e42b78fa511d124ae5e5856f12552136426895d132642e459e84a717a22f3c9178f091789264e4f785b91f2217742538ac103aa23a2426c3a90e0e267c5b28c1b094e3e445e8408d811a3fca403c9c5100e10ec2168435088225b4426843512da10ec4c989cd8a1a1424596499396c62bac32986f692db15b42c18b04909b2134437886512da32fa437c4a70dea1ab42d5484d8cc621bc4268f94900f201c4c989cd229a27be59e850d179d264e334808d09b2264c37289fa932721840518669132527362b689c78b0e2412437c86f0de927167da892a9273143449c49bd87521b6c383921693533d7c7a884c71ce9268e376824b0be618da4c4c5610aa1254e1d48707131210ec21a8b491622142c5fb899f17f22ee4372895293132fcc5ea808d177214844c489a19f3a2d224cfc6631b19264e308898b8da217dc2fa93350a9d211e4238614931319a426c819f0cd24b124c1c11b155525b619786db0e0e17cc37686d71f2e09344b3c63b0c6e222627d8460900f198c8c789c4811b45dc19c808c881b19a4986408d881a0234106817b16aa1294403886907924bfc97a8889245e2f747c88bc491134be45f1480787521b6c38384a50e2619a425e840b07fe201c4e28c1d245e3052206c20d11120232191c3230da21032444c17b17ee2d541d48889094a48bc43483c925fe4bd45f648898db61c1c3898669097a102c1ff89c517f121a6375832f0cbf) (q (ReplayFast.packedGroup 6 0x92c28f4a0787924bfc5aa8c1b06b218fc5068a87042a147a4f5ca17042a27024eac3fd08c9169e36a85a692bb13dc873492b84da4764133486f8c8a3042433c1a9015a2ddc2f246fd86ee009a28fcc1d162e48421bbc3291255017e1c39158804f0cbc37e802700be2e7c4ae86df169a05ec5ef886706ed017e37e802710de05ec50389eb22e227444ea817b13d6147c1bb841100bd281e01386fd10de2754503851f22e20ddc2088b7500be28da503c0270dfa21bc0bd89d513b2298a4eac3a90dbe2d3458a86f50dca2cf2437c6fd004e21bc4ef802713b22922437c17b16fa1b7c5a6886f1671257654089d9140d1bf637e802690d3278c1a546fda5fa1bee37a86e98dca2f3a1c5c41916b5009e19780268707282410a8a82804f009c1c28ba502f62cfc8b88b64804f0e0c013808d071614f49008f34871705ec5bd8bab17062ccc530402798361c1c5e88ba50a3a0e2c332880502f6009c04e808d10f619940b9819b1f8e1792013c66509ae009c27a91228717283457183a9183a05ec5f2853b023616ac57c8211042a0d44543438387061ba41c5808d173e147c1bb84170b522e6c594438b8dd61c1c1d4808d14e21ba437e838b0df6257459646fd8dd60e2c04683a90df62d144e5851f168a1bf490092b08dfb147c55e853b0b56046c57c8211042a0d44514438b8e0e0ea45388ba30752277c5628b730a4216ac57c8211042a29241c5834a8dd31c1c1d4808d14e221a40f4817b0dfa1ba45a08bdf13aa2b2c5ed8b4316112d062cb85e8959727ac5778b4093ab2b2c4ea4b77819e1742565cb7915de3c245bb48698e0e0ea45388869076e05ec56589eb23a62f8a5cdc5b725612d6e20b8ae89687105c3229238967f2cfc5d54b339e42242229ec51f0a792bbe320867316b5297e2ba8bae8aef17c432e4423a5a62efa046c577084602344fbcbbf1f3624722bbc4230aed169e52f854e88470cbc2d3842317e51dce368852b12cd108e4fb842302f61dcc19c85a70b8e2d0c5dc86e50de6459c3288bf717362c42512c5f919b1283e3328d3693ef0e142d38bf890db1b1c5a3442390da283c211486d90da108a4d8c9b10061205e2ba89148ee7169c5f989f7102e28943b985ef0ac20ea409d83510aa208445774a2593ee205c507c5a713662e224fdc4290a9d27de40b886d8b4e45345dc48178b4e0e1453585a7070a0ea4211813b06a221b40bb89f68b4f169c50788171449169e5078a250b0e15b44fd85a7113a158410a83431082046c5994bc78f7e1da2512c9fb141e28664ec914d13cd27ee4158a0f143227ec5124a19978e27ec2d28a1897a70e0470d4bc782f6283c9698bac973719940138d36970308545a34b5f8b6e17725a3c343067a046c3598aef0a9d0d0610a83410d6d283e507838521722f42599c4110aa1283e1c2817b17c927ee2d3892b875204ec49549f7845a087c4f18f970a9e152c21285a093c7087c116803092731bb412585f908ba18ea2d3c5a7105720646528177070220aa407c45f0c75169e211838502f624e42bc880f13c627dc28f8b5f06ee45c42088a3700be4bf4542405f8cca017c26985b7094a169a4fbc9eb16ea298a407c9390af20ea437b864313ee203c28f8a0e901f242c5ee81d50dda203a4fbcacb119227ec905493996662df2407c3d5076e27da211c4230aef0e140468c0888470e145fc83851702108c0bd8a8717ca480c49844238dbe2e041c28b9b0aee05ec89c842317ea2d3449c442386520ea41c2817b17a62fc44368b45225e2c3c25284a7070e087c1168b47069a4c6c0cf842309a915de1c28b9b17e227c45c08acd02f62f4c407857704222104208912f094a2be45fa8bb38cca134a5d3c66509b52e6e5c08329070a0ea40bd8be51256046c9058930970705dc40c837b194a20aa5c0c38517492dd610a92b91ede3e525b1d0ad0a212d7e2bc8f9506ee180c37b4b158832389458a853e96b7484434e829114a91e06164878096a703cc34c82cf206927de1be89f6901f2fc45e989f1101e2d1a59fc80d167d2d363329156969319bc3894ae78832105c57349f7865e27dc7924b458c9e48ea5a1cbd517722d242908f9c8683146c1a04b419e122f72592c0571ac92c6e2b1880c901f129c4074ac18b722b0258ac11b04220d421bfc6eb06fe401a586c57b024e255a583c12706852be625282f9053e022c420841109a9299e17c8a6695df10443044ac18ade177250cc8251432401445d4a718cca363252fcaa308520cda52ac5ef0cb928f61908268947712fc26a4a1b89ee492425f42bf80de0afa509c2150679257620b837690e71aa412f849e90cb1024234485180a20512423cb2515da15bc4664843961a2be42b488d0811b05ec04646af8b0a2bd22bbc37d19750c8e27e85c8811b24f404683231712297c5f94323927a211c37786af0646210c4ae88730aed210e04688470dde1abc1918a130aee21944218a3d10a1284e5098be30a1a2d02509c08d108e1bbc3578a13167214345d14a138af2147c19483a9141f14ec4fdc11b12570df41a64847908e0e1460d4847908e2f94509892b14c5211e4238bf9142624ac5364847927a02344238a551749211e509808d075227ec4238a4893f7284c28f892b146e20947d2492b8752211e19488468aef0ea41948b15141e198c94685770c25) (ReplayFast.packedGroup 6 0x110421686db01aa04cc7e78b6d03421c4c5499061018d035633189bd063a0c343ec80d500521104216846514c22f7c2b08c0502f2249c5ba83c1165e30545b28c1b17ca2f4455e84a708a23cca602cfcf19b12f7e2a586c70da21b542f4861303c2094412e83cd06e1298633186db0e261c144938a608fb31864308825104ba301206ac9bd16ea0c3418f8029085a110406a846319b22f7c099854701061f6441d8a71190600c206ac441085a03545388c8301aa10b422085a114753366348915a997f1b4c362837297bf110418f831d17bd320e2fb82210486083a5efc0ad035206e40fa4a3d91d6162457640298cc61aa433180290c221b143698619137a0c74186825104ba28f2014c66300521aa24f6cabd13d918be31786d693870ebc0f481a8805300a45ef89c30ac2320a014c01d00521112641c31f0cc631e62f481e12135270e5ef831d17de0bc460c81cd07ae270a60cc59f0bd10f061e086f497bf198c3548bef137a0c7c8fc8b7517bd2fbe33192a50be6092c60882311b492f7e3318bdf0462183412f825104ba11148c183fd0b3220bc7b28f571e5239cc70a8f5d1e32139c23f862101c20b443914bdf861a3fbc33191730c261a84348897517be16d45f74c118dda18ea607c5290a5a062a602c6d30d8a28f2600c0cd25ad2fce0dc818a97e306a408591ca97df03640c54be780b205125efc6a109fa1a421e0ce0f078127be11a89ee97b70c9c8db436386c61b5a5eacf011cee0a547964bcba4f237bc93d8dd0968f30ec5a38c20975710ec26d4b9b885a14ac2a74b879e46399c77b4b83a5c20a125bdcf291e760a4c7394b79a4aa1a9a0f9c1f316ef4af425f4b7585ba0a225b6c1f309712d6e16e8284969349543514b47a0a633fc1498c36968b01047dd4b4384060a2a5a0c32906992cf60e1818a953309dc81947f5967e1fd2549d02903522cf40858d0700b2031c2c1c3ff006115f62c18a930afa2a622c1c5790b052cfe59f8e8d1baa058c7424151820a054218bc31705892cfe59f8de702d23afa59fc15d02be37ca13ec65904f92cf6017802b0e0a062c82c80d92206031a59cc37521b60dc2599c0cb16ed27be1d989ee96530bbc3484abd957a283258acef11ee20f447a24a198b8e2862584d2db097527be7d5832d13dd2a3e3768a710dad27be098834c92db25b44f745838b062a3a57cc3751597045436b4ac5819a032c1e64abd983609dc55c4a8188ee12447094a79826200c2196c32b065a00c2538c331066600c2532c065257d267e0b78fe0906f16e45b946af933e20dc3578b86947b0dc451e837494c342dc0634a3d838e0f3251dcf97006204cc2a54a199efe2fe24f6cab920662a1a4f5c6d506e1270e5718ad720262af2423ca65108d23ce48585b9120921b602c8445028a0c9c3bf46eb83920dba2b2c6eb078514f6086810f0dad0f0e199837087831b8c5e2437787820f0a013c0270ac20ddc7fe808c86ef009c2b0808d02f60ddc33285e90bc2066c2574377804e1584046853d0b4e0ddc479856486ef009c2b0853d011a169c2b28377138621b44aacbcf0ae22cb2436c86d0c9a25522b2c08d004e158429e85a70aca2cbc5e88573126114f6013857f0a79204e27c84a08a7b009c29e8813141914f601385650a7920ae998882a8aff15fc2b385811209272e2ba88f48aff23e42ba8b728a7b05ec5f28ba50a7a158404689d313960be41eb81cd2402179a2b2c813004d13fe2b284ff0afe15a458149d3974224b42b48bcc93972b1c2b488c6895f135c89184af1f95270e81289ca91e72ca444ec571179521b6514857114b11bf62be86fc90cf219c2b385811139219e4e98575113520ae5b6857511e51bf62c488ea8b4f46342d3456596e223dc2b98af489ff23642b28902850727744f285691149009e415802714320a0a013c02710ce0a0c37e886d25a2190c328808d02f613fc51481e11e82174427e84f90d4e128412c863914f921b6046859114521944968486785061bdc141864d0df520ce321864d14f1197e0e685e88b4f10bc80b85510a5617a42f081a31f96135227fc5e901190a0e27f8c1b004e13fc37e8283150e28042d389ed0aa1169e37e84ff150e28047a1451f8d321c9227fd19105071bf4013808d0b260cbc5438a01050621b432f4283804e1b740468283169a147c1d4859302f6306c0b984ff0352219c02a854f0a362f947ce8b6489ff02340138593039a0edc1ea8ae28507009c36e83a90e0e2d2428f8027011a164c2c882831072169a141c3a9011a147c27f80270b220e840bd8ca51386197c363854f085220cc101828313d606a492e809d147927ae0f38fd71479270e0108023087a028c14380db1475147e0138543011a164c37e851e89ff0cbc27f451f950e28045a344ff82ee0ea4013808d0b26164436e87070e2619bc28f8aa307960f240bd887b1386153c21491e709a233dc0d4868708ca177c27f914a9387151c0cc819f0bca418c26a451f8e0e023401386dd07521c4c33781770b261644363852b0a52150c0b9815b079227ac0d4925d0bca028c04e85d1204e3f3c19084fd1386147c503c24306e9147e60d835904d2084428f49eb8dfa023401385910b261b1c368852902e605dc0ad8541076e07340cd84d5140e306c04680270b22164c37e86c706ea29841ea89ea94c3)))) (q (q (ReplayFast.packedGroup 6 0x2dac6c18cdf1a0a31640f381bb04c6096c13082bd182218dc22f82e924891fce36e86d916e21fec3f948878dba1b7c44391b70b0225cc0908a38a403366402d91b0a3ff1e843cb51fd899e112a8fac0e71cfe131494151e7836605428edc0ed13d946de36c86df236d475e1018f04a373131492d51b794ae1b6436e8b71025626128dac04f19d946c636d86dd19d9465636d86d90dba266a8c1c647123145d645c821512352e562bc8581121d2e2e4be8127129d266e5c88ba10c822e5a4c5c6db0dba262c323864d1715262e36d86dd171e190c5ca4845933619044d247fb8db21b7436f87fb14ae460c5b847fb908a160436d87fb11fa193448047fb908a16042bc856111f61fec8ba48458ac21b6c36e8b69108a19345b7917513162d9a8bac70d22e946162be86a0a2eb1aa48ba85e8a307049c48151818b0223f2709c1271259221e36e86df115a221c09588ea922b011470948f391e624528b9c6ed06f145c60dc9106a2d70e1c70d5169871a44d28aad0f706f1453e36e8fa88817102c2d684bea2931b748a3c37106ea071c57c815aa27f37242da5139842a48da6cdc0211b3502c602880b0a26f17cc3348611085610345ef5131845644be3358612a24710ec2a4457d89fa15f2887c6dd22171c143894b6d80922db2881c0590a91212e335884aa1e313f485450938cd218625e1c37d2125248e5e189230ad22e5a873c2d7048127ae36389eaa1bf0b2c4b0c62112c13f162778fc4952300ec1fc84c72512436a546c277151a129c54850db81c201da866c1af01e21d22862c2e90519430e1c090bd8496099a85bc4150c091f9601f82970fca2d32854c2ef0d1942860ed878b8ece1e2a84dd27d02de058c769508f806a0242837d1f705093a1e0b18e86a0c70a4c16482fc9a9f353c17e43e587ca0772830c447005a04fa1c4c3891f6d414e1fd84e708a9413e01a8074a083164c37f50258306381600f90249b9f07140c140d59c0a03546e750298f1a1e4a282c2d10a09409601684469a1706b4685814ea02b021c1648291206d404e1648302a023013c041849b0bd11e7e3cf873ca00f03ec0dd81f49b5703c46d54ff3809605127f0c0fb03e93eee279840508d1263e30f92630ef21f4432a4961a25a1154464c0130032149a449c893159e23240e889609127224c4c781cf1229224e0ea81d311253ed623a904e907f0ffc4d045058a0a20fa7d8d25d04c93e8638886a89f2317142f0437787460ddc76f910d07d5214e075885300ed31be02d8c6f046d3e0626f85129eff016c11b4f71845e17cc1a58f6f8e22184a4ebc13b2355227e4eb889f0af2226a7afc9dd13e215ec45249d78b0e16044eb428390ce0a0a5edc6df17b53d1607d81ee9e873e5c2a44f33878e0fc2783c3ab1e0d3c961d5822f1e0d3c8e1bd900a9e0f0dec8494f0580b6160a77bc6250c3e3d62719c2cb1c653bc685e81ec9ddf06e40c14c9981e63262763c06121bd3afe07982ff0a261efc3c74eb989863272758c1b50aaa054274cc4ed24c93a36270855724c93a1617280dc9cff139c1fd84529ceb175c0d88caa9ccf044488e4e6187b61c4a6c4c1b51b11384e1fb846f1c1f14dc20d4e0582d2058c73f4dff885e47e235bc0eb00ed0cee19d86b69bfb046c8be4dfb8f3610722afc21104d5148e08285230abd069627781fb0349075e07481d7156201d26fac435251937ce0af815d1be9377e32386f29bab1b4c36283749b5f15848a64da58ab61f8269bc0ab058933fe3318cf7886a48c24acc3ad12b1339627091f49433057450c405f8756017a66bc66b24cd320e334916a98f3072c6ff4b4d81ca476a3c1c66b0f052d061d28b4094bb0424882474180c641ba13cc2790e8106963128cd7034928660d6815093db121401d80748fc3058c8fa84791fa61f8400b8005221d26660269002911b22341eb48af80b23fbc0a0484b84564a9241cc04b010520be1d89194905b092431b47f58c22207491547e987621c4a3ecc0590889168e1928121067d14ee091853a8afb0b8c8f243c186660cc437692710be624e4915884b14e107ce7548e1502be3b4a068c0d701b21a32035cf3b1dfa39cc6728f1880531b6c3318029076608bc64140298cc600a403583b5014e08ac993406b80520344069843b00d5034e00d883a81a3198c15686a125821fa4269406b8cc601ac354831f0b3e31e2035c029087e198c40e8b4d19b207cc21d8a930c32184436886d30d8a153c099803100d6034406983cd0d5d07ce0148cd9087e168c0f9802500d201ac06480d1028a07d44168839003626643fa41f3805210fc331881d078218442fa88af0cc600a41e08b4d19b2134c331861114ba07cc06d87d8878300a421f8663103a10ac018857d0be605e423285a3105e0f0450c48af82f200c2357cdaf06e515f6331861304222d344f688af0d5e1df42be49ed969a00a421589ed17be0f02342c25506e90c3618686850d4d10fe331843f14413366331901a969b00a436d8b4c8053198c36d8029076a08ac641d1850c2530162f98bdf8dda092c4b34b6d81ea02b2549c5f5085a1842530c3af03d245624dec0e123fd03560b4815d1bbd00a633186a90cc603549528251258200a421685f30dda259a06ac9bd16ea0354493c5f70442090c198820e81ab0c7c33189bd063a0c343ec91f90052) (q (ReplayFast.packedGroup 6 0x491672880fb23b212649228e48a5eb394434b92ca931f38ec703898e9133226432b52ef88d6122c23183fd1c8d4bb627d80fb00d20ba494e4d398c42187c7248d391ca51d6e0d980630eb6422438d8ad9002a08f23adc00f00221d6a96ec69925b94b969728e369597044c56552e586d23912810d02100ed434627190d0a5c701a407e80dca5c306bc16687d4a5bf021c1699088886702e406184e109be138c2728e491c96393c7298fbb0afa10cc72052d9a04209028ddc77f23753f86721835f1c6d34fe03480fb195a06fc2ef8e471fc24b6472483f709c211b4728924509fa037416382e905da38fc69f8e3ca5b3126480e8f090b414b5e3108e50a59f00e495852bf89ca394a958c0ed00ed195632a8454a48b004c7268cad1c8e0fdc72987d70d2a390412f92b0802703ec95b806909c2019c922801307f6392c96792bf09ee4b5c3108e3d05da03740d581bf037a393c72285d510b64b2a96bd2b709c2115c2ab92d1a1ee38da922d245259f394c3eb92caa48b03ec95b84e1257e115422986210aae154c71e8e371c9e0bb40dd84fd24894afe07d92b700d213843d49087209a1ee496792c71c824afc96252cfa10e1ee495b84e109fa393c2ea92c525973904963c2631c854b16079869b0a2d4afe2ea8e4f037e037416382e905da38fc71e81ff0c4208f295dc7d71ca14ade23c847508da36fc7268cad1c8d4ad614882fea56318747238e0708e246b432ac8990ca944664328e48881713d420550e7837238e285fc3591c85428604392ba9fc73f8c120502381e60b6423c8fc49cc316c45aa4d8b8c3e42543bc87951b1619647308e4a9b17139481145278d2e187c2938087002238fc6c5839d05ce0a3c144452785960194293903503f207fc14791a91c7d3d7e1308e429cc31f5c7248b551ebe39847224f5f836e16c47274ec58f9a1ef2730c5b11c9e06d471b835b1c85117630d82cb1bde01c41788c6318c2442427084e509c639247298e4f00de10cc71c810120b639143ef8e37039211746594def8006004485f44338c3606fc27c806f0c6238f472882cb1bde037407d8dbf0922189c72584331965189e04484df221110ce72880fb1b7e12443188e3d0c3606fc6318c611cc2391422e84331c8e439c810911288bb1174313861b00de439c836872700ee00cc0ad8115151d398607d84f918c631845598b33094616b4219836721a937be72886311c7a0b2c30d82e91c7e021c0ff90950a4e1de43df8def1cb3137c72accb31c9537be0df84f908d6173c2e9869b09be146472584cd89821fb2219c3fd1c6e26843188e3d00de15f472082cb0c4e18b46318c61099a03cc6f78e45036610ca6f7c1bf05de39841e6832f0dae16b481345338b6212fa219c6311c7a3dd41ff84f518c631842998433134114ce5bf8dbf092e1182219cfd10c4e01bc1ff8433085e2a3c08a85ad0a652dfe71b91d120a91f5e30e8477059e1a6427087d708aa1ea43e686808faf1a64167861d09c22dfc3eb868096ff00640048699059e03cc5bf82ff051e187423b872b15b201dc11e8dbf1c7a095471d8291194a38fa5bfc61d059e1a6427087850fa61a023e2ce41059e03cc23c8fc51c7a1f144d6c2531c851f167208e510c3a11e434c84e101e638ec01c807722321cbc39887c50f7e195c9698516926f325c1e881af21410d2e1a5900b00ae0502499c5810b0e2dfa47ccee91bde059c75e476f81d21dba44fc89f052a0a4472c489f9caa0a4c762489b913e3d7a44ac94711f121fe43f8895126e049c49948958242048c4d6487f913621fc0958894a54313242618e4a9aa303b46a88f80a5370fdc8d64b2196422ff294ac4e10bb611d428b52939b7a368c3128d3ca513016c22550bb81c242ea8fec0550db61b748fe528389863e0432c87b70f5e12aa8fec3ff23f93e062618f808b33174c2cc527d81da123c28b927ba16201d269acd350c3e18846d34d359a82187469a5279a15a144a8d8c055236149ce51e84770922312233fc2d50cfd25de00b84529293222c4bb81271291251e971894712a149c608b8182a4cb45bc1d78142a4c703f40278082a4c311e42368e22a49f0c74137523d849609b291dc22f17853ea621a865a9d2b16442f449438242250a4acc66b12b137e62c8854a9b8b0eac7914dc3852a0a4c74a465d8cda3ea22f8c5f10ce609dc32e483588fe20d26e0cdc31bf237041488dc49bf30a4c14a8df8a46b096c31d4eb58d923ad23e8c7d10ef144d61488e409c0f38ec3018e469bef0eb489a4dc39b8637dc14b8e06a43b199426b515d8cd2457290bc3130cce1aa290ac6671b19482e21d92cf1905480e016852f1b9f373c2da5201874e48041408830a403060401842338cd611041194a3d947a3162709c6d90dba1b7c5418e13174146de07d91d894af11e42428a5694e71b6436e859e94df1c343544a57a402368a51ec4791b4520ce4198a6f0c8e29ca4b9c5b11f8123ae880863682a704140a947fb83f608fa359c6b306791fce3f987fb0a6e23ac09389730db623f4302d2350c0925ce36c890291d71b6436f8a570dbe221e2c088ac8fe71b7436f8a390fe61b6436e88870b0e2dc2443c6dd11d51fce36e8b670fe61b6436e8a3d16e11fce36e88eb110e1fec36d86bd0d721c3c36c86dd0e1a05840b5816d16e22da489c88670fe6) (ReplayFast.packedGroup 6 0x392c72981b501124c2c3a4871b0f7e1554726862b08ca11ac24a8e471ca21a547c0462b85ba13e472781111c6e13740da930b248a13cc725808900c61d1c3e684fb1ca6186c72886950d010b7601682dd08c10d8e0098d8b02ca38e216ec11108d618ac7e9872d06c636fc3ae8e3d05ba390472a91d1092a4c4c7234e55a61a01ea16ec2dd09ca3f523aec3631b7e18ac7e9872d0eba41342359245265a4ccc72080b905b90d8e315875f0f7e11ac0098497093238e47238e4d0bb63ae41b18e4105ba395495f533388d649143ad8076a65b1adc3adc007047518ae23581111c6e4cb4722875b016e030c0da8e4f022e046431593331c7934e669c8e52a6670b747209245005a02f46318c6108d2186c86a82411ca61de434c87bf0a2e174c2e7462b85d618aa3add32d1c8a11ac0888e37248a040c0168025029e1d6c2348dbf0c36058c71c8e43261610cc98c83591c794cb623581111c6e4914081802d004a06cc0a784690c361d6c6df81631c7210cc9859319049638f298ccdef0e7d1d6e00984990eb638e216ec1111c6e018c922802d265a0b7c17082dd1c7a391471f81b3010e4c649859088a65b044471b92450206009405e80dd25c6037c07f8dbf1c72058c0d6814f0e823f4c001872d00ea445e2488e508c57009405e80dd022238dc0168c6318c206d40d68e4f1c72445c08b862aa64f4b1c71e4fd59faa394a98fc0ff1c72058c82a462b8c5611a298ccad905724252989d1131ca134e669c8e50a623392c30d8fba9f8b4adc7e28dbea5db331471f47a58c3e3942319c4ef0e3e36fc23c87a50c3a3942315c62b0c661b5a0abc0bd1b12053c0ab8e4f0aae173c72685df25da38e2922d311258e390416693049fab00b4922462f82ae3f5473f46298c5218ba988ce3d05a238fc163802b051a0b4471f82d7073a3912968c1b525a14ace08880bd02b525d60d890d08f2b187c16c823d0ef21e5495943638f56391c98580bd18c631848848e4909c24a547468fb50d3238dc2608e5312ea056c7218333022a0d8a884c46b0bb64c2c728869b099a146275cd30b1c964a8426f85109cab13ec05e82e325c51dc616580131c7203bc27d81ad00ca12643b8861b08c6462480e83f507fa392c7278e4723e647543cb8c9d1ca11dc616580ef03f608f43b8904d0ed63ae472784e3249a022472a4eb989f632cc7ba84611c96391c1fa8eb91ca1439e0748e2d82de01d213ec2d504f9362e7288fcd080a0ff472384d52542120c46540bd9b1636fc05e846b263238b47244d8b817a4c6472480d9091e12146c54e7b893232ca05ec0bd09c64c7a05ec0bd262138b606c80cb1cf502f698590e71c5a02f46df50ef893239ee23089ad8046020a05ec9ad1c7a4c2c05e81ab05ae1cfa3adc1651c9902f698593191c9226b471e80d9011202f472584050382070c0e28e371c8a393c3ad855508c212647264e2d837238e49858e7b0006003c0e081c31c6e39140b18e2d21dd39ee0dc8e392616439c4d68e3d035639ec8848e4f05ae0b2c2ec8e45262601ec396876707a60772987c7bf0a214c2e07680f12615439e30d93191c924c3c6df80131c724c9c24b84991ca2391c72685db21ce4c647248fbb135a38f403281ab01ae392c95083f90a221ee43da879b0faa3ae416882cb1c7638fc720820305420a1a993d3191c920364233530f8c364c6472481ab01b24cb4987846323120ff47258e4701124c9a996c9ad1c7a0b5c988530f8c364c3c98c8e4903561254723803b1d8e439e04490e6a64f00ec7635319a632070471b532188da412298cd3190ab64c7e0e28e4ea6334c440dc8e3909c203c44d68e3d05ae4b5c3ad531588ce3922989c1bd038e38e40b18e36a623070c722530f935a38f40d581c116fd47de8fb828c9cf726b471e81ab0392072c0df8e371c8a39ec71c50e79f76392a4d6c9ad21cd4bfe24892fe935b41f44d681631fc14c3607780eb261738e40098dbe935b08640e18e4306be394471b89ad21cd4c1685f8e44a603124407692ff89c63b1a97ac55b08ad4bb60b1907d843236fa4d6d2c7135a394c6df80e91c8a06ac06c80d71c820b341e8907d0f1a0c0c349868c935b36fc0748e45258e390434b87930f1226b43958ccf1c754b1e12b8e429b1739348938e469a7301bc06e91c305d60b8471f8e3d1c82021c0ff8d3901d6362c93552b385b21374340525981da3b1a922c631226b13ec2344eb788fe188475b4e078762402a69fc0ff18e5263e26f83f909551c7e12c92bb1c81004e009821984b6390a009ce5101f638f44c780131c9a32b410c8e4909324bb47eb91d91c7e008c0198e3b1c0e07fc38f42198026393469f8e4f195a391c4c78e3d1ca203ec310847107ee13b422a87a9210e41343dc90951c7e0ba410c8e3718e613dc72592c71c8203cc11fc69b1f01086671e8e510c42004c7268cad1c8e11c41fb8d3f1c9e13b422a87a9209a1e9c7e9823f002a3622009d245131e394407d80690026392427d92ed1c7e4a744c78e3d1ca20b8c72080f30d363d7c0ff82d11c8e38ec703804705224ad495982188e3f496430d90950ee21c7c721821904c644d24c7c98f248b32b4726804f1ca203ec0418497002639224c7ce511c7a394c72392f5248a39342438f5f131d491672992f51c8e394471e92450906263a97cc6ef0b41))) (q (ReplayFast.packedGroup 6 0x4c3481e42eb802636fc16c80331c7a11ac27542e58076121495842dd85720b640198e3d05964c3439f42b989c6393c16c80331c7a0b2c98680131b7e4acc15c84b71c8a093c724806f09ca416c72942b98572138c72742b9849e39247ba8e47002636fc061824f1c920b640198e3d09be1214725845d1f7505360ab80bd029a12b2127c2d9006638f416580131b7e4c3423c84e125ae1c8a124c06121123b1c56c875a80670b6417880131b7e189c1768e5300661f1472440338066189c1768e5305b20bac72282e51c7e0b1c98680131b7e394424885cd049238ec8c482dc8067189c1768e5305b21a6427282e51c7e021c1758e45058e01b498680131b7e11ac2e68e3b04024aec7248e510066393c12785328067004c6df806102ae06dc97f87d500661ed415c45cd810e018401c829103fa01dc393872f18261e348d7827b0b9a0bf41dd86750fa90b7610082d9002636fc31382e51c7e0bb472980db00da055c725865905ba444c723805b00620ff4724847f0c3a092458e462780da0b6417880131b7e02f4728849101ba18cc72487d71ca613f427b8e4f1c9619fc7f0855b0c5e39fc00287ab0e62118a2e6c2c92569149e01d84851aa10b6616c8e4088c711e495842d985b239421b1d07b25610b6699382d9017a187c3108e531c920afe17182be85b30b640098dbf00de392423f806d1c7a4c2c1b18e3b04ba390a1b1c7fb0072408216cc3631ca6004c6df80bd08c6149c71e863905b2173488680dd1c7e4c2c1708087212a391456c8627256638dc0d984e52631189e0098dbf0916124c7238e4d1eea13948f58e4e8a4f092c231d32706c6394c0098dbf017a0b642e6910d1c7e4c2c84a906d0e4e118c72484ef0a4d118e0098dbf25de004c6df807b00ee00ec9598e4723a20ff424a84628b9b0b640098dbf09ba4c2c2938e4909f213cc7278e4b0d2a12443138795036e07fc7228e3f073a477c0fd8e3a8a4f11fc3914363802636fc05e82e301ba4c2c26e84fb09ee392472590ed0f52413488f80391c76094471e80131d6e36fa15cc03107fa10147238e4b09063e0210cc2cf2111004e965821902ae02f400984ac817f0b2c27084770c424b143dc908715b240ea009c2cb261a39440098e39035a02fc72484e108ee258205fc5cd002638e40d682cb00ca394434d930d017e0ae472684991cb21d1c3c687931c8a390c29382611ca61dc471d42b9817e004c71c81ad05960194728869b261a01a424690d11c9e0d8c04082b909ca137c7298e4b20b6442472290290f790ae6165806510b102fe1658e51011202fc0088e4b080a13cc38f8e4d091a4b143dc8ad9057208f238fc0891cf6392a2e6c0131c7202f42e985d91c9e1c7c04485cd1c951c7e0098e39035a3d7c0098e390bb639342ec8e4f0ba64c347288e3b03f61c7c7248f7509f21264230859b080e153a38fc4e10c4249aa38dc4e108da34ea319ce410d364c3427d84f31ca6392c3198201041238ec6998e3e8c6713cc72584f91c9e13ec729930d02ae19fc83e84910c6519fe0da81b725c918ce0308089059e137496e8ec723aa00cc1fe8fce8a674b1c27c8e4108d20ff4723803b080a392c2998e4d091e354434d8e508a673dd488b8e471f7600ec7258e51258e390434d8d5089d70b2c3958ad926591176165930d0c36189c22e8e4a896f38dc0d98b7e895b056c71b42dd817a01b47428e3f0e4e1f4c06e910105da3904729869709d619fa146c1b123e5055e16e8e4909c24c2c14681571c7a0b7472481111c6e49142568e39035a362a256c2dd1c92055c71e92b7004a12b47298e551c9e15f472080131b7e4b5c71944ad85ba39240ab8e3d0c4a4c2c14681111c6e491446481ad1c72004c7e2428da6160b7472481111c6e155c72681571c7a39547278025051a06b40d98e391c8a004c2ef8eb91b7e394c25690231c8247941f09256895b036c559428d85ba39240ab8e3d095a12dc729828d25ae49140ab873f1c7912de0ab8e3d05ba392492286250e7e3954727802d0112392c27a8532895b3954727802d01b612b404485331c9512b60ab8e3d022238dc031924521122b642568e5305d24bb2256c2dd1c924914312824082af3954727815705ca38fc1768e53010e491416f8e41261a044471b806305d639140d987490e8612b406d80bd0ba112b616e8e490b4a16c42568e4a82af395472781111c6e49140818025017a4c2c0ab84b71ca60a3427e80dd0e3606b40d98e391c8a2ccc2e7818103d60f3225bc71f1b7e0b7472492c70f89055e72a8e4f26160b7472481111c6e49142ab8e4d096e05340ab8e530e3e36fc0b18e390bbe25cc72580890c65055e0888e37096e053472a8e4f26160b747248063248a040c14684fd0eb23f4c0ab44b7a616044471b9245020612dc6df80131c7206b438f8e53051a1d0238fc2dd0e3e392225bc1111c6e4c2c9228103096e1d040d993049d7313f4559497389ea25ca25bc2dd1c9211e472a8e4f005a02f404480031c9601d427a85b1096e1cc42e484c10f7e174c2884e55a6160b747248103022238dc0da855b248a218c38d428d805a00ac04380891c7e0a347254d8ba5ae2322146c4f7051a060425f48c9a25a232422c4219843238f23aec72d00f518ae1ce8e3e85bb044471b8063248a040c01682dd09ba13e427984fb1c9e) (q (ReplayFast.packedGroup 6 0x159c4674847a30a1aa2421c84710862bc4476857316cd227e4bd889f1cad2dfe1be8142966b03fc0fa45059dc63b240b18e0083ff07fc2824af389c2144a3cfc04108361e7c04947d780ce1f5a573c2b90c6d007600e905b16fe0ebc1c08808907b2b9c57984151669202618d83f286f7015c13540d38272151c404401d96fe0ebc0d481cb09fa173c68383af05de13f441e801d07e61a7c346401d803a042c069837b1d2a05125bfc2ef039613f41e6817b0ba12ca627e8b288fc313843f04b1f835a07623fbc1630fed1a7e34f8712962f05ac6ae4b138da60ccc198922b25192b4e3ad85fd1ff6008409f4a6581fe3bc2510c431212527b60c18189038a16d24d9c4c51c3d26c672e8ed692f7022c44f8ec3052e3b424b0c08b05262e1a4a6c40908c12526066907691f300ac0178a3322ba1122464c347239521c64a48871024604ac459487191e2048452040c381ee02ba05cc58b0f821f0c3d0876508a6030c05c81d8883f180c03c9287083d21be2448e751562439a42ccc0b16520e8240fc32717b626c2408c10b0309200608581b903091fee07b87f580a202aa3f4c40908c902ee05d8e0d0fd219443258bfa8fd3383460385ff1c1a21ba3ebd29b09de415a3e9d1510c291f162958bde8f531fd440e915124562882153c667054d0d4630a86190da61c441a8443d887a153a3d2c5f315a51e561d58f0700ae3c8a3bcc0f904d90ec61d8822717851dc61d583271e0e0dec80f83ea822b1b5c8b9811502b51d6e0168023027d1d663ac8123024e25323acc97b024229123a1ca0913e214344e7467f900219fc2c0858716cd01b603682ed23d91d065ca881e8e7f13d48f1414d829a39b473182911cd51c8e4d2812115051c7e38883ea8cff20045db88010af62dc233ac6950d323d1a31ec5b9179d18ce1d183ec8c6306e47a2462b8a9e1672313c627122623dc2b1890283e707cc3158e8102da3782315c16702c23742313c627136623b2313c5791021173636386d506e514ce1d79162862b43c418a424980da092225bc2d12141117684d88f888671b7c3f443618e0e343c1e6435d885e15421aac3b322890bae3a7812e85bb072c2e742b98da61b141b842ab89c606dc3ea424f85de47a211ec143179508ee034849b14750866267884e832b03bc10c4157809642420a6c14d1e4e0a5477d414d852e0a4c77c40c981e2421205ec66d09b502ee5898b1f162e2caa019c0550b05004e0748da4802302ec9938e43002239449598e37002636fc05e8e3902c600cc06f80c91c76333c393906d05ae391406280cf18c631841ae83550ff63adc30d911881930044165825d1c8102f601980ff0177390400882cd1c8a0b2c85f8e3c8023004406192b31c6e00cc06f80131b7e02ec71e931f002200cc06480130866040205dc4e11c92004c6df84e309ca393c72986310a65004605d8e3d217e004205dc0bb1c7607ec6a580bb1c76004c6df803905b902ee01980c9002636fc0ab80bb017a1c9c1728e47032a1de456c904d0f56053404380891c7e475c725414d802636fc01992b31c6e0b9472391d101be0184844924d029a393c7ba8e4908f236442314195802636fc05e872705ca391c02d823b002636fc1728e47006603240ab81f9000e00c423183fd1c9102f60088c6318c241b411d8cc503f238fc8d4839505561c4a05dc011256638dc0098dbf01760f3c11e872d017a1d9c71c81ad032a1dba11ec03301be004c6df8073049e000c11e40bd87be390a05dc0110066033405e80bb047a093c393906d079a3314315424f80664acc71b81ad1c7206d472780df002636fc4f6807b1c8e4adc2478e491eea393211ec24f1c824acc71b803301be033c0098dbf00c21f548448d7314ca1c9c56c800700f608f423584510c364c5205dd2b31c6e00cc06f80131b7e02ec82a424fa56638dc01980df002636fc07f863d1c71004672280111c7a093c15c8e4702ae021c71f82090112392c01980c91e0a38ec0078003256638dc0d980df019e004c6df92c702020b648e882eb0e4e1d548938e491b12393c1abc5df12e50bae0098dbf05bb00cc06f911700ed0b660a79051199d0ae6127800f00064acc71b81b30066037c0098dbf0572390407f8e39090a058c8fd80748573093c0448e4b010e38fc01980df002636fc24282b90e5e1cc43c687bf1ca21a6c28982ff09820a3c7c142b980260b946df424fa56638dc0d9803301be004c6df80610faa1c9c12782e51c8d093e9598e370366004c6df803301be03240ab8c6318c2390c1ab8361049238ec01c91171d8d092610091ba80234acc71b8e45036600cc06f80131b7e36849598e371c8a06cc01980df019e004c6df91d102c638e407f8e41049e391c8938e4908f2092400180111a961ada127c03b05ca121476387270022351a019c24f1c9200cc15c84f925a2393a15cc24f1c92004c6df8033256638dc0d98e45057202f403781b51c9e416c69c40338572093c72482d9006638f416580131b7e4c3416e8e47007612147638def01124c4216ec45d1c7e0ae41278e4900de0b640198e3d0596004c6df930d00c202f41fe82dd2112022472584f301ba0ba472982eb0c3637bc256c46b19650bae0198e3d0f4a21c216ec24f1c920bac23082eb049e39242798e4b0112119430d82dc88bb0ae416c80331c7a) (ReplayFast.packedGroup 6 0x42c6c44307860e0c4406e4a1b8dba1b5c50d854109a539be076911e9b8f3d6473b8f691daa371c7a94dcb9b9613142618e6e9b973d342648e70936726cc26184c91b95289e51388a90aea287a469cb1911a615d457d4ae58aea2b92161c3b5058544b6135912104cd44a6135926304cd448607e80828f8b1b443e2463f8da21b5431f4b27a4222c9a88cccad24ba06a2317c1b5020a18ba88bc13b1d01444e05484d48e2f0c6c38b510d83d617a233fc0f9015d006e00d867e9efb006c7be510980364a7272fc01b1cbd14c600d85309b17006c6c5435580360d52729c01b1ca534e600d8d38908f006c4234ccf8036333a139c01b04e5034e00d80d28fa7006c3e94b1380362c4a39fc01b0e7d23e600d88f8944b006c512481f8036207a019c01b00653c1600d8f04849f006c12750f180364802547c01b151d43b600d91508e2f006c38b4f4380363d0a418c01b10610dde00d83768afb006c2be47a980361ea286dc01b2635160e00d858293df006c4f74a3b803628ea196c01b065929c600d8a7093c7006c4f1433780360cda868c01b22b942fe00d922aa16f006c88650ad80364792850c01b2385426e00d91c0a12f006c89450918036452a82dc01b20b53f1e00d8fc69f57006c7d540dd80360372018c01b00613e5e00d8f969c831b7c720508fa552287a842d2a9119d41f687b8372886719b4219504b894e412c91c507b8256403a83bc6df064e2532831c27120650b0e33680a70585412e34a904a9d231064978438b95ea0e2c58c4869803621a2736ce911cd9415e388926497e72fcc0d45055837206640f64ed78ff6068c09f8143021e405a16cc0eb05b1391e1ce818688d31bb42344cdd99ba391a6e3c55b1dad29e600d813714f12b2e565815a936726cc6e3401b870a006a828c3f7083506961fb81a49b5f0e041364ce5875e425a43dcfd319c921860b1815d184520ee83687270d6d01be270845280d319ac8a7401b90f621846d7801b00de01a4250883aa09f18846ed504d88224a1281ec13b0aa140ee1da80a70cda0b1281cc0b700e940a60d881d8a047153c36a834c9c830e9482f4bb58a522ed2715c6d7073e41ba173c2e71c91382e7058e411c55357e33492cc804b00b40128e811abe2f0a810c4c50fb9004e7b48f5909da3d647768ed50026385a80fcdd3192332444c848219042300c9118c16904b2094536500387fa125c06784609d8b1324020846d07ee1c6c8ff841c851b176414646819f063b143404fef89de115a340c4e5059e1a643404fe1874e0e82317c55b0c5d3f5626f84c50a2242b404a4fc58b22154233fcf970a9d189e33f86269cbf1c1436b85318a6214bc0184e5d9ece1a6479d49b19cba26c42648e5e9f07139434c85169ebf03fc1f083209e8f17a40df85e0862b0c540634ddf8dc6377a793cb851e472fd45e6856317413bee2d081289df301dc706803700213bc67d1904506e1272e2b389ca847f03cc241823e9daf36c489090e8851b137c078828d1a553b460e1839b24e13b0e2dc8b048ef70a4c3bd488f8eb2223c09588b69d83139496e4dc39b86004275ccc15183a19046044eb793fe282432089f89d6300dc074816900e53a6604382c921113a464b68b0f0ade2362742c6a909ae03e44014e8186fa46aa73ac38714c10d5636a852b0a5a278c1aa4e6d92da240c5818585176d16be2d78dc90a95200e26b880309a539ae06780d903d9398e27b84b88c7f253431f4e598a5a04fa726c52d1c99395e89186d1190525fe121826a928f0c4c2264895928e22544bf81211491395605d8f649ca7087411480308f1703bc17e878b03b92e2e7298b8b024604845234e5391ee224409588b89ca31c8c4964a9d864a2a72727ce911be63b02726c0a5027d0b5e16b82d31e19392e1158a689c931b2436086cf0daa47da1dec1b70779391e16591bc90df00ec4374e4589da4bd2721c0f12529390623b92609c7f12cc9014e3d81ca418a71dc3ad22d11dbe0d6876e9c7303ac03d4c9989ca3262013c5ff004d169e2c885a69c6f139c94c498f8986263a719c491259d38be33692f69b6313849904b479b622d1a4c5c98b2329387e070904e9c1b00d486d4def82c23ac26dfc5531d310c5e33383168ff7068c3fd4801833220026d2c1c1207134a636186cb0d0e18ec27d870516aa42a4063486d9fde21b24ccc06913312be61998af896a713945a946fd803e34a218bc3ad062d13fe37e84fe9b434abc0a84d919966135a1f1c0f707c5362e02b90029b1304fc0a18059231535ce149908e9ab301541ff84cf088d0ef616d83bc9aa30f643894d4b85d244ea6a3c6c71c5d34ee331868308be4c1a69cc13902662892699c6690862134a687c5952321341e333914e98c7318c0464ccf8cd210ec549928d0da217dc2a78aa32669318e336915683cb0ebc18d81e507e531862518d59094121560df885494a70ed490a46358be649bc31a82ed18c1290e126820e916b290c45a8a5298c313f43464c0b996632425fdc5f319052fc61258a9497df2fc41624bdb8cda4baa5cac6db250114ee28e853a970f199c7ee46458c8a17b485b4b6797de4b02578c12322c92bb60919242916b3e6c45a43938cd60eb4187839292f73cbc73c82931e7d23b660a8c1d0ce6306a37ec8ed0ae21bf2476c8ed0aea160457648ed919a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1034510843f24ce1ad43258ccf0b391ad633184da8c9702a484f8b788c5f1ad4317864b11b62c8c58886e322c122a640e837d064e08bc2e58613069e17d445587d88c97192c5f6850916b1222e2a086d68c33042409f80570c3121c64d0820c8c3318643098721888243b2317c6b50dde0094014866325f225b43f5843f19b207c4317837d16fe1c8443890f7167d21c6041826316f118be87b80250cc61bbc01486b525f21fac66c81f112da18bc117822b02861c845e5925d23b2097c12a80cd01960dbc1e6839d1d522dec43f47218e42192c44588f111664ab447f4721910222a446792ad119918be012866319b218643099129197e091c3178cbb206118be01286630c2632fc30c9129048e1ad44ea87210dde00a497c87eb19b207c44b68143206206042e38ea9041a21c4325862e9147385475481691dd11fae21d918f22451c8630c842b21a11ad637780250cc61bb49608a7f0be6016c2d0896d0d6a2a4c4b3824d04aa314c51246b5804a2d9c01292c10be610ac5ef43419ff614f2012c02506822ffc5df891d0aea49b21a0c8ef16d227dc01286430fd6445c50a8d89242e3d042c885b70d061c8437a857514a2278459d8bc1042a1df4550817b17523e9435a83408e43238c45988a311fe247c10a877d118205ec39089068fd719443218b6911de1fac01289f7142a2ebc57e8f9911a92ebe74a85911e8e39ac1398e950d4e25243484b69804a2ebc50a86f5155f2abc8c08b689c8348a45b684a29107220c5b5857511e12ebe3218025142a2ebc5b58f9911e12ec63838e40975f285432186f5110716042b388fe83ef07dc33288831d090d062f7834092b73eec4ad490f921e3e6c5d848ef9d162ebc75e86e31d16458448e4579921a15e44774ebd9d1600945ff4e8b804a190c745892497a7285437a4ac98b0e15b447f4a77884a28ea3f5c9f70fd60e8c1df8bd28fd727dc01287eb15920f141e38381063a298453b915903d603743538b2909ee438a53bc31d1f4126ae00f80ac8fd727dc3f58dc521d6017a3f5c9f7054e0c7456483c51356009450a87eb0d52199434884fd09ee0c6453b891d22c22faa53bc64314ee3a2e74585750b0e2ec2745d14d178929de46088a3120e238c903891e8fd71bbc4fb802513562b241c082a7063a0f142ce86a91f4219948ac869124aa13ec27e84f71fb629dc3f5849d094202b463d844b08023fcc2da8bf294ef362453b4ac993ee0e0418e8ac8935726ac4fb4d898c86194446a8d399f362bf25dcca5d06dd2bc60ef83ec959f40948be4ac99f420faa547c529227d29b64ec837494b7032c52d4a65849a2892513c6dd0e0a14a436b4a258dba3e5c54746298c521a9a50fc28105790f2e1e483cb01b9224e1b883750792420a317c14311263bac7728ebd1dce18bc7454629a1fa29bc31449d9864e0d6c0ad8109069917e636885f91156152a4e3c0dd21f21a9a455c13d2355221e1fe888890c7440c2a546838cca178442385e88847362c2a7402593ee1bbc4ec8423004a221c43186830ae2289a443c24b0dda271a012c339084627dc4ec80250dde1a0c2b0888709fe1b743e2854b0a921d6c02c8bdf088e1b2c3328a1e910f158412584ff0f8a152c2a48d392381217e2c48b048d07108c8a6885e8c7318e44558575147118e62b3888688471a0c4fb89d9004a108c125863914ca289445d8a5914922bc44a84a6593ee092c4ec802508461a0c186863921223a5452c92a91491293e09081cf1b11287e8c985e91e8e2992341c9f7049618e44ec8025061a108c3418561143e28942bf4a1fa12217a2341c9f7049618e44ec80250846287c3418a259e823a548ca8c24943f27dc125863913b2009418690911d2a1a0e8a6890515122dca31cc68308be18e24ecc24b0dda0e0418e82a7218648f402689d923c646dc02f823693b301341c0824b0dda24e48ab91e3046d271e193837d23ad218e50f8651149d108e12586ed064e0df4512837523a20dc2012c42310c64b4c0128a5890c729b4012c02506fa28948b2442388462b249698ace90bf2efc3288b048847108c40bc817138e2ee240bc56d102d108e4fb8423229a24145dc886310be1a4c4ec51698a5245a28f1c02b06620dc48c28374a3af28941b88375158a071c85a892aa3a3071c18683cca387109401849d983aa2762886d10d01b906260858188a3832f7c1fe8c1093ef27dc8e0864d179d47064fb864d229a15d449751bd89fa0b8c06e51bb8daa29c48a9c43722a527664ec85dd07ae0f540db84e3252146be7cd8b6ea35704d40184b9383d60e0418d83f08c670efc3194aaf8aea159c4774a7794ee2e4c48e8a9d155d46a62ba891c95cf1bb457351958b220c46188917e95cf0b841718ae6a323171479a442388462eba012c6ed07660c9c012837d04962ce28c2c3c702b545ae24d854ea2d31b74382928f1aa528fe1df8381147d0dee1bd813e95ff0b341554a25997608b41d883a50dbe0cbc38386ed04960dd437e8869144a2bfa8b2c24b0dda0c9c8b1d0ff06e9455e1938dc522ae45760848374a2af278c7834baf975e3e6c486515183d620228a7c10b0281452e1948387105d45161d5916aa23f0d542a54fb1861e3ec49644fa7807215727a6c1d3248539c636e8fa69b1322340cb49898822046c4c44b019656235c7cd8b008623) (ReplayFast.packedGroup 6 0x22fa3f0c0e90fc1070e0e18e4687330b847af42e787320b9a4fdc52b13f5034e2a180d295ef137c941441f8072107a40fc6df103d0d2e193834a8477013c11d4acf859e3b024b0c2f112c123e601088f8954303bc97040c98362032249bc0ef126d295e2488a569247220c49149ef89c23ed245fc1b1117d23364f788cc921b3d4c2368f5886ab04ec846838706aa39d448646f5870e381c09e914b061e2a8485286f4958b17442f04abb8cce4382550c82f044e099492e8083244a03347244a93951e2a2625c80d902912a1602c844a93b3036456746f5844e1bd491248c189fe167c7b2463f8daa14b429589e3069d0d561aa89fb118118a652292128bf33f6c0f780fb0c5209b221ec5911d2a222c2f08e6b18490d865ba8266869310bc2d0432d8bf20cb20e3c3270dda0df4125837106ea071c1a4432d864e1bb41be824b06e20dd40e38025065a0d261d589d8865b0c9c376837d04960dc41ba81c7065a0e944ec432d864e1bb41be824b06e20dd40e383610dbe42d456283cd01b60bbc19689d90c7e0d2437b86ef0ac2152c27f432d86fa45b441c826486570cac455843d065917e601286ef0bf20c9c376837d04960dc41ba81c713b20eac1d283b3158a0f3485a81ed05de48f499284991eca29f62b085e90c4d29e6313859d1ec9297e91a849e8bf317e41c386ed064e092c6e2837106ea04d48c24a51870e0eac36a852d0a5621a2522c437084a22ac7cb8df88bf300942fc86f69483009437b45f98ac21bb4193824b06fa0dc41ba81c706c245242fd85f89453009437949cb84560c3c13742818216270a08cc70902321b5a122c245050124361c38ce50a662304187802d0cde41648b7490185624692445c591231646347c8888b084a12e211ac2350f490a06140820e8fd7272c5b785811201161e33487ea8adb15b42c38a5e8adb23f42b6890c944b484c72c8fc4943b10d453449f7885e136a4f0c43712f3015c2a84971827e00c4212801a92d7008410e8d36923f190c47e4907a4aa2e32478c665085e256c50745798e82190c499857891df3b440e181490699235609d911e91832334116821f1181233e3778626919b0ecc8608353026e0cb2460c3b314f20cb41a6468181e61a0245bc329074a32ec89d83a09167015c01844238876108a445ca8f22fd20d633690e0903b2ccc2f246fb906a11dc2418e1c8deb497413746e992d62f62329c1430021191e2098b4e8c6b1b6c306888a8acf0ae4565453d85c609b229cc53d0281147681685e086b317cc93783fd12cd0d46137835904d1056618f844c804b00940ac851d0a72159c21a8351022a2854374864714a23e64459462f886a18d22b3c5390a3a05640128567150a194c514456786fa08bc8b683510c5e151c72b4351845e0d4229cc51d02b2009437a8435022a14e430c85670a911bd637a86e90ca6191c28e80250df610b46028d388df71bd437486530c8e34e4012851d02b2092c4d187c51a52288c8af854e8deb1ba43238159004a1bd408a89248deb1ba432988da8dd3056437d86e90dea15d45e744238cd2357c849813308451bee0ac892e8c6b164490986190acf14ac29682208a3b147431a8159004a159c32386530df620741be83271ee23e6c5b5481d9482045450e46fb8a3a00942c0881d0ace191c31a8a7d0ace18d4329802502b204548474567804a159c1be8327045e45b4860923b0e22172c02c914e8acf056431a8a848a3b056437d851d11ea191c478451d8df6009431a85670c8e22cc44188ff06fa08bc8b6851d265d1bee31a8159004a1bb412589a3022a49bc69484fb20ee1bec522865314391bee0128159022a23040ac802513461bb4125926f09f634a483b88b70c6b233437d8647119e220c31a48cf919a1bec3298159004a04545448af6919b233c37d864711e2194c0ac8025022a2332467c6fb118228548a0864711fd23060ac8025118204564d1824b1a520f0408a48c18ca6421237dc6fb02b246bc2b346fb9512159e0ac88f502b21bec2b389008df7056437d48a98a6216d240ec37d045e45b491d811b0e222aec29f47458702192e1878ce48c6b25e45cc462f91521c445e142218462088401841158be61bb436d926f0c6e117c08a44cb8cb617a426585e48c331854368854886a318541a8854d8bea17dc45541158dda0344854811489973dd431a443f92e213f42654159804a198c21f854d0d521a8458982ad02b228544b884fd2555056618f86630f521bb453f8d3b049609740ac80dc8a9b15343778025005210fc33186a90d42336418f86190547036427e82a28c33198c4b8866315263012211ca930db6184436886cb0d8a108a0acc15906e9153601286ef0a9a285427f86f48a9b1bb496085f304962d9c2158966887f0094331862f103a1ea400f843f086a3e5c2a681330a9d153621f862f004a198c3d4801f103a3e5c21a864b0b9618642a6856119fe2f4a325c43f0c5e00945898cff086a14e4325443f887e1a16377862717a5192e53484a304c2198c3088a6909461b1434245398ac22f4a21fc62f004a198c3d4801f103a1bbc21f8b130db648c43768a7f0be634ec12584111cbe0844325822f24a21d14511851b0c4e14e47ca8a488e8b1d1422646b58dca2dca325c49704aa49ba21fc66308621034269843f1f76127221fc4310cc6)) (q (ReplayFast.packedGroup 6 0x57c4d84b1b884a22aa44fc7eb13a51dc649889a7141a2b8c0e787708ee7227c0af8dc0826f167c09b450f8a961b1c3b9435386a6143c6eb4b0fa3c21a82576c04f042e020a575cf4703da17a2562c13d1e852a362a390ab0bd12766556827713f120f642789d91fe910262048fcf10c9100641e840094db0844303440f8d8e1b142074a51807239ba522c0cd019e1a3a496c60b18112446171832091df2e8c96a8b9e882723bc2098b90901b21045ce8b5d101a2f2220bcbf917a22d9458d8ba48827104c20b8b5091df105420b8b368a8b3e342a248e593f6373c25a8ff48a772f445d2853b134d235e0e881cf159918a6320892c88533e5c314432b88520caa094c129151d2356337910e919b035c0658320904348448698c0c903f24a448488c51236239c90388a48a7319044ff43ab982e4844603438791da3daa09dc5390469017e6e283ab070e04ec8a8805f026214cc0f483bf078e0f1406e85e50b8a2cf202fcf070276087c02f8bbe8ee32d945d28aed134d17e62fc8a0c80bf017c5228a51242504ee6e283ab070e04ec8ac8e1b077e43aa113cc1b16ca2e947128c088277089c09d900d0b3a189c3b88025103d1ba62e386e8903f0e1c5b98809a01a2cea3cac24710451dc61138387201a04ec53c464f97720fc2113c771077e3c1c113821f070e12bc128864e8ee30e1c78383ab11de0fb41b7825121d60fc21f6ca5d07d91bd60128eb88dd310ac7b146478c8e2832327c3f11dbe2a9c1434647934e2dac9218b648bf323b44bd45939c2e3bb40b18ed48a7314e42c986410dd1164e5ee85b9178914e65f6864117d510ae5fc8be50b722f42200c647171d0e264fc864f14110d560d68d5718510d4e72781691d0d04de09b848d0a710d3682d86a4838f4a848ea8eb2826f14e4240848f1c4501b6016844880bf01b41c3805f07562fdc1a9406d870e017c03683ab026e42ac404808280bf40341aa838900da071c2c9838700be10ac466405f875601b40e38593070e0d347fe856b18a63c1c02d805f089200b4200881f1ca90d3609d834c8b27071c0368f2511aa110a0e3c3ab247601b47fe806d207a13fc02f8539038e02ec5e745398a72120c5e0454596562ba42868b0e86ab01b42cf83550b41017e0368dc50332017a036c38700d9143e6f98dea8697235c465850d11a101b61a583ab00da2a0418d80fb07e512be1df8377a1ee0dba1a2c50f1222142c46f406d80da3c1a100cb791c0101b6100834b0bf21bd41d586df1b8a1e54193813511ca01b42a28547068a0ddc2239145063a100c5a386d706d609b21a2c665221e12ba036c2010bf20eac37a8dc511ca2e9c02f831d22a22dcc0f1826d0d4e478403686fb1b962baa100c2010696371409a834506ef10b47d54345869608046e28545026a1bd42fc805b068a461c10f83771e0a20646e78b730176316c8b7866f085217a42f08fcf18490d162a38dc484030d2c2fc85930a921b1c29586d10d9a462c1d59023068a04d409e86df228e1dc410083c71f9e2b121bbc2870516033406b80db06ed164e1a583ab0bf2408c37a88e5045e164c1d590230ba61b7c5368cb309aa19bc920916f221e2d0c62d8c47184230dc62788210082120c0738a8d1fa929b62e983ab0df62ffc53680bb0d0e2cb47c38f7b1cfa38d426484e10082496a5ffc251194a0fcc40c90ea91cb427c6b345f99e0e0d2c472900d0b42017c8a2831d154e3f6c0de8a510d4e152c34883450bf123961a58c0517fe40342b5822f017623947188bcf13aa380a602d23d04a229b22b5c56b1cd91bd637a834a97ff40342d04bcf9cda1a1c5968f8a91cb462c472856b179d23967368b110b8e3e22287c5090a1e23922b5c96d0ad52fde12f91b707e52f8e78c81671d912f665ec861f0c423d6a5eccf150c3a3c7a5bcc4791e290d2e1d58b7906962f6402f838721560d4a5ecc34b16f20e1c92745399ef21244710434b96f20eac1a58261236e45621a5c38717b20e2427f8c5316f20eac36f9145063a08bc116826d1b8a0d2c91e836b1ff614e25ecd00d0b3d2de65bc86ef09fe167c01283871ec92f3e7bc8bc1890a38c25dfcdc50f2a453a5dbc02d00460502553c0cd01ae07ba150c2a1154d29b61d583270dda0dc41e383270dda29b2588cb0b1d862c425d7c037006a0042596ce0916591bee37d8e0a9753311c2368c4a971b2e3424884831c212e3670b84851ea52a068ec8083027a0d4a2c2ca8117190d36214834c8ad72ea42c2856b12052ea64898573176d0cae1958868973319a48704b8d9c2e11e47ac4235846a2fda4fed08b13f92de65bc8561071213fa5bcc387201a167c59d8b7387560c9c3768771078e092c5364b6f8cda1ff25b5c93117f207444d34b6981763db231ec50916c108d631e8be2844b10d411a865b068e089259dc8ed16752436540890c96cf3d0424e8f47204d279e453857513cd2d668d48bbe91fb16242b888fc895f12bc2f04349a2fe0d248be4225844a006a31ac6350a95287e01783131ca6199c1d38a1e869b0cac1a64b4f8dca28a259fc8dd0ae2232a47acfcb0419223e09c813321d91d66447875911e92cee3438f669293252484b4ae7845e28822a6cc830a9a482a195c6d506550b7e16f8ae6964703cc7c14b1381c235ca52bc46b14ad2bf6385905693df03c44f748bf81e2) (q (ReplayFast.packedGroup 6 0x32ec09e83a5065220bc0c089e3045e05fc5a0811b065a017c6708309032e07c410783850e16224477d85a108ba0c6452d8a80841f04a41be813d19760e94194882f045e23520cbc37d025232ec194882f027a0e940c08309079205fc5a089e3045e08b410f8707065a017c36f8429032e083c7c88859138d083e3838b470302151c44e840f06d612d488e85e504e642ac13641978d0e19bc6c688ed16d104f6094837d1976087c194882f16820e9459b4129870a0cb436f81970e0a0c9c09e8129103e0ec402f87708253065c09e86c7041e04a45db420f951244fa094c13d032e0cb41d8811b0252222c323413d8252065c1be8327065a402c8b68211045e04f446b8ad722c60df4805916d065a08441178197025204f446b8ad711fa1b1c1be916d045e065c094813d065a0ec4805805f2062035c06d8183005a12e42da82dd087e230450688ed0dea2b7460e413d865a017c294863f0a9e37e424d81f121fe04d65e5893082530e14196812909fe167c09a8443071604f408d8bb708ca3dcc29f8b71172e114457a413d82520df41d8832d026a0e2c221859f09fe45b41088b43101a21b479841358252065c382837d064e08bc91d834f0e2222bc1074129832e017c1be83b1065a2d1c20b80b1027a2a3c09a81291df6151c549802f096a0a2c1518211063e10b4123825504a21a4435386fb01762c9a216c547151a0334041890d165d0c7e5a8899513f22ef45fe886d1632023c2288e6885470df409e832d00be2f0c896824705460c7a09ac13d026a065c117923b152610b44d94417832e14a41be916d0a9e08bc209c83d1c0a373a18fcb65165e142c60e429d886a18620cbc38500be0cb41d881970ee1083e30b86c50b95065e19683b1053a046c09e8197043e083c2148646841f0cb40cb822f041d065e14e832d0762046c02f8bc3032e10fc323420f841e3022151c711063e0a8c8ad420f96ca2cbc3228c14832f0df414e813d065a0ec408d832700be083c0cb8413119a10a2209cc09023602c40cb88ed0d0e02ec89688d31e1639f465285471e723dec14a8601140a273c90689e8841f017c5e18711027a04d419683b102360c9c3d490ed0c2e151c37188d30486083c21585c703e215ac21e88b7208a2c5214ec38506fa0ec48b6822f0422402c02f832d1042242421f841705390e2e209838a92130df48b6832d045e08b410f8211003610444948c0885470a8c348482186fa45b41178211065a208446bc90f1811208602f832d06fa0ec48b6822f11ae23b4343822d043e084400d8821085210ac2e381f112122de47794821882202ec49643ab90420eaa4d9c71121da185a492cbbd172246745f4429d96a226544fc886d0539243e4948b2121a6305c5b08e25174121b64ec8c02903f2a4c9248a8e832f207c46b8b79124a243c0cb808f16c22d5c54b85f116b9172e91d87110dbe21b42e5499d8ad22e424c3cb91177a482448d49298c1221042f68c0c9213239c481890912262714494492596f226144c68ac1130d243e4f289e913e2231e4f993029123224446348c191822b7a448c8a511ce22447a689128af72e442bd8be8920f1fec2f448d795be2b444d98ad4887b10f44e048c195a22b5455f8e91158510f64af8abf11ae490a1a5c43722f90cb61d8832c81ab03547448ded02be3aea1a2c34506950cb6196843d120e0094377837d045e153457388c0920f10f491d87110b9610f4117837d22da016419390c1229e10f4117837d22da32ec08d83272182017c2168547086a2a4c012892511a72bac2f0482b8072118a371c42d1155182e6e18e92887b0cb41be86e3087a285419383a51976087c5a0810b045a00c410880251056275c7cb8b3706121c2c378856111a61524208860a913b49245b58b2915b51c2e10f890716360f2c25a845b0632127c82d8bba8c7f18fc2a5431f863e2d2221ecbd306fa20ac2b0805f13ae243c21e88d3004a1c2c10f822d1f2e2272385cbd306fa20ac2b0805f13ae243c21e88d3004a1c2c363889d8a9210449429239113a2c72487cbd3004a15b448785ed14da20ac5e98561121e15b4012870b0d8e41342a4470b97861c2c415837d22da04d45e9832716721584121837d064e26748b6482b804a2b241088a150de220ac9088aae887f1c4421f4ad784a23e82564cbc30e220c9c1be90c1004a1b8c02f843f142a233c378443f887e1a824b6c02514f124964b68924958b126c2a54a8da06223f687f836e8dc72a34116821f042229043718561004a3e5c2a592e708222c6c30588d38dde23f44694a8d80be0df41938cbb119a0df452085610dc6275c8b68cbb027a04d4564805f158a2c6c4b6912d151a091c137832116661782564c5292316373c1ff85831526090c217912c921f2b24487499d826a04f436f80310efe2b12371c32d0dc523361218267116f23345ba90b50572083a3f5c0250f2b285437946e394821bbc55787eb12461b8c8b34309864e0e9465d821f06121e5445b49258de21b8c4ce892515ae073c0c84aeb96662baa5bcc1d5039e26325b9c4fd0bc12dae2f283191cd64ce25a3d189203a0c6259bc3091021235e46388d712bd2bbe33289f695b70c642e282730d4d0c2606b8287061126ce56d8aef138114ee5e88931174a15a429d89308537023c14d49b182ea03720e3c1c71366) (ReplayFast.packedGroup 6 0x99a3d2d0f71ba91e5685484fd09ee16d40bc815b1a8d089e0f5881c83ef0efc6fb840e813b10bc0bd81f704860dbc1e283c7069e067c04e82268f17339431c91910e2d18e61d783c715e10d2e09c834a8767339429981e506160f1c1d9841689671b4436a914683ef45f42948aa3026600c425981f70c7213523a0ce95108e3d02287c7c50dda196c125850f0e82152437b8b3900620ff475a477184961bb400f807f086e2ce413586d510151bde19981090ded1d0600f88630daa2ce231eca830c8229ea2a2c54517ea18f4595470b943e00c237dc6fb250a27fa37dd297250a29ea37bc24b0d611b8e8bf917d0b4210dc212849b12fe00c2362c057046d04a609486b08d6b090c10e82668d5b44a4135912d0096153a355c1e31e6515c67cb85708d3b3f8c17e468581ae0364348405d814208a403f84370272017232dc02b0662090c59c464794ee3d0a322d0171cb20d7205ec42f202e0d7472680bc8c7f42c403d409d8102027231cc4d1127516062c08f648c331b0c86e409d813a0c6c0804417882e062a30bc42f1e8216449098fc50bd2102c68984d48c0b1eb469544278b22109a2fdc0571aca04fa2e5cd9b1efd10fe02f843e8b671ca403c443f823210fc02f85b30b9600942fd86018dee18144c492fa8bf700941cb8a2c8b97017c2d980250c0a172c2fd92fb02561bcc3728b308bf728ac9548a2c8b9725144b492fb0a6e1bda2d9c05f0b66009445a85cb004a48e437986f708221ab4372856123163e7452545cb8b9648e22d9c0250c0a4bec208811b0b66009430284190d6a1bca2e5c6f308321b9451c430994820c2440b42bb861e0eb4414826f04ce1c7c6e982bb077e42922bac31d0d4e3d043548b290e3d0c261848f07023210fe4588997123a2d644a1443d8702092c5f883c321950c260128309061e10f2184c309004a3c1c2e5843f2272250445389e7128510fe1c08591015e26dc45d8a59087e15d473945cb804a053437b45c58b021bda184c0251e0e0c2418790c3142a15fc37843098b8a0c221d5cdf722a225ac1d54309949228dc18488ba8b8b44e497d89df025625022c4c7f125fa1d622c0c867155e44e431c45718a96218c8308548848b17ec122454d944e286a069c13301a514fe02f8d528a77126c88c45319b2a38aa28fc4710fad132e0788974866b0fe457b4245866a091222ec0511dad107e245841e8477109411d44138352042c59e43b3a32226c2058c52911160cac20983b2815f48a406180b1015e45f440e443f92a2023c51b4427a3162d9a1d8c2cf0a3d04663f5884b02310d667d4835882331fac3768a7f0be604641d8865b0496268c31d91b3092e244413443b186b21faa1bec58311510c7e86585e2853b0cbc8aa424d81ce3f520a6c14d0aea15c446d414d90be241208cc37d063e05342f9865b0f4a4a94376912f053a023412690450762109c36d8a71023242fa126c4270dda17cc36d8a71023242fc87b824d06f10a763768a7f03d2132a0a6c37d053a05321a7d0eb22f90ae6368888f0a9d053618f837d0702053466b83930f060d3c15c414d863e009422e83c5077e0f1c66c814d05e20c6c214843f0ded10a606e8f350b8a10a20a6c45d077e41141c0831f004a1bbc1378ce516da053444d86f688bb0c7c1c085330d0910fe3a08b85087e1a7218fc37d063e0a76520856105390c7e520831f119d10fe477867326610c7e1be8a410ac20a741be8a410ac210fc66c83bf004a0c7c2f986ed099644bc72083e1208a0534433431f9482336418f443f948215841be829d0a620c3c02f8531004a19fc22e8b750702050c5ea843e8a630e041f5871f0746184c87f8cbe88bb20644c98ca500560e0454a86330376208a21fc87f1d590df621f82f11482009418e835906fa255434e850b165910fe012843d870242f43ca443987460efc1f781e3176a152c4318848885b007c09c8bf288532cf420bc9ab05010d66376824b06b2196a207c3bf103232941bb43c983760dba1d9c32b22f90ec61988a4285734294897878320ca0ae21d5c3bf20c90e961e190cb06dd0a06140818a86ff171c7b18f571c2a11e4588437d967e1624572434f8872109c86d42f7861e0bda196c0fd05890cae3ad8a9286530b341e8878a863f0ca42c0831e8653220c6ef892e863f220c6ef8ba2861348642c086ab0de10a8e0da8da0845f48846e3422d96a22f5c2538c02844f135425880dc840f081c770421f80a62402098c1971e8104a60848b3880bf017c1be824b064e43dc358405f86fe04c40948bb100bd04c602f83a506fa402c08d923b076204a41968131222e009c4c341318252017c1d28bc3043e0df480583b106522cdc1168531021621a425985b5065a23b4343923b176e0cac0988a5b222504c62148b6880bf04a402f83b3065a48ec5e182110262089a0fbc4b3033e135a098c6651d0204c41d98bc3064e0df4402822f0d862ce202fc05f02520ec40fb422f84a2464a02fc05f065a14ea02fc05f042204a4117832d044d06266dd90e080bf04a4151832706fa0ec402f81891c7e2334455418983120a8a117c22f0a990a8e1be832d22da0844117822798121bd41d5420f95da09a2094c3850251065e4098c60825304a419683b32476445c5e18211044d04f614989c8825304a41be8cbb045a2d048a7837d0252)))) (q (q (ReplayFast.packedGroup 6 0x92c1e381eb0e2e07dc6ea85e509fa2a920fbc3810162071c8cb824b01c60f1c0f583d902b6007c37e912c83d70e0491e41c78162092c071806b070207ac1f0892a8163038c1df83c700d640341c080b1232e07dc92e81c7063a0c6c12f80bb01063bb473b8021003e012c7fb815b1d5a2f5488a8ed4838f07dc0e38381232e0efc1f98fa124ba02ec4958f1d04ce3cf40678a45072a119c7b68f2d24423bdc34c89fd0fb507de0e383bf078e0e04136831d0e2e02ec26e8f1d04d6385c776806523be03a47968087198a0b4456c9089035a43dc76a41c78702465c1df83c5079e0da47d181c724ba096412a871103ee085c41441f7817639dc7768f2d06223cf476a8f010592018c0d688c2838f0e041b485d3038e0f3c18e825101763bb470b8ed50b263c040748039035a0f920e3c3bf0702465c7d1836904861c440e38b491051071e05d826f0b26406491088a68163038c035838103d60f8449580e300d607ac0f483bf0162020c00f8eee81873cf47808e77052e371a058c06b01c60f1c1e281eb01ba0e0480681e907c20f6c12180b101862dcc35340c39caa13fc13781f7045220d42b840b181c60efc1b4836b06ca090c1ed83e100d607ac0f483c7078a40341c0859f0bbe29cc3f4826520be2e1c06180b1208a09bc2c286a70b9608dc4ae822f00ae009457481c711b1099605d826f1ed2161476a8f590422156c57d92371605038e03580e30bd201ac1c081e304ca1bb41258bf10786056a132c06b03c6038c5c9900d070209948558083003e056c1b785cd048e09642a580dd0e3e13fc5b991791ca9099603581e301c60e046fb8533201a099418e8e5509fe103c2d785e084cb0e046fb8b930e3e0c2c1b7826502b60ef6015801f046d0c2e1c08243048e03745b986a103ef395427f826f046e3dfc4bc40e380d6403407181f70dda10f42f241f787020fc4185831d0c66167c6fb8b9301763bb418881f723b209644f586ac83ef0e047a581f706ed0c4626e84670d1e3d642778f6c83ef06bc18840e3a01a167c36e806b17260e040f185df03ee038c376824b0ace2fc20fbd0ab010632b400f867e81c701ac0f183811bee4034071831d0e2e0f9c05d84dd1e963da40db831703ee0c4218bc36f04d61bf40ad43119c2e01840768fa304a23cb4780808705a64b7c01c872b08c649647ac89d51719038e03583811bee14cc5c9900d079e0fac1d18fa101763d2c79e892b04de3da470b82cd01d63e8c02981b709c601847969221010e40da035d00d070216842b580e3031a0ebc18883c7077e0c5c72a861b0dda092c32d806b077a497440686b1066606a42878ff2877b0e04774865d1e3238541de80e9061e2d6c38b8f2909ba12da32ec1ad21ee3b4a1dec3af07e501ae1c08f19077e0f141e783e11e760b2c1208ad90f120ef492e91b700d50ef678c8f3b0596385413280eb05fa0a3c8ee901916f50c5e1e383c5075e06341c083cf063a45640f28f3b01ba0ef470a925d236e39cc77e831719a21a741648f28877b3cec3498d7d079e03ac1de8f290d3a0a3c68386670cba0c1422190a725b61e1c7a78e731eba428c888469d877e41121dec0eb031a404c3c390a316260dfe0cd8e7286230e043fb8e1b1ca9038e806856b0b420e041e7831124ba39cc1de83c5078e0efc7a28ee901c60dfc30d86ed0496196c78c8785051e0c3c79d82cb0d391e161c083cf050a3ca484a8ad90f1238f479d825f1dfa3d9414a802503a10dfe2d0856b1e8a395418e837e877b0e042b585a124ba39cc3fb8e550d260c7479d80e507790c46806856b0b420e0441e8e55063a0c441bfc71120350c462d0856b1fb6119c1bf83110286225475443bd9e760f3c7a483f1059a2a9c7ed885506063d8c3c28791077a1a447b3483d87021bb41258a3f0cb61fdc41e8f2925d23fda41ec7f7078e0e041258f19147e38541e78cc515b241b43c48727107a3ba475881491d5120f688381ef01ee3cec71e8e728fef43dc5f846f18ac23ff4313456d8ada1bc2308c3b517dd0ae621a82b90c21001685780050fed08ce36882331f2d19ae13884d8845b300c116922e875719ac1d6830f07560e4a417c66b04561b6c1c98fb121663f72378d3290de11bae82d86eb1f8d20a61a685e48cff44142e6854e88633eec18c440d881a10c21d9c1e90c660ebc2998385076510a631783c10be6339429981e51a4e18e4207830b08510f0636d83c08be740345c58143086228344d38b65011e00444c8867f267a09ba228cf21174110c669986690862256a1d9c3b311da48cc5cc428b870a1a34334843b081e1f5c4df846511da1a1c1458b2f17a2305455e84511e6d0f0637683c1049617cc4d18d29228d045608a840f103d208637683c119ee092c2f987092291207e476857798362af42bb8c1480a7014c4a5468d8be6268c1258c1109f6207c185868c903f092c2f986ed0db6268c6948af9182213ec85e822107fa1844854871e8e431c8415c481d865e41f2405c2371efe202a216c237203210b22c1c58309ad04a6376812887db0fb41b748199f3e303a198c6d506620ccc431854b0c8e04fa409c0111b860a5c74e480d99c206a229cc539141120165658ffb02b51f5e3ad89fa8f8b45ac2a541d193e222940e8893e8e231c441f946fb8822017c2ff86f50df514fe8a986dd0a7e) (q (ReplayFast.packedGroup 6 0x2e2c754892302720c7412889d31d5a3a5c32080eb029326745de413987023aa480686ab0e3e3a8488686a916e6274c34c8eae813b158452083810a66092c8068b8b1ba2027418e86f51d59027603083811d46327c6fb8b93048e174c23586ab0e3e0fc475080dd2482177c26e8fa31d563a7c0db808710b63ab203ec381000a174c035900d08d61b742c88ffd066201f404e807b0252218c2ba813f02120dbc1e283c71d2a44341f08f4116e613e409888ed004a3c7479e8ef70d0104c679f8f1f1eda02fc7ad409d870201ac00285911ffa01f48068247049615d404e807f04b2095432286ab0872241c15d8309221a3e8c5b985f8813b0014035824b0b2204c203ecdf91f8a1b1c29684370cb625c2002c00500fa0274061c10b1fe502c606986e8813b0e04035900d00fa16743138ea9000a01fc058809d061e0c7412f8efd1eca009409c8c0881630e0480686270b3a02c46be86ed1272092c32d8a710f4a397a04ec38100d6403403e859d000a020404e8377078a0f1c06e80c3268a0a9c353826718de13ec24e40c3a01a189c1c0859d0186034e0128f6481870e04313859d167502c62e38f6311e620940938b7d106e2e2204ec38100d6403403e859d0c4e3aa46be800500fe090c12a8f65004a2e2c04e836506d61ba40bc8e5f081200c4201849c813b063431383810b3a3bf479d83cf1e920fc41668cd106fd01f6035800500fe0e0404e8939049629c4094807c813b1b740358005070201f4058830f063a096425790f706de35440c38133013902c61c0806b000a01f406184af02920ebc05890eb22b102c61c0806b000a020403e81490266030c133864f078e33846ea83c501ba12bc03f80b10d6a394c323845b01a612d459e40b18292030c1c0806b000a403436e807b04ce01f432783c7078a12bc29f91dd0dc202c43ca819f0fd617e2058ca2901610526061838100d6001403e864f078e12bc0a440c3870201ac002808100fa1b7403f8243048e09547cb8173078e0efc1b2836b06d2037436b8ad3075e04cc11d8031081249248528177201a0e049a291590d4e1fec1a784fd0186009421589a916c905de0c6900d07020f3c343819f02ee07463f588ec82ef3cfc7978e791e060b24668417387020fc40cc83810c620fc203ec6dd00fe004c121807b0f89004e7cb8ac500350016035900d08d60e0400286ed049648f432d830f063a09ac36282370ee205da002c06b201a11ac1c083cf00260c7403e81730c4e167470a8177028606340be83c707c2338477480051da505f657e83ec82ef189c2ce8e15079e3aa401b837707c23ba4451865d03ae06342c48b8a82e70e0403e84af00260c74187806b0dba01ec0b98177078e33840be81331ce202760e8809d0cdd07461e3818a82fb17ec135417787020dbc67081090c720e041bd417386360c3c1c08173075e05f41f081df062d05ce187838101c60f1c13581830056202a071c38106ed01f6009831d061e40341c0825100fa046c07186270b3a3d9477e8025124a04e629c82150c79038e03e8013048601ac0bb80e302e604e2071c38101c505de03e801304a2090c187806b1f4605dc1c08639027304e43238547026600c438b845b093d061e1e3814882ef0c6c187902f201a0c7487587eb07021bd47768bd503a101f60098251061e40341c0807d0c4e16747b28efd004a03ac87b81f281d745d4452407d8026090c035838100fa0efc40e86c701c605dc2a791532385038e8b8863280fb004c128831b063a0c3c035900d070201f41e383d907c20da40be8bcb030e45f41a4843f0df6246a03ec013061e3e8c128831b063a01ac806846b070201f41d7817d03be1c5c07584dd01c505f60d488191bfe153a075c1790dc5038e2e381c7004a3d2c70b8f691e5a3c0475681b7010e0b4c021925880fb004c128831d201a0e048b8807d01c605f437140e38702171c05880251dda385c7b48ead02d223ca058c381038d01f60098251061e45c48068381030e43dc1a48529179610fc452891b170222e2009c381002609b203dc6c70965004e03e83bf00d640342358381079e0da400986270b3a3854769807b0286063487580051dd101ee70a8f3b01d63b4c05881f3018206d403d8f630e5e0b7427e878d1cba0c0a009c07d06d60d94121806b0dba004c0f581390266191c20480e283d70e04009807d0dba0dac121875b04de1b141a08e5281c7151c24f401380fa01ac1c080e30dba0efc1b4836b06ca0f1c8068bcb03d620642a7854b04de125412481791262171c012801283d70e045e58187144e17ac137821112620094303856c81c701f41df90eb01c5071e34385c708560e1a071c07d07b61b741b5836504860efc035838101c6071c02e8f9700361b5c21285fc838f090c1c0826f22d210b2071c6dd1fb621941378c61093e1504212820680fb0e04136838107e2403487b807d0c4e16747a48f3b1da606cc0588199028502c67698e1503e63aa4344810523f501f603e83ad07021c7c870407d870243dc2e68243101609ba035c38101c60f1c058824b03d601ac18d8083003e008c0ad8dd517bd01ae0f580e3070202c41df806b038e092c1e3900d03ee1ac46a38c1907023394495833300fa089c538813f11c907de1c091970dda196c0ad801f046e430a0f5c0e3070202c4376806b038e) (ReplayFast.packedGroup 6 0x3c7424191271e250cc678a84771e390cae86381ad063743dc7644317831a042c3f743119a963c32185c50502d2433c74d43099c023b8c181ce1f0a0a0b660b482d885fb141416ccce11d350b4e2818e9a85a332dc65a871285770e0434642a79e120a9c71d868705ed0a2e1aa8c2c85030edc418427987aa0f4c0e682f1233e260c81d42658e421852124c381232d08f62a38be6846318f453a422f8ee6204c30540d581aa37641488ddc810f021c833422998f20072113c67b0955085e34a8512840f16942e341ff806229c450341f780be011a0f9c10505b107ae37986e51609077e7c986f283af0e1458041b788f2061a0c5c1050f65061e5d7807482fb0b2c96141778c8210720b9c0c3035104f6101805f046d04e63659130826332cc4ea84d2822b085442040eb8b220d72071c4c91f661c6a069c4df0986331a058c46d15e502be07990351ad60a3c2608b6c813b0e6c8df407d8eaa1e842ad84ed12ee1be2036c01f00d901ee2338465019e26b2035c75b027e29c48ae40478702010c023806b19b20f0403e87eb00f501f61c0864b1c5e0eaa03dc38100f901ae0358cd90702403453c80250b3a189c1e08b3a80d70e0421a882119ae0272029cb4306c1011e0218cd90702011c021868d0fd5011e0218cd90702010c36d804700f601ac80680af00a6174c34686ad23b2097c0678a4508ce23b409840af8b3e13fc7fe814317163aa2035d00d0b4215ac66c900d07021a3459d40538702010c02384af201a014c417826d04d60c7418d82310d1a0ecc054828b00d61d6c232832b0d0e23b425e8e191e3e3db473c8f5b1ec218844de406b8db601ec2a7860f1aa20dda023c0430702090c125804704b20954057807f14421fac058806b19ca0eac2f9406b849640341c086270b3a01ac1538b3a80d7336403540b1886a006c08587d2815f092c92e8959194a0e044ac840f201a1fac66c868711da2af479740478086011c1c089cb0496027666c87eb00d740341c08114808f011c021900d070201ac2cf84ff02863ff4014896d0702092c404406b84961fac1258043201a0e04029882f00d600a41d9406b8702010c417840f1f464034023824b00d60c74128885d0d0e23b47978f031cf20a54506406b808601ac3318fa121c101ae1c08053105e103c7d1900d04960a2c05786870bf1014e80685a10b0e33642a240478496010c1c080471396014c035824b0fd501ae1c0806b00fb3364214406ba01a0e04313859d19b22cea029c043008e092c3f5843522fa18bc125900d0702014c18e81c680a7090c1c0826f0462006a023c043201a0e04023859f09fe3aa4029838101a5014e80684ff0b3e092c1c08b8b00522cea023c24b0fd60e040218047105e092c0298a610765014e1c08043008e20bc2078fa304962e6c2328243201a01ac029836506d609bc1188f970c6a006a035c31d04a2357c057868711da38647b68f031eb639e4797847f052a2722029c381008620bc2078fa304962e6c232900d07e201ac1378053089a16147288687139238244bd406b870220bc2078fa304962e6c232900d1ba23a9c74f8ea104de3ab4029847f027a0042023d00d070216842b5917f0161010e1c0806b08d64034002807d013a12bc021814315fa05f4530864b0f16339431c81e5082e3694140871710a2014479a90450056040c19986f720b613e427a823706ea1864268804711da00947808f1d1ea606947ac40479e3e3db47818f611eaa3cbc5ec83f9008e07fa021c381013a12bc03e80050ba601ac80683cf01c6020407583c5078e037409c830f063a097c1f081730f163ff479a8da52022126482d84f503162e0c9928103008623b40128ead1dda3b54078815d1a15010e78f8eaf1eda3c0c7b08f551e5e2f6402183f903fd05ce075806b000a0e0403e809d01c60f141e3808101ba04e41f0830f095e40340b982f1010203740388b8b193e21ac756807b02ee1bb48378abd1d3d05de74d81771d52179c491905b09f22f620bbc49b09323a9475386030c422ff209cc4dd070212bc2e9900d08d633940b98381079e2e2c74d8ea1059603cc09c828f05fa1e3c3df92c51d5904e61c08ea101e63a6c1e283cf13220044133817723ba07e474f8cdd04f21dea075c381013a0dda071c381013a12bc03e8005201a038c1e3813907c21c5c075878b0de23cd46d284fd09f22f2c9928bd3126103ae03e809d01c604e41f08381095e40340758173804a05ca075d0f7047a03aa09ccdaf013b01f400285d300d60e04121824b013a050c991818d0c961e2c67281e90a6618e43628fc304b218cc6d2836506d60a044288ffb0dae345c61e8cf31f4e333204ec24704860e042e9846b079e027404082590d56339406e84dd02720efc44a81779d423ab4079869b258a1ef43c6830520260a3c7fb8e9e82730e0404e825919ca09548068df70e3e0fac09c89910d520e8c5c580111f463a8475689610d362822075cb8b118a411c45c409d848e02741c083690496090c2e9900d079e03ac012817707c23ab470b8ed517963bb408280ed1a1505de6728173912a3ab2075c36901d60f8409a40eb99ca03ac90b86a70d2209bc7bf84fb093d03ae5c58ea11d5a1a6c4988a8308a22f3204ec3811bee027407580250b0104e601283811bee1712075c3811bee14cc1258247201a))) (q (ReplayFast.packedGroup 6 0x80e1988cf481c7000c07180fb04063b8a071c0031c02057c071416d82da3a6c19790ea84070574071ce9b0013017c086823c8007075c14680cf000603341018ee3215a3c3c0048e010662038c1b090ba85b3137c78b428d8006130414640e3801238040718f1917c605b474d80cb19c1080e0048e01006a038c78c80030662176c87387290e62428c3df82031e260c2c19880df0196140c04985111d36137c1994203801238040718f19006a0cc487387310f7e1ca485185db0006032c2648b4501a6140c1a04101862e3a6a004c0e31e32000c19880df019603d407d8e651dc6176c0048f13099204040c6818f1d360c5c4088f170b4a137c3028cca820303d473280091e2613240718f1901f63b8c2ed80fd1e1e0cc406f8b450e7a1efc1bb8518801300248018f14801303d473280e31e32000c0808f130616138407d8ee301ea39940718f1900060cc406589ef0f721edc84387af2146140c74d82030012114c2ab8ce11d91080e07a8e6501f60b74771410181f63b8c07a8e650662037c264804113de1ee43db90870f36428c7469051122a024c76485351d3606346e640e38006037c0808f150406399407180fd01f63c3c77182d91e2613240208f1d0d3602c43db87af21460b7616e85a516650b661018e6500060c2c0808f150006138419880df14b62ccc2e985a50a221edc3d78e3705f9038e1018e6502023c542708003019e033470082271dc642b478780e30982000c1018e65051b131478b84c9107e3c4a113ce651c0200d427085610662037c0e68227051a1cdc3d887b905b23c4c1818511061713042628309907e3c5a181c5d31fbe169416e84c505fb16c478b42dd81be032c28180931c6e0d0216cce1f0e521dac39387a1006a13246d88503201e4142101c003066203d407b8e011dc60a3467a800302023c5407b8ee301f23c3c270833101be033c39787310f1a1efc10185170ba61e4c16e8f10840703e410142d3876e0f4455083f1104d0a36771830b1c01040608081d786ca3992080c0cf00063c747ba8f130662037c26481011e1e03fc07e8e0103ae085c78f828d1f763c5c7c086931f5d085e2728216851b3c4c26480030662037c6968d2f21aa102c78b84df0a22174c52d41d79dc61ee43db872b21460bf4169410180063dd478984c9011634bc69680cf1e3a0cc4178869b03ae1264700810101c6177c7e0852709ca3c5c78f8fbb0b5a43520ebd01d129a075c31686a681c70cc406f8f1d1c1a1a6c8e4400380063c6c2ec8ee301f603fc13640039e36000c78a83651cca038c77180fb051a0d7478b428d81f6380401a84e30662496c06784c10992201c78940e3810a019c271833101be06c407184cb2112089c70080fd04070ddc78740e381c6138c19882d91c0203f478782cd05923c44786836b0f721edc84387af2146080c78b83fb098a39fc254855b0b4a3b241ce8da484070a345a68ef504060e74862428d8982132414642d981c6138c19880df044e1ee428884c1098a132478b828d9e260ffc731422780e2073419880cb0605038e03384e30662037c78f837f1e1e03fc07e8ee31c02038c78b83fb098a144414687b90f6e0b643d7822681c73c7c1bf8f0f01fa380407f8ee300ce0cc4065830901c6321c3dc83038e560c0a071c37f1e1e03fc77181b101fa3804271833101be033c33c80e31e260b643dc87cb0a22170426085a524a10b6619880cb210e1cac7228e1f05b23b22184cee3010a0cc406580c90e4e0c221bfc08500ce138c19880df059e2c8c3da87d5036a0c6a1bbc69b1e390d9607c80f504d9070e700882b1de9000e78d84e30006070c78b840506ee399407a80f91c023c3c167836b1e3e1ee4731872b099e0d921bbcf1b09c60cc41bb87370e7a1cac3df836b1e1e03fc07e8ee31c02387c17e81691d350dde78d800303863c5c20283771c0203f407d8f0f1dc60b3c1648f1f1e1a398c2608b4d0a063bd474d810b040622ca1bbc0c109c60cc406f837f1e1e03fc77183771d3605a40c78fd91c3d0dfe198836b0f720dee3958e0c86ef070c78b80c109c60cc406f82fd0e4e1cc43e487bf0a2213047d685a50b810bf6038833101960ddc70f41c389c60cc406583550f721edc39587af2146070c78780f901fe03f47328ee31c02131428182fd1c3d0dde670850483870cc416682c91e223c341bb8e6503863c4c70690031c01070e6658b450b4a06340e14377866203d407b8e011dc638e475885051fca3a6a1b2c2e51e250d5619880df0a22131473280f906ca3c3a001cf1b09c60cc41aa8e6501ea03e407b8f0f06ca3804771833101be000c1bad0f70a09000e03087b90f6a1cac064800300e90dae198836486ab3c6c271833101be033c04283551d92018c0da87d50e921ed43e78511098213242628f131e2e3eb42d285bf0aaa0da68938f1886ab3c6c271833101be033c06683551dc603ec69f8e011e1e00d403b87310f7e0d969628f1c86bb380401a84e3066246e21aac0851e36138c19880cd06aa032403080011c0203f4787835d1e2e09341b0c28f052e0a4c77a913b1e190d760308e01010232ca1aac33101be033c39387b50a2213242628f131e2e449c6598f19092e380401a8e2c8663033c23583311e32120423a8f131b523c521a7c0631d910d0674d8333862e3c5a198c0cf0662) (q (ReplayFast.packedGroup 6 0x1c77180e305ca496c39487310e56174c85187bf168a1f74289818d051e1a4c883839903563c4496f855f0531032e00c8e011e1e39941bd84c90e6e1ee43ee8b4d19320a3c1498ef506223c7a026c2e9050d006673284c90082032c00f804d00963bd474d8f1d0c06037c07a8f0f169a1f9439b80191bf503d62648041000e3b8c07180f501f23c543cd8499084214dc78c40df9e3a180c2648041000e3b8c000892b01c603e43b6879b193a037c21040f98992039c0038ee30e6e1ee45a28511031a174c31840f5899201040038ee3089e0fdc762841d17b21e5c2be87a11e3636c42ad80cfa20a3b22065c0010106032c732825f019e3bd2071c4e509c63c7c2be8f1a819f001c77180010372033c26e84e5060e09cc38b89111e3d033e0038ee303723c7430184c90082039c067810d168a174c39b91070eda1e6c0cc8c9d08423a6c06fc019024e086a067c0071dc606e402f8411000206340f785d3144a14440a387b91d361e6c091842081973c7402f8e650992010420880e7000e3b8c0008f0f04ce1a6c0dc80cb0a261edc8518b45012a0634147829303de3c34512813d028e11343ac8e9a8197138426f84e31e2a3c5c04ece611e35001e00080071c0243dc764816502ba3c6474d815700d6012c78a8f1307ee11b402f80f1021604fc0a2818d033e14d401f8e6481233c5478f8bd9235a1a5444c406b8936013c896825f125500fe264879e8013017c0a1400780e207341ba400380be0512000c0030d92024477180011cca03d4700803f031a001c0b48e9b064e014403540078002399407a8e0101f23c3c0038f1b01223b8c0d885d90012000c19880df0196038c78680cf051e0ca404e8f1081c701840d884e31d321cac67a40cf80061b4c36486d5019a34b4298403f8002038c7324001800e3c6c0488ee30bb2138c19880df010a0a3428887b70f6a1eec8518767019e22fc0498001007e00d40648ef51c02097c78782f3012d033e0678e9b0012032c0c68810819f001c78d80911dc61764271833101be00f40c7810d1e26033c5b18092819f002406784c1098a494478b4091819e032c066909701fe399478782fd01221cdc06580cd019e425c73280fb1c0200d400480df21d2408404a8f131e2e1304928409181223a6c06580cd019e425c73280fb1c02000c198872b1c3e057c0808ec881232004004c5a50012063400180cb022e0cbc0c14009800e3c6c00180df01c6399404280091dc603ec07f8e011e1e018401a81011d920bf408980911e222bfc399411381fe3c3c07d8e0100060cc476882fd033231a40af8e9a8203044c882400981c639940038f1b09c6000c19880df0bb206c40808f1106ce3b240868f1302da16fc3e587cf20ea1da450c81d91d3605940048f1882db001c78d80cf0ab615541b48f14821b13245b18b448203001c78d81b10bb2073400180df019604040ec88bf07a23c3c07e85050226056a080c0071e3606c42ec84e30ec203de3e485c081c743dc0038f1b01ee3b8c2ec80f501be3b242828b1f0eca1cac16e401d8b4a332a003c00700063b4400186c90749001e0c680071e26007470083032102075a00ec18d000e3c4c001816d1dc6089c36986c90662037c0658d2d1a5e03f407a8f0f1cca01042648b4505fa1ce439d873d0ece1e343df8c991e3e08a478883d1059a076c180850715960d3c38e4007800605b477182270662037c1018e0101fa03d40278f0f1cca02140038f191eea126c78a806709c2040407180091d3600f417e80910e660b4c3ea8f11059e007478f40e382da3b8c1018e01009e03d473280071e32040424d80fd00060cc408683671d92038c440410d9e1e3b8c78883f121f5040600180cb031a063c74d90f30a8e051a003c2031c0203d473280fd1e1e000c0b68ee3044e0cc406f80cb0bb604340c681011e2e0bf493884df049a0e3c1cf8001000e1e04786410d8416080c70080f51cca000c0b68ee3044e36ac3b487bf040a04341fe83ff1e2a3c5c26289ee840b082c0b68ee30006089c6d587632146176c1018e0101ea399407e8f0f01be40fc0498205098a0ffc78b4227835e06b478883671d91043607a8e6500061b2436a8d2d1a5e00fc01e8ef51d3604344cc420b82da3b8c00186d30d92032c6968d2f02ca2b2c764420382da3b8c065807106060c2c76481ad04063c642ed82dd0e5a1cc43b387bf1956082c78b81010ef23992080c18f0201082e26f8354840705b4771830b1d9206b4038830300c2000c06f8f751e2a138411380f91e1e080c3958e991e1a082c17380891e2e045c01942e7800601c40b68ee31eea3c5411380f91e1e01841858ec9035a138406f830304061cac74c8f0d062e0b9c788431780e205b47718f751e2a089c07c8f0f09c20c0c0308aa10e4e0b72185c0030226432a181c16d00061b4c36480cb1a5a34bc565850482db000c36986c9019e032c6968d2f01f638040b68acb15662f8a0b6c16d1e26033c06690ad1e1e032c84b8e6501f638041858302840b000c066828f052e0a4c77a8f0d040a016c19b828486070cc417e90ba82db032c06680cf212e399426490ad1e1e03ec700800306620bf43ee90bb0e6605b43d685df1fbe45dc2d2830282db05b478c42fd80061b4c36486d5019a34b4147829305f90c0e6658f1685fb14c478642dd9c02) (ReplayFast.packedGroup 6 0x26ea0aac19502aa3c4c02c829902ed0abe26084cf1e2e137c7fc42999c023b8c1268f1b02aa3c4c0a2846b031a08ec146c0f1000e00d470f87292146024c8e684c1061109360488f1901820a340c6824d1d92000c70082af05323b8a157c24d14ba3b2214cc1b1133d0936048824d1e310a360488f190baa055478980590182001c7dc8ec90aaa23ea0bbc0c1229d056e07880070c7d05560488f19028a11ac060800702ee3c6c2ea84e302b63b8c0aa8ec9000638048ed886f0e6206343df8287198d05560d880f109c617542aa8007051a0a1c28887b920ea0552146c18d033e0434732415b82ee3c6c0488f1902b63b24126c5550baa076e00388fa82b7030400081bb0006056a0bbc0911e32030400081771dc606fc0ed81ef9e8a07d437f86f083b700040bb8ee3037e056e700815b03dd05de2088091028a03040bb8ec90946000e084804b000505de0bb8e01032b030402f80c282ef024478c85db01e2030400391db0e5a1d9c58f818d0011007627c9177038a3c5c00e85c882af00040ca82cd1e3e416c78840f99c02001c6814091828a11ac0608007000205dc77180f91e26076c70081571e2a3c7402f83f702863fcc0c681091d92093478d859d0dde024482d8564849b03c42ec807d0ec22c7a0edc24d03b50a1e00084c109921fd4732424d800e03e4789818d210208ee0cf8e6481f33b8c0ed823b1d92017c07c423b828a125478a849b1c0203c423580070fc2156c78d875d0b8e06343b3876f079e042c0e2817b2012208a0edc0c1001105de0a280c1000e00040bb8f1300b2126c24a8e011e2a066464481411f723c6c0818ec90ab621ec37c4177828a11ac060800103b638040ab8f151e3a017c1fb84e1028606340d18e65008213245a280f504061cdc38d879b02ed076e000925f02b7001c0c681a3210239920a2c1450182210c78c41458b36030600381451e3203040cb88d102b63c540ed83fd028a3c6406085d51f9a3c6a0edc1db1c02051478c80c102b63c54789918b0306086e00391db0e621efc06981c283b703040008838832f123478e415b828a3c6423a80c104162c12091cc9109a9030678e81451e32001c0ad81db086a086c24b81230182117c0cb85db0baa3b8c4dd8f1a832f009448940c19e3a3c640038c61032e030406c8f1b19c2155476441238e02048c0cb843084373c740a28f19000e3c541058fb7004a240a105c5530aae3c6c8678ec8840b2384473864311c5076e78c80071e26462c24e8fad1e2e130c46f81838bb617547718feb1e35056e0a2918d0245051629a8007000234b469785470a863c4c0a2859502b613040c18e0102ae3c5478e81db04061c6c5ec81e3174e0814133909d0d3d081600085350a86151c789814502b613040c18e0102ae3c7478a82030e36001c2ca81db03c61994439420387ee1e8c843876b0f72327477a825f1e1e03cc34d80b083c7075c8c1891a83b719a42118cd712dd075e32186288307060c0038d2d1a5e03b401d91db0e521cc43b587bf20a2106c2108f1507ea0fe478b8f1d1f76085c3018f1f1dea435c3168d8a828b075c260814483af151c78981830a6a001c00088391c0200ec8ed87290ed6414420d8f1507f2070e6598f168307000423684851e2a055c700415b828a056c003859511ce05b60128f1c82b7151c7898001099239940cf87f4828f1fb478b41458a8e3c4c29a80070002051478a81571966380478b84850076476c26183f9028d05162a38f1308da05120a3d27f0e51051600380011a5e232c2d083450992399402887f514a602b2091c0070b8e23cc78d40c191fe02de48f89028057050c09f810f0a91006610f826a800f051400c80071dc600046968d2f028e05b4700815b000205140038ee3028e07b409180b701820f3c6978d2d003205b40158f15051e1ff415b82b51e1e353c0e14147800e3b8c0de83c88247051c0a28019000e3b8c0008d2d1a5e078c0b68e010246056e689894b1d36007c0af815b1d91048e6978d2d0002001c7718019028a051c0f1816d1c0203b41e7802b1e2a138403382b70ffa3bd415782b5024505b66e98b6f1321051e0a280071dc6000492f41458032001c0cd8ee282473c3c80a8f0c805700640038ee31a5e00ac92e849900be3c6422e8e9b02c23b240cd805f008e3f22015c019000e3b8c0158e9b0ff6344c33681a3000234b469781b90ff9045e16b9300805700ac7004113a13609b2015c15f0635006687b802b00323c4c00080071dc60dbc1f08ec9022e3c640b08112822f00040038ee307c201ac700815f0227415474d410185c613dc63940f9821208f2015c0191e26001c771805f04da32b40278f1900563b240b08e9b1092001c77180191e2632b478c816103323a6a06fcb851f6e3c8a015c0191e2609b4000892b1e1e3c7434d80071dc632b478c802b086a037c7db844d1e4d037e21a8703089a227a015c0071dc606ec00c8f1304da000449584971e2a13847878f1d0d36099c02780df1cca039c01581ef03da174c1e792c50f7a1e3480983051e1a0a3c09e402b9cca001c77180191e2609b4000892b1e3a297474d803d0376125c78a84e11e1e1a6c06f818d01ea13040ad802b047631ea07ac0e724f2024a06fc00108d624aa00cc0190197120c78e40199cca006406582f11c020184264804101ce))))) (q (q (q (ReplayFast.packedGroup 6 0x84e78a84e1025a3c640cb81b701ce001c28b87b90f8600942c640df8a6a3c642e9850d01bd076e78a84e1025a3c640cb81b701ce002474d803d000e000404980f50e6e1cf4843874f0f7e04bc28889ef0baa158c7718f1b08ae1cfc78e869b17b20b8c78741b788ea12b478a4197825a3c6407380091d3600f40038f17098a024c39b874f025e065c00b800700123a6c01e8f191e2e13140db8e01009e14d407380930e7a1efc26f808b0a22158c8fa8f1507fa125c2248ed9088906de2478144825b039c0048e9b007a001c0968e01036e3c5c8e391cc836f04b4700801701ce00240458007050e3c5410081b70e4e1d540ed8ee306ae3c6c37c831a83b7005c10d824d1e36174c8bb412d855e005e78980cb1e262d1439b874f000e420470080091d3600f40ed8f19002e14d415f812d04263c5424c80190b35084e5a287370f36421c39984c9010a019c15a83f70e36107438a821321a50afe0048e9b007f041418d4017968a1cdc3a780e7007a00fc00b812e83b72d1439b874f01ce14dc6ae8017007d05de07380091d3600f400381771e32076c78984810a6e2d1401f8737002e0baa0edc1771e321a4c0048e9b007a076c78b84c509be065c07a41db83b60ff40bb8f190d26002474d803d000e12b415f8f1b0baa138c07a927d098238047d6804f092e1dd215fc1db095a05dc78c82bf1dc6176c1268e0105a7125c65942bf83b612b41fe80010e7e0afc7008497061a462215fc0091d3600f40038145098226820edc1771e321a4c07380091d3600f478a847509c203d426084c51e2e0ffc15f8ee313423c542708f1908ea1a4c0038d2f1e36175493e85171c021ed403e8ec90bc2076a15fc4e100123a6c01e847501ea131478b84c101ce001c2ed8e430f761d9c0ec81b1056f268478d42b589c20ada0bbc1770d26039c0048e9b007a022c15a8f15093232cc78b84c509be024c399873d0f5a1efc28a82bf195a3dd477185d91e350afe2e9849919663c5c0038f1309aa332c2d285c71e3616e446e42b58d26002474d803d09c20ad478982b7899211b407a42b582ee0abe000806a82ef1a4c07380091d3600f40038e0121023c4c0bb8e1f028a1c9c39884c50f7e3c5c1438f1509c2145c2e982af22ee3c6a157c007190e01f477182999d920a360889104850f1254659417782ee380210dc0091d36063c2ec824c841702140048e9b000e000408281b520e2054416387572212428c2818ee283b707dc80341c381de1dda0b6c1050ab6170c37c40598ab60c6a00cc001003201640a3c04f03b5016600c83fd0ba6002474d80071c0200dc076805908c2036426e8f1d092249ec03d40599c0203b40048e9b006e174c003800108d6125403a8f1d0e4e1cc43aa87bf00b201ec26e84e501ba14f478f407b8002145c96286951e1e0afc78f40599e32002474d81c51e36179c6f781bb1d910066789805900f6051c00c84e3038a3c6a00ccf1d000e38048ed87310f7e174c2428cc7258a13042648f0f003239920a3c0d9000243ba03dc0591e26174c0a385df1e36138c0b68e010932167c90d807a82db001c8ed80d30e623c5c3df84cd198d051e02c8f130ba6001c0008ee3028e38040698f1709e63eec06e815585be09b20a3c49919660c6c7898f170986137c04480f10ba6002474d80070002018c0d687e71cca407c0c68b1f1ade1d8c3b482c70f5e1efc06e898f0a2a13ec33b8f1e821f497473240d3a3b642c4069405980b23c4a048c4a30435016678c80091d3614dc0038fb702da23da004c0910386016408785490011050678c80b7890e3c72048c05903860554048880121d6462c02b4091816e070c2f38090816f01640e1815520e637242a480578286050402b8cba807700ec873405980b2002429a8f1503863c6423a84e10122174c003820b160a162c38184350f823c743d080b708ad016602c8001051a0a1c732810b0532130426281468533001c0e18f19091e387c39887bf01c2055404885d30a22138c26f8f1b223a3c5a143c1c31e32001c14c8e0101da123c31f82868533016400081da850f055400087f503863c6404885d301da123c0f7423b800e11ac24b8e0101da0aba0e1c2b5056e0a640e18f1300b2151c1fe8ced0fb219a46c841c385320ad4000809102aa08ec700828709be070a15bc091000205543fa902f056a0adc2c8854718150ade00081550fea40bc697843302850ad6000809102aa08ec70085d31e2a0a6410084e101da0a1c7898547056a130428880f90f710ad61438f1301da055404885d3000e000489287d91cca0ffc70f8f170e621314987429981221644004c15500110a1e0aa80910ba6001c14391db2162331a11dc8390b2200220aac15504750a360ed8e0083df130426782d90a2105de2488f1c82ab02440c685d302ee3c4c0aa8e0103323b8c0f7824d81c2001c70f828d0e5a3c6c3b3902883df17a42f28f75040105560aa809102ee3c4c000806b0cbd076e24b808282ef039c18d818d02ee1ce45a24177831a02442e980070ece2c7c0aac1991dc5051670f80e120fd030616380dc80f3380400380788123024478c8177028a05542ed8ee3049a3c6c0df80c1000207bc250419589fa03720bbc15501223c642ed8ee3049a05dc78d415582aa2974764824d1e3605540488f1903b6155c78a817789f2) (ReplayFast.packedGroup 6 0x3a6c00385d301e2130c06985111c021edc8518503021d01f60078f17002e3c5427387a3210e1ee403c85d301e2130c2884079801e3c5c019c7af040e332a00ec033003a002474d80331e260114235800f1e2e005c78a83fb09ce001c2e9859701e2130c28887b9210e1e6c78e871b083a186c2ff81d717660812019c46b001e3c5c00b8f1507f6139c03380091d36001c000849b1c023c74078803700ea03e439387a108aa2f6482d8f11035e4b7c786802d838a3df200ec0171e26003c78b84c301e23c5478e81c5003202c43dc87b7210e1ebc38d8ccb17b21694191401980021a6c34a8f0f237a3c7a00bc00f1e2e001c7ba8f13002e126470080d323b6174c39387ad0039005e0048f7509f2118420380170a9e006200bd01d24361682007c0091d3600b4771800f025a3992007c091005a3b8c03c8f1b0bb2138c00b8f1501e2130400780331966144424c815b1c0101e604e801780fa005c0e285b10ba1005e04880171e2611b4270802d1dc603c42608f1b0bb214443dc908700f101f604880171e2611b4270802d1dc603c4260800709ea12c478d8085036217640ec8511031a1ed403e93091d9102460168ee3002e3c4c003800101e2024406c84dd09ea3c6c04281b10bb207640c68dd30156380400f91db030a1c9c2d280f681233ddc0168ee301e2001c0008f1b0362176404281d9031a02ac01184b8810b005c789800f000e1d9439591db1c02021473d8f14810b005c7898765210e3c6c03cc0591b6100ce00b8f1308d611b46598f14805b005c7898007000200b470080ed00f200cc78a84f31f763c740428ec9012203740d58cf081230004003802d00663c542798fbb010a3b2400b8f131c02476c39580d71c0203b4030800102263c440d9826d01c642dc96f8f0c810b0554639403380660a6203dc4c123dd00ce0078079000e005c789802d1c02476c39387550df200ca03cc0091d36040c08280ce805b00b473280171e26003c0008049010611ac24c8f151e3a0fdc270807904060afc22a8bd909ee093c03d8f110eaa0214787869b059a3afc147924a810b001c00081010afa3b2437c8f1a80f70fdc0048e9b008a1e5c3da8c9d083a3bd4320825f016203cc7874079805a399402484c107c500fe2388f1c805b003c1468ec906ae3c6c0da80091d3604140318085002e3c4c02280070002039c01684e31e2a13cc659910908d612641638d4300f100b623684e10df2156c3af87ab2091005e00780091d36001c0168e65050e3c5400b80e7031e3b8c6568e010402061c393828d1d9201f4019c3571e3500b61ff80091d36001c00084cf00aa02ac0c6802d1c0200dc03d846b01da01d4394874d0066112c29a803f025d00ce00084cf23f21e0c01980550002133c0558179109d01ee02a8001099e02ac8fc83ff1a5e11140348d58805b0004035800f801e3c6c03d818d005901ee78c80911cca003c78d84f50b62494c78980091d36001c03d8ec9020a35743a587a11d1a02767308f1480f7003c78d81c50b6213d400081111b4a0f2c411400f8122399478c84a500123a6c00385d5016601ec0cd8ee30362027407881d90eca1d843b490750f861efc6f78ec90382003c78984cf036e321c06f84b8801f03c42ea8007036207643b487bf0eca1f0c3a78761094a002474d800109022c5c643800b001e037c06080c880f702cc0488e65094a01ec78c80091d36001c6e984cf1e26154429b88848167024473284a500f6012478c85d509c6002474d8001031a374c26084cf1e26011429b8481016614443dc908720ea1e6c6df8def08363c5476483f509e643fc2348a71112502ce78c80911cca0634252807b1ba6133c789848100123a6c02284c1132217542718007016a02cc07880f31dc63c3c0bb82a5213e3b247868ef50aaa07f415185250b5501ee70080ed00f502762eb80091d36001c1fa83ff080a3c4c78a853708de154c05c409180123a6c048812d1dc50246252816d01223c6c2d8809d1e2a13d400b818d1cce3f040cb8ec8813b12940b68091013905b60b682d31e2613cc78c8017099206340bb8ec9013a039c2718555041505b678a8f1900123a6c0038017031a05dc764819712e63c6c2ea816c832f002474d80070ba605b478d802d8b6244740168fca82db13840da816c82ef399c2f08fbc828b002474d812d831e005a048ce0101c201ee78c8f1700123a6c7008037000e123c2ea84e300ea49f4393872d0f421e6406f807b1e2636fc0488f1481bf1e842ea8f17000e13cc27b8f151e3e154c34a8fef0c461bcc2c6407b9e321754700848f09c6001c0048e9b006e01d439887bf0a22130439387551bde3b24396879924a245fc088807b088628cc6598f051e2a04642a9858c80f7380478c848f00123a6c003803700ea1c9c3aa8def1d92070439887bf0baa138c250807b1e39005e0048e9b007e005c0048e9b007a001c0968f19032e0ffc0db80df1c02051470f84c10e521d34097853502ee09ac02d84a1088905de0048e9b007a001c0968f19032e06dc06f8e01099a051206fc017032e0b4c00b812d1e32065c0db80091d3600f40038f1503b6130406f812f0ea61f1c41f8f1b0aa617542c540df83b6130478a8017025a3c640cb83ff01be154c15b40df82ee04b40cb801707fe076c26080df1e3a084c34a8e631e3d)) (q (ReplayFast.packedGroup 6 0x39404c87191e1e0a3c0fc827513263c3200fc00b1dc606e42358185003e3f5a00bc00f1e2e3c54764803b07f6139c22c80091d36041400380010df2479c78d8f1120b6005a01dc0091d36001c3d38fd302a500b67648f15001e3c5c0048e9b000e380401b803b040200b473f403b9c0200747648f150ab6155c78d8f1908f2002c77185df037e002474d8037001e3c5c78a83fb09ce001c07680750e4e1cc43d087ad0f7e414c71b84ab0a2619cc2d283231e3d00b63d387ab1fa61cc481c8150803b13040078f1700163b8c26284c31cca3c4c00ac05507c5002e0038001001606c40a280f10bb2399401d8f13005a1304892818d03b21d9400e81451cca00ec7898001005a130402a80ad002a0ff4223884b13a900b60a28e65002a00fc030802c807f002c2ec80f1001e3c5c27481b10112001c02480c92112431c6b787250ec241d484c818d03ba00740a28e6500763c4c00080550152003c00585b700123a6c1fe80591d9237bc01f8f191e3e449c34c80d91e1e0f4c871881505660a0202cc001028a399401d8f1300aa02a41478111261243fc01890f1071e0e740fc827b1e1901260a28e6500763c4c00a800b0bb203c40078f1709d206c400380491d92016400e88871e3e0b3c16a8f0f1e1a01ac40a8693031a14545e381d8803b00540a28e651e2a007492e8200803b003c78b83fb003901660a28e6500763c4c02a800b0bb203c40d885b7001e3c5c00380010eca1ee40ec81dd1f7e063417a80a91e1e0a94158811126120df493485b480930514732803b1e26002c2ec80f10362001c0248f0f00b21a4c0358f1f007e41d43b281d903ba063440a82d707a500fe0048e9b020a00ec78980150016001c01f406b858e0514732803b1e2601540008d2d1a5e0b6c16a8f111e1a47bc15284d11aa20c8202cc0091d36041400585d901e2003c78b84e90362001c28a8d230f7101260048e9b020a00ec789801500161764078800f1e2e13a40d88089000e0ec478f83770a2a1ee483a803f8df2221c78a403b828a399400585d9001e3c5c27481b1000e130c0698e010196104407885110f761d9c0ec818d203d005600585d901e2003c78b84e900123a6c003846b007e3c5400a8f13008a0fe426180d30a2238043dc84990f36383c78c4015807e3c5423581451cca002c2ec81b100123a6c0008495092e3c647008015047600ea01fc46b028a399400585d901e206c40078f17000e00041fd80491e2600fc78c855300de1e9c84387670f7201ec6d54049801e3c5c1fd800b0bb203c427484c30a221ee400ec01d210e01ba01fc46b028a399400585d901e206c40038001093603e43b287b900f6076201dc18d224900b692e8e00803b0164005401797b23c7200ac03721ce2ac4655400b801e3c5c26f80171e32002c2358f1b007e005c78c80b70017005478f801d1e2206bc00b8f191e36003c78b808900123a6c000800b1c0200dc074802d00d5002e78d80151e3e000400e8f1101e2002c024802d805a0b5a005c0171e323c6c0078f1700123a6c031800b00ce3b2478a803b1e2614dc03c40499e36005478f84fd003a3c440d780171e32003c78b808900021d1c3c681451cca012403e818d01520a3c0e280dd05c6325c787407d835e003c78b80890faa1d840038daa802b00540a28e6480d7018403e4015802e3c6c035801d1e220b6c0d780171e32003c78b808900123a6c00a8e0100c200dc074807d9a86439a00ac0151e26007478882db002e3c6478d803b1e2a019c0d7800f1e2e0224003800101e2176c8668d6f0f7e01ee0c681ef224900ee24b8fd0802b005c78c800f1e2e002474d8537002a018c0058ec9007601e6261800f1e2e0fe40048e9b008a001c20d87970f3a1eb43a884a9025e16940c693088077005c0a04015802e3c6405b80171e32007478880f1001e3c5c04481af05b600ec70083f900123a6c29b8045000e4224863912b0e9e1e6c84c8761083613042638e650092374c5b6818d051e070c6ae8f0f002a47bc13e8f0c8077018424480e91a8600ea00ec0171e323c6c0078f1700123a6c0038001028a03c42ed8e6520b63c7c00e8e01006e034c24790e724fa3c4c39387310d32015460987bf1e1e07bc05691ef043e0a3c7868ef503fa09f200ec0171e32000478d81451cca416c78f806b01e2176c00e8f15001e3c5c1fd8f1d0d2a46b484387b91c850076000905b1e3e072c0078f1709f2007406e90a1058e0b847868f0f16461a643de83350f9a3c4c33e83fd092e410a035cf1908d6120401fc4751e263f4478a401d801e000463c81cb2142489a00bc01d1e36005c78a806b007e3c4a035cf1b0002007400b8f1500d611e4700401d800e002474d8f1b00fa380401b80e900ea1c9c3aa801d1d9204140d6814e803b3c6c03c81451cca015400e8b05002e3c540078f1709ce0fec00380091d3601f4700803701d201d439387a108aa1b9c39887bf0e56019c2b080891a5a34bc0e4807b044e06bc788811106da1dfc01881f90a461c5203dc00f1e2e139c1fd87a108aa019c04480010faa0b1c0ab80dd1e1e13f478f80870cf23c3403d851280fb00040358079801e3c5c00b8f1509ce0fec789808500f21edc03e845500ce02240788f8106561a4c30d82c70cf23c7c27e868a810b3c4c00e800f1e2e005c78a84e70012) (q (ReplayFast.packedGroup 6 0x205a037c05f015901762bf802524721044213814c80872d6421a814c802702ec05c805f0016049c03c806f1d2a02ec08d80b900be002c093807902420094066812500ba01bc03f8bcd17ea15bc60a86e700862b7c60385ed10ee11ac87b90b917c245fc8be817b08222adc1ea900501a60eec1dc85bd24b2004a021cbcd00be02145fa90b917c21c1402140858b223ff203fc079182a19045de80b900fe2fa42b7808480ff30543208079017603046fc8529045901be05d811b0172017c005812700f2048401280cd182a0174092806f02960584064864100fe2b440658df91f8a164436386d50a5610dc0678a3a819730543208bbd17d2021606583490109032e0658be8819302e408d805f00160484093812500ba00940378161029601e40668bcd01922fd406a917d26062f8206acbf5182a2f343738c070bda017c005841101a501fe1c0807e81a7177430485590675032603c80bb1bf23f142c881e90d8e1b5429584371476033c56f406f817601e4066898b00de03245f48df91f8a16440f081e90d8e1b3436886d50a5610dc51d8acb15a2033e121913d06f103265de80b90ade03248be80cba6062f5a064c0bb180e10bc042c50d169501be05d8079019a30544c580b90c822f34037838101922fd492b856f217202145f0842f100e2d7c18c40c9982e02ec03c8c15131602e40608df91f8a16440f08b4b0d8e1b34368852b0a5210dc4278a3b15962f8412184a71d0637947658497191902165fa8bcd22fa42e45f0406f8176033402f800b00de37e47e281e10d8e1b34295852d086e20140ff406f979a11ac5fa90b917c245fc1a5917d069201bc24d828f051a0f8c6f080851cb501fe02f81e9000a1c140e3405d8172017c005812700f2048408d816b02ba05a401280cd182a02ec0e680cb017243dc00985511bce3b4c12d80c8802702ec60a805d00fe126c24c801322fa090c2e3813b1dba1884767405d81763054067805d01a645f40bc8495084a00c46f18243209d033e05d8c15019e45f4069c5c7027637a2067cbcb092a109421784371bc618843a18ddb0486091c129825721b60a1406a40cd908a2652065cdf91f8a10dc2c8852d1f2e00941218c15063e03266f38ecd092e188476d40c1817603ac03c40b983c6248448b864d1829015e08590eb0332015a05bc6b30c1102d6093881a8167017c0b9407580ea066c735402b80561542058ce57023101d60dc8074807f00fc43840ad94062a0a055c9330af502961c280a4815300e441d817c814b2cbc01281ea813f0e046fb40298cc60ae4014409d949a2d3c1c28a6a813308544b14091812200941cb8a9e81230e14554408998b2368c2398d98810f039c086407b804a002c03c807b1829021607091c51df101f645289b5024e277203dc12703c501e6012899a80eb066c4a44073804a3052037c06f0b2a2832037c179069616542c8808d00ea084410a8073064a01bc2ca843510da40ca039c073155901d629485950686046c8be84350efa2e045564073886a1f4a037cdfd067d01ae44692f280b304844c64055898210fa024c663057100fe01788f4807b165c37f4019803200941cb88ac806700f401985e4807b198c350844d02b213f4171869114fe094412e86ea8067198c35480ff055a00cc88486630d520c7473540338066198c354825d04be30fc0ce895280670e1402f92a30cc6113466c80ff14fe1a140f680290e821fac4988ba5150e3c845e8402f805e1c1433280330b620832019c6df24ed00be33284d702f600bc33290e5100500be33283a7005e05fc1898033058a0af404f8f7d0d4900ce0198665074e1c14389802f007a0aa426b403d86261b041d3866505823f8404f834c80772b8c5fc81d3134d00ce2d8802f805e06042da852f243a0294385402f80be0832016cb8b0ca5007e92e8172803b0144085819f027d00661c288b8802f1b44306854e802b418c161400f805e008c11b400b906608c2004c59d0c4e36d2003c0cd05c623aa000c00b1dc6001c26080011e26003c78b84c5002a3992003c007003a380400f846b00123a6c01b80ed00ea1cc43df800f1e2e137c78e80171e32002c77185110a26175478d81bf0031000600f846b00123a6c00e8e01006e001c2d980091d36005c78c8537000e0074700800f1e2e0fe400f803708d63c7420f8ef500163b8c000876b083613042638e6503362ad200bc01f08d6002474d801d1c0200dc00b800b1dc6003c78b8089000e000424a8f1d1e2603b48ed80d309860fe494587270e62180c3d687bf1dea332c11f82170b4a3c3c78f82a1141613ec1278f1b1e2216ec08b401f801e3c5c00f8f13003a3804003848523b6034c39387290ba61eb40198ccb1d863c6a00fc01707fa118487b801709f23c6c76480091d36001c00f87270eaa062a00fc01d1c0203b40048e9b006e001c039401d802e00040a3801d1e32005c0078f1700123a6c0038f13008a0fe424084c30a6e106c8f8879d0b4a1e6478e80250b1e174c0c1401d802e002c771800f000e1264656925d1e26372c26a80cb1195005e87b8f1500163b8c0008d2f1d92005c2ad85571e363c640df85df03ee07d200bc02d003a002474d8ec9020a003c78b8f1507f6139c033800b1dc6022401d8e7f002e1d5c3d790a31c6e12ac2d2801f031a066c732803d0126) (ReplayFast.packedGroup 6 0x1c36d86d90e1a03fc1318087161e02ec6c1408781fa022400380a50db61b6404380bb1a6a0c4c60a865113e9021e04380ff81fe03a40128c5881ff03f407480070db21c3460a80ff0262054207ec6bd0d7218dc07e893481ff03a400386db0db21b7407f40fd8e1a001c07486db0db21b7412c825118ba3164617802501fa364407fc4430716311207ec02501d2001c6598c4d0db61b648d891a3188a30d43018659180503a607480070e1a32cc07e81551b2103f636d86dd000e110c07f40e9800e029436c86dd01fa368c23e80e881fb1b7400380a50db2124c23f859f1b39022600380a50db61af435c86dd0dbe0a3c07e800f04be3fa4128896708ca022209bc4870b3e314207fc007014a1b6436e84ff0b3e365c2458db48113022407f87ff189103fe238847f188903f607e80ff051e001c052813f24e6001c05286d90dba46c409b413f800e1c345b6813f196605568d884d2827f098c6bb8263000e029423b8d8281ff001c05286db0dba1c3407f8c7d0886364426b8c7f07fe11e4224804f183d03fe00380a50906321207ec08b000e029436d86dd0e1a01cc07e80571b22110c07f84830922311207fc6db0dba001c386808b00e603f402b8d910886029413184831ae9015e05286db0dba1c3424184911b26015c62440fd80e6022c00380a50db61b6436e870d1b4636442218d99090203a62cf8db480e7001c052844f00e601c423f8a3c80e701cc069cc59010f098c6c14073800e01b623b80a480af110c03688f9009e160a02ac77d0121001e23586d90dba1b7c02b800704ae0974131805500e6021c0a180d3192632546478c23007203a40b1807702ee1c9c1ad906d1be2328a043c057000e098c02a846b0db21b7438686df031a03f461590f7184e05944308c510216067c2ce823d183e136c2e98c45093e1794043924709be313207ec057000e0154039825d01fa339c07f90f7197a059c68086d90dba167436f932308d61c34085819f047a319c26d8cf90c062a4467e89a10bc903fe647815f21ee32f207ec057000e01540b1816901fa43dc64540fd80ae001c02a816f02c603a40c6825d08d61b7c87b8cdb1982436439490a30216067c11e8c65168a334a039cd0502fe01ca02ac26304ba1b6436f846b0db61c3c36e870d1262055c0aa8d0518b200240748cf50ba61cc43df80fd031a050c02a82d10bd21fc42b092fd0a3103f600485d300721574039d0f719bd001e02b86d91b06001c039813f0382056a039c6d91b061af435c8259000203f46bb86210c7601ca07ec6d90dba126453e8d7c800f1b646c18057000e055c07f80fd04b200040c18c1502c205720c1c0251b05055e36c813e800f015c36c8d83000e03fc09fc0251261001e00386bd0d72096440792e281ff33cc387870d187a056c0b48ce100f1015e35e86b901fe04fc6c1815702ba015c30d845f1aee18ec49a825104b213dc68b8c3d14a235e202bc0ff027e1b640ab8d83004a057426e893108d630540b0800104a2096468b8c3d00ae0c740fa85d31c6603b4858818480af1b6c38786d90dba1c34009805700f10586310861f1aee13ec6c2415d81ba44040b041578d721b040de81bb06e504fe12b83e902ae03fc35c86c1166a300409f81bd06f1055e12b81830d7a1ae40f08157000e18ec22f909082af1b640218c1504ae060c0f085d31262098c12e846b02ba062c0c38c310c42187c0ab8c5d04e63eba0c5cd0d0c42187c68d818b1a49061e0768e330e4e1cc483687bf030d062e17184fb0d21061e0c284dd018a13941398faf258635020c2c6d9182a1b6c36f85170d261904005898b1e422ef20aec46b02aa31640ae80390d2609cc26e80ed06c5060e1f480ff0d721b0483c905d06f1002636c86dd0011056e0ad8ccc82ff058c1318c58800f1af435c80db000d05de36c86dd0dbe337c0698c8a82db1a1c4768d8482c31ae436082e106e1057636c868711da36f20adcc3d02c633ca0acc3830685055e62484fb18b90556690825d1b05054e62c80a5147a35342428d9882a330c4624862518b9053642583930cd630520a5c98d0322016602c809c828f2ab410a8a10828b0ebc20941418fda127209fd25718e504ee2088980825f0e14096c043182904a60218385158504961198223048903e63348baa819b03e442b40af819a02ba08cc0cd1fe1045e066851e822703341554111819a132a087c0cd159d04360668ec6820b03345a94103819a1c92080c0cd1ad503e6066871881ef03343a440f1819a1f52075c0cd2069039e066906a81cb033481b40e38b0e09fc21d80331c96108c47885a081c303945f280e3161603846878b7c81cb009451886f281c70e145f28a41121615cc5d640e181c2017c53140e192163c845d640df89c613947c240d981b20a5414b8d4481b334441498d1481af232436e8d8a81ab23241a38b24815702e479385790156190460a40d3804a2e2a067c6950d363cfa066c043070a21f2065c381081d032664d86991971030618e86a90e12011a029cca500a502c686482c4810b4974196808280ff2b7c5fa92f3134901e664f8ca10e2501760df8194808729042b0857f00f202c4108805d004a010c0a685490aa240ac4f086d10daa14ac0ef86f30dca285452c822514ca04a203ccb5900bb017402f88b50afe0094300405d80ba)))) (q (q (ReplayFast.packedGroup 6 0x35f436c86dd0c4d000600486db0dba00040528d83090611dc6ba91b51aed00066c180071ab6002c2e980090db61b6434d80230932126c6bb8d75017e000412a8d170c0603fa011c0090d721b042f485e101f6416c02e82ed06e10026004800b800e29ba004c035008201ec004800b0db21a6c02b400b801200d4020807b0016022438786dd0e1a1b7c34d8d0505a234f48e581090fbe337a004c035008203a4052807b0016001c35e86b90e1e1b7438686df0d36016c30d86370c76117c00482691a7a008c168814303ce093c04a4023806e008a02dc07b006a1a6434d805b008203b4074800b0e1e1b7438686df1a7a36f403087271c1a01dc6428037020a0b42030c2cb00c2025c6dc84e3022603c46c781b506b6337a04bd06d09fa33147138d54812b1ae436086dd0dbe472c08486ae806b001c005826d00f6002c0748041012a025c01a40a980862b7a04bc0a900861b6436f80ad1c260d0a01ac0ed19d200d403b87270e5e1d543c687931a621b6436f80ad06b6330c0d681630fc6053c083833e806b1b7c01b8035192a00746364095800e002c134805b00161b6c36e80951a7a025c14780d5004a384c64a40978016025469e804101da03a436e86df004a384c64a8143031a068c6368035238a383204ac04101da03a403d82cb012a0bfc2758788812b01ec165805b0db21b7c056804101d21b6c35c86bb0dba1afc147800f077a02540128ba101ae24c47098b0d017e32a404b86570fa2090204bc61b0c3e44d465c40958db61b7c14783bd001e1b6405682110d721c3c35d86dd0e1a1afc04a9139171e035c48c812705a1025636c86df015a1b6c6038095004600dc95c40958db61b648cc8c0680b7001c005826c8083025c611809500b6311403d800b18620b2c03280e90dba1b7c99181430082315407a8c5d09ca033426084c31342313207ac0950dba1b6407a889f18a103d6074800b1862019403d82cb00b6311404a809718461b7436f8143008231540c68c3d000e1b6c36c870d04d2167406a85d30bbe0a3c308809b185624dc82d8c40819b30f404b8c23012a01ec0058c31059603cc07486db0dba3afc289828f0f72035456c817d185d01060c684e3022230ac0d18c1f0992010407a4097812a010c7094095812a01ea00cc1fb00ca1b7436f80971456006408f80cc812f1b640498127023a046202dc07b00b6025634d8c5880b701ec044805b0262307c09b800b18620b2c07980e90db61b7417f87870f1e428c3df8097043a025426084c518f63c1462640958e1e001c386813101d201ec0798089183e016c09b800b18620b2c17f878721461e3c3df809705823afc04a8c9909be3f9c62e8c4d0c3638a204bc6d90dbe02b436d86dd18de276c50484c1012e483c28c41378db60a3c149813d186904c662c813123fa313426f808900f6002c61882cb01e603a436d86dd0d363afc17f84c10f124a2484383fd18921884829413181121b6c36f828f077a01ec36e86df2396308c62c869b004a384a086cf7d057903a6005800704d211ac36d86dd01d204346228fe907fa312423b8c58821b03a42418c58820b068c0a140e994ae0226005808880eb1b7436d84430e1a01d2062c6dd0dbe050a03dc007187203b403d86d90127010c498407b80f61ca485180070126326c0af90f71991024e00386db0dba1b7c9918143031a031463a8035168a024c6b084c11509031636e86df0286001c42881a3021233bc0b18cc880f7001c36d86dd0dbe0b946b0807b21b2383403b8d1518ea00dc64d8d5b01aa4c8c0a180a7150901ee00382e51ac21b6c36e870d08d611e42218d6300eb46c46c8400b800e03a4125870f0e1a1b7c098813700160a3c1c0835106be01ec6b68d211b1e337c14b81b3190a007403a82d106a607ca03dc0070db61b6436e86df004a01ec05c80c51992326c0b18143033233ba062c6db0db21b7436f869b180e2b7c1c18d1919260f440a1819919cd00e60038d6d1a420a446aa400b826e0e0409b8131000e03a412586db0e1e1b6436e870d0dbe05441a8835f020a002c4c58025027e01ec05c82c5018a1a6c01c8adf192634641e88b7f0346339a062c0070dba326c6648b7f0346058c67740399c661cc43df803909221a6c42980c5161a4b12082c00701da01846b68d211b1e337c01c82cd036604146de8e2902a636b423584df02190546098800701d203b4125870f0e1a0af409f8d6d1a4235540a8846b147a054c8c48dbd239e36b20a8c00704961c3c3868131057a04fc6b68d55059203a4690803910a61a643438dbc827f1b6c36c80251d6d04de098800704dd04c612582531b061b64012816c81d303a41298c3c81d3092c62c80250db21b6c0038c390d36301c43a86df001603cc387870d04de30bc0748383042a0b148fe8c4d06a20d7c26f8c41184e0b340d980ea81ff009460340fd8c06339a074cc2f0c06311206cc00701b231d4635829118e1034e36c86dd0b3902260038268810f34d494940739952188464a4057808634140b4893080470b2c96c86b6800f001c36c86dd01d2008c05280d300ae021c27d8da9026e3112011c087000e015c44480232241015e04480d301d2001c36d86bd0d721b6431d80bb062601cc624825f027e015a044c0e90111034e07480d2810f03a4043808984b2095c61e408781fa) (q (ReplayFast.packedGroup 6 0x10c6878023023619b40168a0100be2a1a016c05f06862a1a012c1590159008e3368d0f0c2e010c217917d0a9e146c21585a901c1008606886870096338412d89391a5229c441a917321520bbc1e684f7011a048a00cc6490149004e12586ed053900462088415084e0292005c50b0149002609d8cd6800f185c2c880bc80072f6c000c00b0022000c2b086d90dba1b7c0008143093a001c22f802d14fa424431340078022000c2b0800b0dba000424e86df26461b6428e8626800300240058001000e1b6436e870d0d4a000c44f80c90ac2189c2f08f470102004436d849d09f2037401680131b7a1a646b640118012002c0008497126a001c38686a300061b6436e889f1246021c12d80cf1b05002e005800100121af435c80110046096c31b40118002001c38686a5014a000c36d86d9126a02ec23a8da280170294001800b1aee11ec6c1400b814a000c03a8d75090e360a001c001000e1c34351800b0002002436d86bd0d721b6436e8011003236d40018d7d195e096c31b8012803300240108261003100860008009093224d436d870f0db21b743868d830026000c03c40198012126424d846b0002008400c8dbc804300040048499126a126c00386db0db21b74009825b0006021c0648c93117a329a00cc0091b463664690825b034a34f2008c6d90dba167c00080090db61af435c86d90041002e00080090db61af435c86d90032004400580219b6a02ec31b825b1af9004600080070e1a1a8c00c80011b6e1b646da8021002200640128d01037e002407d86d91b6a01c436d84f901ba00dc016c0010d7a1ae44164025800200646db80071ad236d434b846b19b6018c1678009035a009424b8d9709ca043c26480af190100966da80011b6e1b64010cd9d126a009200cc01100020024003870d00321a8c49a802108d6126c06985d30bbe010401c80450d2e00b401a8cf8808b001c36c8d63004b009430e8c14805b00e4004802d199a335412d80bf198500b636c86db002600940168c150c3a364a020c001000e36f466f8d6d1b46341403181ad059e2c8c07984e10f7e03da01cc0010012001c6b88ce31b0a34246d380f309c206b412d90df1a8100d60048cfb19e613841fb861d04c203f432a402d80c61a5c16780090e1e1b7436f80ef035a045c65484e5015e02cc0a14021800224d4003870d0d46002436d86d90dba029405d8dbd19be35b46d182cf09ca018c34c80f308da36642218cad098234140d685990205006600486d90dba12642cf4011802200640108a72804701d40528001000e1c3435286db0db21b7405d91891b7a35b46cc84d30d321002010c001000e0024235849b0932364c6d18d631b4e33546cf80df0d2e0b3c03181b501e6040426480af18fd00660088001000e1c3435280090d7e36dc6b48cdb0bc236cc6ce82cf09e2018c0da869901e608d42da8cb308d6125c08084c102810046000844f126a00446db8db50c3a04ba008c00914e6126c008844f000224d4004825b010e04ba008c001000e36146668d7f1b0635d46ad82cf036a03cc08b40018012000413080210012008c003870d0d52126c24c80010022010c36d86bd0d721b6436e86df14be004c6b68d21003201f401c8e29052e134c5b68c84803300840048023000e1c3435480110db61b6400086bd09361ae424c8a5f002635b412d8d3d0596368c6cc83f7008a010c69086dd0dbe2e2c235870f057a4a7c7148019098636b2011c0110042010c00480070db61c3c36c86dd0e1a1b7c01680350046125c6908d990a6e291c5c882150c4e277404085e11e8e0432011c011006a1fcc01680210086002400386db0e1e1b6436e870d0dbe24c45c5862702d615a45238b91010234840118d05042a0784086807c806b36d4016c011005a000400386db0d7a1ae436c870d0d5200d431d8012806b096c004402d802200840218009092e00b402080070e1a1aa436c86dd0a6e00d45d0869b1a290106003870d0d52010c6b0869b1c2500d636d86d90dba14dc3018b90805b001c38686a90db61b646b48d1f1b2e1a6c3018c068023004401686df00121b74061402d8012000412d802100861af435c870f0db21c341688caf0932126c52f8073182900462b080210012001c38786d90dba1c3436f802d058a00440a181730102189c14181e101b23df42f040118e1a001c387802d058a1b6436e8011050500b636c804312621b6c36e802d0082013401a8c930c06052201ac0090ac2008436c86dd0dbe050c22e8003006a178c313404d80121584010870f0dba1c3436f82d108ba000c682816519bd00b62b080210e1e1b6436e870d0dbe00b4168845d14f90106004856100421b7436f8ca708ba000c67c816519a500b6004800104b615840108043000e1b6c35e86b90db21b7438686df092e1aa431d80ab182a17a422e80728023001c6498c9b052e0042010c021014a010c0008009000e1b6c38786d90dba1c3436f826124ba007c1628b8b018a00b46498c9b052e096c02082d1041e0e22010c04300020024003870f0db21b7438686df01f60984855808324ba008402782c5008201f402680d880831c34003870f058a1b6c36c82d11926326c65380110c060a5c4fc4037802605c405c40358002002435c86c104521cd2011cdb91b6a368c2a987f280031b6436e80010b3a) (ReplayFast.packedGroup 6 0x18420c8947008500f602f8041009201540358053007901561d4808c80a7014c019805480a7010c0498127257100f601e877d00a501ae208821114d2019e02182150075012601d85d3001e10440248211042a29a4021404980360cf2020d21700820124208803b00be019c01c806b0095012602080330086106490b805f0126225402480330086255c1a185610d0602ea024c07d0092464c0e7932a80cf017c04e807b00ce4d0493a8043042229a2020d21700be01cc02080c300e902363838953002101ae095806a80ff003c03f40258c4e255a009ca9d01250026790809280030004001c32f0012000c0218065009600fc012827114aa004c0e8402580060194046804a8027024c0e78012801302fc004853500020092004c0030096002402b402580ae018c01f8003009601941978025025a1364138808d9fc20edc04d83d4810f042c54489ec80ff411c029809100fe299c028406d8be204b2023c0b501250046001808d00be00e4021803d042a009c030803f1c4a015c00880b6807b000c01d40278006009a015c3a1014209c4517400f811a000e01f805f0072003c3a280650142016c2908f9d00c2000c1db827880070ea48d080a10056010c138803f0bde000c9028060801f00040078061005b018c286805880570ea4015401f803e017c01c801f00be00f41c080c1005a07443438d87008d00b6065805f005a0d0c82380530576025201ec01f013e0efc02f8039005a411c02e401f807a41041c6805f00da07a41d7801f187e07da036c03d20823c241c6805f005a050c75680a51d4a27540368ea6805b021c016805f112900b60f485e501b207143a2838119ca1c5c27a81f70d860e4418a8d7b005903661d781e9063a41a2043c11b01b241040498381010e017c06b4087a082270c0f4925d21ee021a06cd0410b223ff402f809301af00e4090804a81ab028c02e40d38236034601b854a819f01642dc805a805f00dc01740a589060292066c17501c103260c080e081134034044402d8e0e00b2063c38501c5030602f80c080530e1401440c584fe04b2061ca4f012502fe02f8038817b105405240bb80fa08544e840b98a120292059c17901c102be00a80388157075404940a78a423e9403040a38b46024a050c17b01c1026e0e78092812f085489b804280d7074c03540438086302200dc043003500860218020812b010c0a3408980860532043c0430269021602185768107010c9534081808621e203fc043151501f60218a3480f7010c4c640798086269203bc043142d01d60218a4680e7010c4ee407180862822033c04313e101960218ae280c7010c60e406180862d9202ec0431571016e0218bd080b3010c5fc405780862e92029c043137101460218ab6809f010c54d404d8086257a025c043134d0126021894e808b010c4c24041808625f201fc0431835009e0218027127a302201dc043141900e60218a86806f14a40704035a2fa0382009c01307a900be2da80e080270edc009400d801a1c241d7830f057a42cc16280a120761d140178085054e092413387fb0e0a1b341ef80c7043218ac0a0402f801a1c241d7830f057a42cc16280a120760a3c1e78c3b1866019416583e305160fbc17d8ceb21ea0392006c3af001a097c12a826107e60fac0f282f70472093a006cc3f0e0a0ebc1e7822b005e310c0638b55061e003405280351ab22ea201ac30f075e031c38287090e0e02c416088972336036c782929f09750036252800d00ce1c141478c3b059a03cc01a84bb11d2137427b911b01ce1a6462f40358e0a1c1c00380a7245a466c4648bf2805f1c143848707051e0f3c1ef814507ba094c1ad828b0136029c1548c3b18ee347467582fb20b6315c01786931612039c2748c4e805f31dc1e790a909ba0392016c6cf1de23522015c707172900961978707024a288a011c38500862b1a00ac77d04220052000c0010cc1006e54383251571003e0008c62800f010c687805f001e001c00d85c70856008c1c08d81008d008e02f800f000e343c00d842b0b8e24c4217803b03e2008c2a88e8f0ac2177402c402380be003c0038d0f003600ec217802309b624c4028802b0ac210ac02f85dd0295006e217802322fa27dc02f801c801f343c21785a70042006c577800f033e45f2007cd0f085e169c010801b253e012402f8a0f005a171c2158b55093e00940298f2b1ed23d4443686031dfe097c0078b76804b098c7f692bd0ce212fc49c85768043017c1c080470e0a171c2158d80803700042178023003645f40d0910a8037169c687802d085e008c2e3842b005e00d40518037237600842a8854f00361b1c36686d10486153431b881e8043169c68785c70856017c011802f006a00dc051842f023604cc0d387a90062438430c8c090cb6315c0128263004219d46dd40378046343c49c89fb0d0e23b40d38188806b008c4fb402f814e27da016c00100464bac30b8d0f005a038402f8707085e008c023808d0fae136c045802f007e283a017c03b126200bc01a87f90e4601fa01ac9f1118e2792017cac715822b32016cd0f00be1c1c023918d005e1644046803b005a26d404e80ad142e22844a7402d9a1e46342c8842f22fa046c2948035005a2b7c446807e806b27c44e08cb1127d00b66878b810ff22b445558a208047343c02186691812))) (q (ReplayFast.packedGroup 5 0x1c0598221001d002e007800301f2003c0018007006e00748bd4007800e016c0078003002216dc06780610066018c7a0800a8023029c01f40078022001c01d4011801e031c00140078022001c013801300f1001e0078003000e00541088bfb025a2b8401f40078006001c00780190189005617c800f00060a7c04580f88023003c008803300b6033c7ff401180ba003c00180390efa08441ac802a801f00540308011005a003400d803b0002003c025801100b201144b282f10cce44cc0458fa10d4e02c486282c08037003c00880590096005403089af00890046007804b002a018401180031d2a0734008803b011e064a008d217001e012c00680110076000402f805d014600e2008c021001f009400880030046005401e805900be006c01c805d0086018419f877d0236003c6fc8fc5076a1b342088abb007e412c03140258022000c011803d00b2017c01c8591004a017201ec045002201740018043002a018402d8081007a0eec1dc804107ae024c2b780f30a1a4c0c2808037017e2e0407540418156011201ec09320020112011c023242e00ec01f80bf002a010c03080bd0229008601080448047005401e8060802b010402f8039001a00540008022808b0034032404180be024c00a8043007200ec06b92b8802b02fc00883390086017400d8015142600ea01ec00b00c50096069904680470354025402180be007e02580138126073c3fc8a4f0159003e01d8043042a02fa006c01f004100260648030800b00dc043400380be00e4001804b000a015c009812b233a0162002c00300ae004c022812b0049000e00780030e8a00240068339000900260018009011200fa007c003003e008c00486930006003c15d80090d2600ae0e88084804700440338093160e1df40274013803e000a004c0030182018a001c009004601bc01580130012008c041904700060142015c0090026008c03c806f00e2030c054402380ae008c0098057005602fc025931700b900ae009804b0056018402f8009000600f40218039013200ea01ec05f0026015c0048003081a016c01c84ff20f500ae02b8009002600aa011c013009a00f4011402b809600ac02e9317017d00ae032800300760be4047829b04e2474c1db8edf228600e2009c041008e019402b8061002600ec01f91d3076e012402e83a9065e00aa024c013007600fc02f8a990071004e000805d00be004c01c404780be011c057803f00be011c020803b04ee00e40248065012e3e3a024c06d007d011e013805c8083018c004c05700be002401c403da43e024a004c04700be00f403b81290012008a01ec05700be00e4020803d263a) (q (ReplayFast.packedGroup 3 0x16402588a100c5004600380110006003c05987211ede001c066800b0006003c0148039001a004c00c8015023601fc0494015800600d40d489cd002900660038003001e004c0cc80d1006a10d42d04015801e000c42685cf005d004e0018007001e02cc39080130022184a009c003000e028400980d121d617a2009c003000e43dc049800b001a028400780290022004c0f385df0332066c0178035173612e429d80db05120c84117803a8027004c0d480030a8e003c008800701660992009c003000e02cc008800f00162db40cf80351736110401891a704d2082449340118006003c0088b9b023608441a180388023) (ReplayFast.packedGroup 2 0x1c2805f0126001401c800d0002017400180d7208d000e001800f000a04e4034400580be0034032800f000a00cc008801f00750016003800b0022004c002806101720162002c003006e003c6fa8a1d0bee17d400b923f00120012009c0110076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37426 : (runProg 6 (evenMask 217) (s37426,get4 s37426 0) p37426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h54 h58 h61 h63 h64 h76 h77 h84 h91 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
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
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37426 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4038 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z840 65),(R (R Z5306 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z5857 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2570,(R Z6808 u28 28),Z2570,Z2570⟩⟩,⟨⟨(R u84 Z186 84),(R Z4739 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1054,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1054,Z1054⟩,⟨(R u40 Z1829 40),Z6086,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2850 u63 63),(R Z7043 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4873 u76 76) u107 107),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1206,(R Z5677 u107 107),Z1206,Z1206⟩,⟨(R u40 Z2032 40),Z6334,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R Z3121 u116 116),(R (R Z7529 u28 28) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u77 Z644 77),(R Z5023 u107 107),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5769,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2258,(R Z6560 u28 28),Z2258,Z2258⟩,⟨Z3524,(R Z7828 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4299 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),Z5355,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1738,Z5956,Z1738,Z1738⟩,⟨Z2623,Z6859,Z2623,Z2623⟩⟩,⟨⟨Z290,(R Z4778 u76 76),Z290,Z290⟩,⟨Z1103,(R Z5554 u107 107),Z1103,Z1103⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6132 u28 28),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7118 u28 28),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z452,(R Z4895 u76 76),Z452,Z452⟩,⟨Z1232,Z5700,Z1232,Z1232⟩,⟨(R u57 Z2095 57),(R Z6394 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3324,(R Z7616 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u77 Z684 77),(R Z5052 u117 117),(R u77 Z684 77),(R u77 Z684 77)⟩,⟨Z1495,Z5786,Z1495,Z1495⟩,⟨(R (R Z2293 u76 76) u107 107),Z6644,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4530,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z942 u20 20) u27 27),Z5377,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1758,Z5994,Z1758,Z1758⟩,⟨Z2667,Z6890,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z314 7),(R Z4821 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1126,(R (R Z5607 u63 63) u127 127),Z1126,Z1126⟩,⟨Z1924,Z6178,Z1924,Z1924⟩,⟨(R u121 Z2953 121),(R Z7200 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4936 u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5731 u63 63) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2164,Z6446,Z2164,Z2164⟩,⟨Z3384,Z7698,Z3384,Z3384⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z5245,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1581,(R (R Z5807 u107 107) u117 117),Z1581,Z1581⟩,⟨(R Z2425 u63 63),Z6717,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1010 84),Z5395,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1813 u107 107),Z6030,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6932,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4853 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R (R Z5651 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z6228 u116 116),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3018,Z7279,Z3018,Z3018⟩⟩,⟨⟨Z550,(R (R Z4990 u63 63) u127 127),Z550,Z550⟩,⟨(R u91 Z1376 91),Z5750,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2242,Z6502,Z2242,Z2242⟩,⟨Z3469,(R Z7758 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z788,(R Z5280 u107 107),Z788,Z788⟩,⟨Z1640,Z5835,Z1640,Z1640⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6754 u28 28),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4074,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z5310,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),(R (R Z5862 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6822,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4745 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5511,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1833,Z6100,Z1833,Z1833⟩,⟨(R (R Z2873 u117 117) u127 127),Z7071,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4881 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,Z5684,Z1212,Z1212⟩,⟨(R u40 Z2041 40),Z6346,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 Z3197 126),(R Z7550 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),Z5036,(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨Z1433,(R (R Z5773 u63 63) u127 127),Z1433,Z1433⟩,⟨Z2262,Z6576,Z2262,Z2262⟩,⟨Z3547,(R Z7849 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4430,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z902 84),(R (R Z5362 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1743,Z5964,Z1743,Z1743⟩,⟨Z2652,Z6866,Z2652,Z2652⟩⟩,⟨⟨(R Z294 u69 69),(R Z4787 u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1108,Z5570,Z1108,Z1108⟩,⟨Z1893,Z6142,Z1893,Z1893⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7133 u28 28),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z457,(R (R Z4899 u76 76) u117 117),Z457,Z457⟩,⟨(R u121 Z1268 121),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2115 121),Z6404,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,(R Z7648 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z704 u110 110),Z5195,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1536 126),(R Z5791 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),Z6652,(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4566,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z950 84),(R (R Z5381 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1762,Z6002,Z1762,Z1762⟩,⟨Z2672,Z6894,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 Z1937 40),Z6190,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2957 121),(R Z7217 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z492 u76 76),Z4947,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1331,(R (R Z5737 u63 63) u127 127),Z1331,Z1331⟩,⟨(R Z2183 u110 110),(R Z6456 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3390,(R Z7737 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),Z5256,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u91 Z1590 91),(R (R Z5812 u107 107) u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2449 u107 107),Z6724,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4659 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5399 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1817 u107 107),Z6044,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2815 126),Z6975,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z5661,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),Z6298,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),(R Z7449 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z557,Z5002,Z557,Z557⟩,⟨(R u91 Z1384 91),(R Z5755 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2246,Z6518,Z2246,Z2246⟩,⟨Z3475,(R (R Z7766 u28 28) u116 116),Z3475,Z3475⟩⟩,⟨⟨Z800,Z5290,Z800,Z800⟩,⟨Z1649,Z5841,Z1649,Z1649⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6761,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4106 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,Z5338,Z864,Z864⟩,⟨Z1712,Z5866,Z1712,Z1712⟩,⟨(R Z2607 u116 116),(R Z6840 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z268,(R Z4749 u76 76),Z268,Z268⟩,⟨Z1077,Z5524,Z1077,Z1077⟩,⟨(R u40 Z1837 40),Z6112,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7080 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4886 u76 76),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u84 Z1220 84),(R (R Z5692 u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u40 Z2052 40),Z6354,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u126 Z3208 126),(R Z7588 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),Z5042,(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),Z5777,(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2279,Z6600,Z2279,Z2279⟩,Z3606⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4482,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z906 84),Z5367,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1750,Z5978,Z1750,Z1750⟩,⟨Z2658,(R Z6879 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R Z298 u69 69),(R Z4793 u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1114,Z5578,Z1114,Z1114⟩,⟨Z1899,Z6158,Z1899,Z1899⟩,⟨(R u57 Z2945 57),Z7145,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z472,(R (R (R Z4903 u63 63) u76 76) u127 127),Z472,Z472⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5708 u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2128 121),Z6414,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,Z7663,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z714 7),Z5202,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1544 126),(R Z5797 u107 107),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u77 Z2336 77),Z6672,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4586 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z997 84),(R Z5385 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1773,Z6014,Z1773,Z1773⟩,⟨Z2680,(R Z6899 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z327 71),(R Z4842 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z5641,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1969,Z6200,Z1969,Z1969⟩,⟨(R u121 Z2961 121),Z7227,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z515,(R (R Z4951 u63 63) u127 127),Z515,Z515⟩,⟨Z1339,Z5741,Z1339,Z1339⟩,⟨(R Z2188 u110 110),Z6472,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3417,(R Z7745 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z771,(R (R Z5267 u63 63) u127 127),Z771,Z771⟩,⟨Z1614,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1614,Z1614⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6738 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3799⟩⟩,⟨⟨⟨Z141,(R (R Z4707 u63 63) u127 127),Z141,Z141⟩,⟨Z1023,(R Z5404 u117 117),Z1023,Z1023⟩,⟨Z1821,Z6054,Z1821,Z1821⟩,⟨Z2825,(R Z6995 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4863 u76 76),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1182,Z5665,Z1182,Z1182⟩,⟨(R u7 Z1997 7),Z6308,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7483,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R Z5011 u63 63) u127 127),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R u91 Z1389 91),(R Z5759 u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2250,Z6530,Z2250,Z2250⟩,⟨Z3500,Z7791,Z3500,Z3500⟩⟩,⟨⟨(R Z807 u76 76),Z5296,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1657 u128 128),(R Z5848 u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2518 57),Z6786,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z3986 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4274,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),(R (R Z5351 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1729,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1729,Z1729⟩,⟨(R Z2612 u116 116),(R Z6847 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z272,(R Z4773 u76 76),Z272,Z272⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5544,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1853,Z6124,Z1853,Z1853⟩,⟨(R u40 Z2888 40),Z7087,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4891 u76 76),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1224,Z5696,Z1224,Z1224⟩,⟨(R u40 Z2056 40),Z6366,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z3319,(R Z7593 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u77 Z679 77),(R Z5047 u117 117),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨Z1484,(R (R Z5782 u63 63) u127 127),Z1484,Z1484⟩,⟨(R Z2289 u107 107),(R Z6622 u116 116),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z5373 u107 107),Z917,Z917⟩,⟨Z1754,Z5986,Z1754,Z1754⟩,⟨(R Z2662 u116 116),Z6886,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4797 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,(R (R Z5586 u63 63) u127 127),Z1121,Z1121⟩,⟨(R (R Z1920 u69 69) u117 117),Z6166,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2949 121),Z7167,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z484,Z4931,Z484,Z484⟩,⟨Z1288,(R (R Z5716 u63 63) u127 127),Z1288,Z1288⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6428,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3376,(R Z7687 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z5233,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨Z1555,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1555,Z1555⟩,⟨Z2402,(R Z6702 u116 116),Z2402,Z2402⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4602 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1791,(R Z6022 u116 116),Z1791,Z1791⟩,⟨Z2735,Z6906,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),(R Z4847 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z5647 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1975 u110 110),Z6212,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7272,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4978 u63 63) u127 127),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1372 91),(R (R Z5746 u63 63) u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2202,Z6492,Z2202,Z2202⟩,⟨Z3425,(R (R Z7752 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z780,(R Z5273 u117 117),Z780,Z780⟩,⟨Z1634,(R (R Z5827 u63 63) u127 127),Z1634,Z1634⟩,⟨(R u40 Z2463 40),Z6750,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3823⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4729 u63 63) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1038,Z5409,Z1038,Z1038⟩,⟨(R u40 Z1825 40),(R Z6064 u28 28),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2832,(R Z7000 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,(R Z5673 u107 107),Z1197,Z1197⟩,⟨(R u71 Z2021 71),Z6318,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3107,(R Z7510 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u77 Z632 77),(R Z5017 u117 117),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R u91 Z1393 91),Z5765,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2254,(R Z6546 u28 28),Z2254,Z2254⟩,⟨Z3506,(R Z7813 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z811,Z5301,Z811,Z811⟩,⟨(R u1 Z1666 1),(R (R Z5852 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6795,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4042 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R Z5307 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),(R Z5858 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,Z6811,Z2576,Z2576⟩⟩,⟨⟨(R Z189 u76 76),(R Z4740 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1060,Z5415,Z1060,Z1060⟩,⟨(R u40 Z1830 40),Z6090,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2857,Z7047,Z2857,Z2857⟩⟩,⟨⟨Z387,(R (R Z4874 u76 76) u107 107),Z387,Z387⟩,⟨(R Z1207 u20 20),(R Z5678 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u40 Z2035 40),Z6340,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7530 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R (R Z5025 u107 107) u117 117),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R u91 Z1427 91),(R Z5770 u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2259,(R (R Z6562 u28 28) u116 116),Z2259,Z2259⟩,⟨Z3525,(R Z7830 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4302,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z5356,Z897,Z897⟩,⟨Z1739,Z5958,Z1739,Z1739⟩,⟨Z2630,(R Z6861 u116 116),Z2630,Z2630⟩⟩,⟨⟨Z291,(R Z4779 u76 76),Z291,Z291⟩,⟨Z1104,(R Z5557 u107 107),Z1104,Z1104⟩,⟨(R (R Z1870 u104 104) u116 116),Z6134,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7128 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z453,(R Z4896 u76 76),Z453,Z453⟩,⟨Z1235,(R (R Z5701 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u57 Z2099 57),(R Z6396 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3326,(R Z7633 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z689,(R (R (R Z5053 u63 63) u117 117) u127 127),Z689,Z689⟩,⟨(R u126 Z1530 126),(R (R Z5787 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2294 u76 76),(R Z6646 u116 116),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4550 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5378 u117 117),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1759,Z5996,Z1759,Z1759⟩,⟨Z2668,(R Z6891 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z315 7),(R Z4823 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1127,Z5615,Z1127,Z1127⟩,⟨(R u40 Z1925 40),Z6182,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2954 121),Z7203,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z489 u76 76),Z4940,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5732,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2166,Z6448,Z2166,Z2166⟩,⟨Z3385,(R Z7716 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R Z5246 u63 63) u127 127),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1582,(R Z5809 u107 107),Z1582,Z1582⟩,⟨(R Z2426 u63 63),Z6719,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3727⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z5396 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1814,Z6032,Z1814,Z1814⟩,⟨(R u126 Z2809 126),(R Z6957 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4854 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R (R Z5652 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6230,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z3020 57),(R Z7413 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z551,(R Z4998 u117 117),Z551,Z551⟩,⟨(R u91 Z1377 91),(R (R Z5751 u63 63) u127 127),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2243,Z6506,Z2243,Z2243⟩,⟨Z3470,(R Z7763 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z794,(R (R Z5281 u107 107) u117 117),Z794,Z794⟩,⟨Z1643,(R (R Z5836 u63 63) u127 127),Z1643,Z1643⟩,⟨(R (R Z2503 u110 110) u128 128),Z6757,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4082,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R (R Z5311 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R Z5863 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6827 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z247,(R Z4746 u76 76),Z247,Z247⟩,⟨(R (R Z1074 u69 69) u117 117),Z5519,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1834,Z6102,Z1834,Z1834⟩,⟨(R Z2874 u117 117),(R Z7072 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u84 Z1213 84),(R (R Z5686 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u40 Z2042 40),Z6348,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u126 Z3199 126),(R Z7566 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R Z5038 u117 117),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R u84 Z1435 84),Z5774,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2264,Z6580,Z2264,Z2264⟩,⟨Z3548,(R Z7851 u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4470,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),Z5363,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1744,Z5970,Z1744,Z1744⟩,⟨Z2655,(R Z6867 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R Z295 u69 69),(R Z4789 u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1109,(R (R Z5571 u63 63) u127 127),Z1109,Z1109⟩,⟨Z1894,Z6144,Z1894,Z1894⟩,⟨(R u57 Z2939 57),(R Z7134 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z459,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z459,Z459⟩,⟨(R u121 Z1270 121),Z5705,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),Z6408,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,(R Z7649 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z705,Z5197,Z705,Z705⟩,⟨(R u126 Z1539 126),(R Z5794 u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),Z6664,(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4567,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5382 u107 107),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1763,Z6004,Z1763,Z1763⟩,⟨Z2674,Z6895,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z320 71),(R Z4838 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R (R Z5631 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6192,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2958 121),Z7221,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z493,(R Z4948 u117 117),Z493,Z493⟩,⟨Z1336,Z5738,Z1336,Z1336⟩,⟨(R Z2185 u110 110),Z6460,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3412,(R (R Z7739 u28 28) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5257 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u91 Z1591 91),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6725,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4662,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5401,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1818,Z6046,Z1818,Z1818⟩,⟨(R u126 Z2816 126),(R Z6980 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4859 u76 76) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R (R Z5662 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z6300,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7450 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z559,Z5006,Z559,Z559⟩,⟨(R u91 Z1385 91),(R Z5756 u107 107),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2247,Z6524,Z2247,Z2247⟩,⟨Z3489,(R Z7767 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z804,(R (R Z5291 u63 63) u127 127),Z804,Z804⟩,⟨(R Z1654 u128 128),(R (R Z5842 u63 63) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2507,(R Z6762 u116 116),Z2507,Z2507⟩,(R Z3959 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4107 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z873,(R (R Z5339 u63 63) u127 127),Z873,Z873⟩,⟨Z1723,(R (R Z5867 u63 63) u127 127),Z1723,Z1723⟩,⟨(R Z2608 u116 116),(R Z6841 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z269,(R (R (R Z4750 u63 63) u76 76) u127 127),Z269,Z269⟩,⟨Z1079,Z5525,Z1079,Z1079⟩,⟨Z1838,Z6114,Z1838,Z1838⟩,⟨Z2878,Z7083,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),(R Z4887 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1221 84),Z5693,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u40 Z2053 40),Z6356,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(R Z7589 u28 28),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R Z5043 u117 117),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R Z5778 u63 63) u127 127),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2280,Z6602,Z2280,Z2280⟩,Z3610⟩⟩,⟨⟨⟨Z35,Z4486,Z35,Z35⟩,⟨Z909,(R Z5369 u117 117),Z909,Z909⟩,⟨Z1751,Z5980,Z1751,Z1751⟩,⟨Z2659,(R Z6881 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z302 7),(R Z4794 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1116,(R (R Z5580 u63 63) u127 127),Z1116,Z1116⟩,⟨Z1902,Z6160,Z1902,Z1902⟩,⟨(R u57 Z2946 57),Z7146,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z473,Z4921,Z473,Z473⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5713 u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2131 u107 107),Z6416,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3372,Z7667,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R Z5204 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1545 126),(R (R Z5798 u107 107) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u77 Z2339 77),Z6690,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4594 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z998 84),(R (R Z5386 u107 107) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1787,Z6016,Z1787,Z1787⟩,⟨Z2683,Z6900,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z328 71),(R Z4843 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R (R Z5642 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6202,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 Z2962 121),(R Z7253 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4972,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1340,(R (R Z5742 u63 63) u127 127),Z1340,Z1340⟩,⟨Z2194,Z6484,Z2194,Z2194⟩,⟨Z3420,(R (R Z7746 u28 28) u116 116),Z3420,Z3420⟩⟩,⟨⟨Z774,(R Z5268 u107 107),Z774,Z774⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5821,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2454,Z6741,Z2454,Z2454⟩,Z3800⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1027,Z5405,Z1027,Z1027⟩,⟨Z1822,Z6056,Z1822,Z1822⟩,⟨Z2826,(R Z6997 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4864 u76 76) u117 117),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1184,Z5669,Z1184,Z1184⟩,⟨(R u71 Z2016 71),(R Z6310 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7487,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u77 Z628 77),(R Z5012 u107 107),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R u91 Z1390 91),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2251,Z6532,Z2251,Z2251⟩,⟨Z3501,Z7799,Z3501,Z3501⟩⟩,⟨⟨Z808,(R (R Z5297 u63 63) u127 127),Z808,Z808⟩,⟨(R Z1658 u128 128),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2535 121),Z6789,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4286,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z888 u20 20),Z5352,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1734,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1734,Z1734⟩,⟨Z2613,Z6849,Z2613,Z2613⟩⟩,⟨⟨Z287,(R Z4774 u76 76),Z287,Z287⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5549,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1859,Z6126,Z1859,Z1859⟩,⟨(R u40 Z2897 40),(R Z7097 u28 28),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨Z440,(R Z4892 u76 76),Z440,Z440⟩,⟨(R u84 Z1225 84),(R (R Z5697 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2083,Z6374,Z2083,Z2083⟩,⟨Z3320,(R Z7594 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u77 Z680 77),Z5049,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R u77 Z1485 77),(R Z5783 u117 117),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6632,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4510 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z938 u20 20) u27 27),Z5374,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1755,Z5988,Z1755,Z1755⟩,⟨(R Z2663 u116 116),Z6887,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4798 u63 63) u76 76) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1123,Z5593,Z1123,Z1123⟩,⟨(R (R Z1921 u69 69) u117 117),Z6168,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2950 121),Z7191,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z485,Z4932,Z485,Z485⟩,⟨Z1296,(R Z5720 u107 107),Z1296,Z1296⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6440,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3378,(R Z7693 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5234 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1556,(R (R Z5803 u107 107) u117 117),Z1556,Z1556⟩,⟨Z2405,Z6708,Z2405,Z2405⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4610 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1004 84),Z5390,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1792,(R Z6024 u116 116),Z1792,Z1792⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6907 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5648 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6218,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7274,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4979,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1373 91),(R Z5747 u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2207,(R Z6494 u28 28),Z2207,Z2207⟩,⟨Z3427,(R Z7753 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z782,Z5274,Z782,Z782⟩,⟨Z1635,Z5829,Z1635,Z1635⟩,⟨(R u40 Z2472 40),Z6751,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3824⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4730 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1044,Z5410,Z1044,Z1044⟩,⟨Z1826,Z6068,Z1826,Z1826⟩,⟨Z2838,(R Z7020 u116 116),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4869 u76 76) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1198,(R Z5674 u107 107),Z1198,Z1198⟩,⟨(R u71 Z2022 71),Z6322,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7520 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u77 Z635 77),Z5018,(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R u91 Z1421 91),Z5766,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2255,(R Z6548 u28 28),Z2255,Z2255⟩,⟨Z3517,(R Z7817 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5302 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),Z5854,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z6799,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4058,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z5308 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6816 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4741 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1070 u69 69),(R (R Z5416 u63 63) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u40 Z1831 40),(R Z6094 u116 116),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2858,Z7049,Z2858,Z2858⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1208 u20 20),(R (R (R Z5679 u63 63) u107 107) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u40 Z2036 40),(R Z6342 u116 116),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7539,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z5027 u107 107),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5771,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2260,(R Z6566 u28 28),Z2260,Z2260⟩,⟨Z3545,Z7831,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4310 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,Z5357,Z899,Z899⟩,⟨Z1740,Z5960,Z1740,Z1740⟩,⟨Z2632,Z6863,Z2632,Z2632⟩⟩,⟨⟨Z292,(R Z4782 u76 76),Z292,Z292⟩,⟨Z1105,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1105,Z1105⟩,⟨Z1871,Z6136,Z1871,Z1871⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7129 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z454,(R (R (R Z4897 u63 63) u76 76) u127 127),Z454,Z454⟩,⟨(R u57 Z1242 57),(R Z5702 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),Z6398,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3328,Z7636,Z3328,Z3328⟩⟩,⟨⟨Z692,Z5054,Z692,Z692⟩,⟨(R u126 Z1533 126),(R (R Z5788 u63 63) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2295,(R Z6648 u116 116),Z2295,Z2295⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4554 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z947 84),Z5379,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1760,Z5998,Z1760,Z1760⟩,⟨Z2669,Z6892,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z316 7),(R Z4824 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1128,(R (R Z5616 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u40 Z1928 40),Z6184,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2955 121),Z7204,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z490 u76 76),Z4941,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1322,(R Z5734 u117 117),Z1322,Z1322⟩,⟨Z2171,Z6450,Z2171,Z2171⟩,⟨Z3386,Z7727,Z3386,Z3386⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),Z5251,(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R u91 Z1584 91),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2429,Z6720,Z2429,Z2429⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4646 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1017 84),Z5397,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1815 u107 107),Z6034,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2812 126),(R Z6961 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4856 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5654 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6232,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z3021 57),(R Z7446 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z553,Z5000,Z553,Z553⟩,⟨(R u91 Z1378 91),(R (R Z5752 u63 63) u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2244,Z6508,Z2244,Z2244⟩,⟨Z3471,(R (R Z7764 u28 28) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z798,(R Z5283 u107 107),Z798,Z798⟩,⟨Z1644,(R (R Z5837 u63 63) u127 127),Z1644,Z1644⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6758,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4094,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z856 65),(R (R Z5312 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),(R Z5864 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,Z6832,Z2596,Z2596⟩⟩,⟨⟨Z265,(R (R Z4747 u76 76) u117 117),Z265,Z265⟩,⟨(R (R Z1075 u69 69) u117 117),Z5521,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u40 Z1835 40),Z6104,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7078,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4883 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),(R Z5689 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u40 Z2044 40),Z6350,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u126 Z3204 126),(R Z7568 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z652,Z5040,Z652,Z652⟩,⟨(R u84 Z1438 84),(R Z5775 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2267,Z6592,Z2267,Z2267⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4474,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),(R Z5364 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1746,Z5972,Z1746,Z1746⟩,⟨Z2656,Z6868,Z2656,Z2656⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4790 u76 76) u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1110,Z5575,Z1110,Z1110⟩,⟨Z1897,Z6148,Z1897,Z1897⟩,⟨(R u57 Z2940 57),(R (R Z7135 u28 28) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z461,(R Z4901 u76 76),Z461,Z461⟩,⟨(R u121 Z1271 121),(R (R Z5706 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),(R Z6410 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,(R (R Z7650 u28 28) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),Z5198,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1541 126),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2332,(R Z6666 u116 116),Z2332,Z2332⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4574 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z958 91),(R Z5383 u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1764,Z6006,Z1764,Z1764⟩,⟨Z2677,Z6897,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z321 71),(R Z4839 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),Z5636,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1956,(R Z6194 u28 28),Z1956,Z1956⟩,⟨(R u121 Z2959 121),Z7223,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z500,Z4949,Z500,Z500⟩,⟨Z1337,(R Z5739 u117 117),Z1337,Z1337⟩,⟨Z2186,Z6464,Z2186,Z2186⟩,⟨Z3413,(R Z7742 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z758,(R Z5264 u117 117),Z758,Z758⟩,⟨(R Z1603 u127 127),(R Z5814 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2451 u127 127),(R Z6729 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4666,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5402 u63 63) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u40 Z1819 40),Z6050,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u126 Z2818 126),(R Z6990 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4861 u76 76),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u71 Z1174 71),(R Z5663 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),Z6304,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z7451 u28 28) u116 116),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z561,(R Z5008 u117 117),Z561,Z561⟩,⟨(R u91 Z1386 91),(R (R Z5757 u107 107) u117 117),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2248,(R Z6526 u116 116),Z2248,Z2248⟩,⟨Z3491,(R (R Z7768 u28 28) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R Z805 u76 76),Z5292,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1655 u128 128),(R (R Z5846 u63 63) u127 127),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 Z2509 57),Z6782,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4249 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z5341,Z882,Z882⟩,⟨Z1724,(R (R Z5868 u63 63) u127 127),Z1724,Z1724⟩,⟨(R Z2610 u116 116),(R Z6844 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z270,(R Z4768 u76 76),Z270,Z270⟩,⟨Z1082,Z5526,Z1082,Z1082⟩,⟨Z1846,Z6118,Z1846,Z1846⟩,⟨(R u40 Z2884 40),Z7084,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,(R Z5694 u117 117),Z1222,Z1222⟩,⟨(R u40 Z2054 40),Z6358,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z3317,(R Z7590 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),Z5045,(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1475,Z5780,Z1475,Z1475⟩,⟨Z2282,Z6608,Z2282,Z2282⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4490,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z910,Z5371,Z910,Z910⟩,⟨Z1752,Z5982,Z1752,Z1752⟩,⟨(R Z2660 u116 116),(R Z6883 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4795 u76 76) u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1118,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1118,Z1118⟩,⟨Z1908,(R Z6162 u116 116),Z1908,Z1908⟩,⟨(R u57 Z2947 57),(R Z7156 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z476,Z4926,Z476,Z476⟩,⟨(R u121 Z1279 121),Z5714,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,Z6422,Z2136,Z2136⟩,⟨Z3373,(R Z7671 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),Z5206,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1546 126),(R Z5799 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2342 u110 110),(R Z6694 u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4595 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z999 84),(R Z5387 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1788,Z6018,Z1788,Z1788⟩,⟨(R Z2689 u20 20),Z6903,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4844 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z5645,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6206,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z2963 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z518 u27 27),Z4973,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1368 91),Z5744,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2196,(R Z6486 u116 116),Z2196,Z2196⟩,⟨Z3422,(R Z7747 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z777,Z5269,Z777,Z777⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5822 u63 63) u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u40 Z2459 40),Z6744,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3818⟩⟩,⟨⟨⟨Z163,Z4721,Z163,Z163⟩,⟨Z1030,Z5406,Z1030,Z1030⟩,⟨(R u40 Z1823 40),Z6058,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2828,(R Z6998 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z361 71),(R Z4865 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1191,Z5670,Z1191,Z1191⟩,⟨(R u71 Z2018 71),(R Z6312 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7491 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u77 Z629 77),Z5015,(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R u91 Z1391 91),Z5761,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2252,(R Z6538 u28 28),Z2252,Z2252⟩,⟨Z3503,Z7800,Z3503,Z3503⟩⟩,⟨⟨(R Z809 u76 76),Z5298,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1659,Z5850,Z1659,Z1659⟩,⟨(R u121 Z2541 121),(R Z6791 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4290,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z891 84),Z5353,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1735,(R (R Z5872 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2619,Z6856,Z2619,Z2619⟩⟩,⟨⟨Z288,(R (R Z4775 u76 76) u107 107),Z288,Z288⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5550 u63 63) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6128,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7107,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z443,(R (R (R Z4893 u63 63) u76 76) u127 127),Z443,Z443⟩,⟨(R u84 Z1226 84),(R Z5698 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2086 57),Z6380,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3322,(R (R Z7595 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u77 Z681 77),(R (R Z5050 u63 63) u127 127),(R u77 Z681 77),(R u77 Z681 77)⟩,⟨(R u77 Z1487 77),(R Z5784 u117 117),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6638,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4514,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z5375,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1756,(R Z5990 u28 28),Z1756,Z1756⟩,⟨(R Z2664 u116 116),Z6888,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4815 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1124,(R (R Z5597 u63 63) u127 127),Z1124,Z1124⟩,⟨(R (R Z1922 u69 69) u117 117),Z6174,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2951 121),(R Z7192 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z486,(R Z4933 u117 117),Z486,Z486⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5724 u63 63) u107 107) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6442 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3380,(R (R Z7695 u28 28) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z739 71),Z5236,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z5805 u107 107),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨Z2406,(R Z6710 u116 116),Z2406,Z2406⟩,Z3694⟩⟩,⟨⟨⟨Z87,(R Z4614 u107 107),Z87,Z87⟩,⟨(R u84 Z1007 84),Z5391,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1794,Z6026,Z1794,Z1794⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6909,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4850 u76 76) u107 107),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,Z6224,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7275,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z547,Z4986,Z547,Z547⟩,⟨(R u91 Z1374 91),(R Z5748 u117 117),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2208,(R Z6496 u28 28),Z2208,Z2208⟩,⟨Z3428,(R Z7755 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z783,Z5275,Z783,Z783⟩,⟨Z1637,(R (R Z5831 u63 63) u127 127),Z1637,Z1637⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6752,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3825⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4731 u63 63) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1046,(R (R Z5411 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1827,Z6070,Z1827,Z1827⟩,⟨Z2848,(R Z7036 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4870 u76 76) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u20 20),(R Z5675 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2023 71),Z6326,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7527 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u77 Z638 77),Z5019,(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R (R Z5767 u63 63) u127 127),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2256,(R Z6554 u28 28),Z2256,Z2256⟩,⟨Z3519,(R Z7821 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),Z5304,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),Z5855,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u117 117),Z6803,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4067,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),Z5860,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6818,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4742 u76 76) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5417 u63 63) u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1832,(R Z6096 u116 116),Z1832,Z1832⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7051 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4878 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1209 84),Z5680,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u40 Z2038 40),(R Z6344 u116 116),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7543,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),Z5034,(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R u84 Z1431 84),Z5772,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2261,(R Z6568 u28 28),Z2261,Z2261⟩,⟨Z3546,(R Z7832 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4423,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z901 84),Z5361,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1741,Z5962,Z1741,Z1741⟩,⟨Z2651,Z6865,Z2651,Z2651⟩⟩,⟨⟨Z293,(R (R (R Z4783 u63 63) u76 76) u127 127),Z293,Z293⟩,⟨Z1107,Z5566,Z1107,Z1107⟩,⟨Z1879,Z6138,Z1879,Z1879⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7130 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z456,(R (R Z4898 u76 76) u117 117),Z456,Z456⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5703 u117 117),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2102 57),Z6400,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3351,(R Z7641 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z695,(R (R Z5056 u63 63) u127 127),Z695,Z695⟩,⟨(R u126 Z1535 126),(R Z5789 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6650,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4562,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5380,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1761,Z6000,Z1761,Z1761⟩,⟨Z2671,Z6893,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z317 7),(R Z4836 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R Z5623 u107 107),Z1129,Z1129⟩,⟨Z1931,Z6188,Z1931,Z1931⟩,⟨(R u121 Z2956 121),Z7207,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z491,Z4946,Z491,Z491⟩,⟨Z1328,Z5736,Z1328,Z1328⟩,⟨Z2177,Z6452,Z2177,Z2177⟩,⟨Z3388,(R Z7730 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),Z5253,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u91 Z1585 91),(R (R Z5811 u107 107) u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6723,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4658 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5398,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1816 u107 107),Z6042,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2813 126),(R Z6972 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4857 u76 76),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z1169 71),Z5660,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),Z6294,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z7447 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z555,(R (R Z5001 u63 63) u127 127),Z555,Z555⟩,⟨(R u91 Z1379 91),(R Z5754 u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2245,Z6512,Z2245,Z2245⟩,⟨Z3472,(R Z7765 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z799,(R (R (R Z5284 u63 63) u107 107) u127 127),Z799,Z799⟩,⟨Z1646,(R Z5839 u117 117),Z1646,Z1646⟩,⟨(R (R Z2505 u104 104) u128 128),Z6760,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4098,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,Z5334,Z859,Z859⟩,⟨Z1706,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1706,Z1706⟩,⟨Z2605,(R Z6837 u116 116),Z2605,Z2605⟩⟩,⟨⟨Z267,(R Z4748 u76 76),Z267,Z267⟩,⟨Z1076,Z5522,Z1076,Z1076⟩,⟨(R u40 Z1836 40),Z6110,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2876 u127 127),Z7079,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4884 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1219 84),Z5691,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u40 Z2047 40),Z6352,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u126 Z3206 126),(R Z7578 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z663,(R (R Z5041 u63 63) u127 127),Z663,Z663⟩,⟨Z1447,Z5776,Z1447,Z1447⟩,⟨Z2268,(R Z6594 u116 116),Z2268,Z2268⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4478 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z905 84),Z5366,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1749,Z5974,Z1749,Z1749⟩,⟨Z2657,(R Z6872 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R Z297 u69 69),(R Z4792 u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1112,(R (R Z5576 u63 63) u127 127),Z1112,Z1112⟩,⟨Z1898,Z6154,Z1898,Z1898⟩,⟨(R u57 Z2941 57),(R Z7136 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z462,(R (R (R Z4902 u63 63) u76 76) u127 127),Z462,Z462⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5707 u63 63) u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2126 121),(R Z6412 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,(R Z7651 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z713 7),Z5201,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1542 126),(R Z5796 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u77 Z2334 77),(R Z6668 u116 116),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4575 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z961 91),(R Z5384 u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1765,Z6008,Z1765,Z1765⟩,⟨Z2678,Z6898,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4840 u76 76) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R (R Z5637 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,(R Z6196 u28 28),Z1957,Z1957⟩,⟨(R u121 Z2960 121),Z7224,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z514 u27 27),Z4950,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1338,Z5740,Z1338,Z1338⟩,⟨(R Z2187 u110 110),Z6468,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3415,(R Z7744 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z770,Z5266,Z770,Z770⟩,⟨Z1606,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1606,Z1606⟩,⟨(R (R Z2452 u107 107) u127 127),Z6737,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4690 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5403,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1820,Z6052,Z1820,Z1820⟩,⟨(R Z2821 u117 117),(R Z6993 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4862 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),Z5664,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),Z6306,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R Z7472 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z564,Z5010,Z564,Z564⟩,⟨(R u91 Z1388 91),(R Z5758 u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2249,(R Z6528 u116 116),Z2249,Z2249⟩,⟨Z3498,(R Z7780 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R Z806 u76 76),(R Z5294 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1656 u128 128),(R Z5847 u117 117),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2512 57),(R Z6783 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4266,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z885 u20 20),Z5350,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1726,(R Z5869 u117 117),Z1726,Z1726⟩,⟨Z2611,(R (R Z6846 u28 28) u116 116),Z2611,Z2611⟩⟩,⟨⟨Z271,(R Z4770 u76 76),Z271,Z271⟩,⟨Z1088,Z5540,Z1088,Z1088⟩,⟨Z1848,Z6120,Z1848,Z1848⟩,⟨Z2885,(R Z7085 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4889 u76 76),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1223,Z5695,Z1223,Z1223⟩,⟨(R u40 Z2055 40),(R Z6362 u28 28),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z3318,(R Z7591 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5046 u63 63) u127 127),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u77 Z1479 77),Z5781,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2285,Z6614,Z2285,Z2285⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4498 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z915,(R (R Z5372 u63 63) u127 127),Z915,Z915⟩,⟨Z1753,Z5984,Z1753,Z1753⟩,⟨(R Z2661 u116 116),Z6884,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4796 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1119,Z5584,Z1119,Z1119⟩,⟨(R Z1919 u69 69),(R Z6164 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7159,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z483,Z4927,Z483,Z483⟩,⟨(R u121 Z1280 121),Z5715,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,Z6424,Z2151,Z2151⟩,⟨Z3375,Z7672,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5207 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,(R Z5800 u107 107),Z1553,Z1553⟩,⟨Z2401,Z6698,Z2401,Z2401⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4598 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1001 84),(R Z5388 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1790,Z6020,Z1790,Z1790⟩,⟨(R Z2691 u20 20),Z6905,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4846 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6208,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z2964 121),Z7266,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4975 u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1369 91),Z5745,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2198,(R Z6488 u116 116),Z2198,Z2198⟩,⟨Z3424,(R Z7750 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z779,Z5270,Z779,Z779⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5826,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2461,(R Z6746 u116 116),Z2461,Z2461⟩,Z3821⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4723,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1032,(R (R Z5407 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u40 Z1824 40),Z6060,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2829,(R (R Z6999 u28 28) u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z362 71),(R Z4866 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1196,(R (R Z5671 u63 63) u127 127),Z1196,Z1196⟩,⟨(R u71 Z2019 71),Z6316,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7502 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u77 Z631 77),Z5016,(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R u91 Z1392 91),Z5763,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2253,(R Z6542 u28 28),Z2253,Z2253⟩,⟨Z3505,(R Z7801 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z810 u76 76),(R Z5299 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u1 Z1663 1),(R (R Z5851 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z6794,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4298 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),(R Z5354 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1736,Z5954,Z1736,Z1736⟩,⟨Z2620,Z6857,Z2620,Z2620⟩⟩,⟨⟨Z289,(R Z4777 u76 76),Z289,Z289⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5552 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6130 u28 28),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2908,(R Z7108 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z444,(R (R Z4894 u76 76) u117 117),Z444,Z444⟩,⟨(R u84 Z1227 84),Z5699,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2089 57),Z6386,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3323,(R Z7596 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u77 Z683 77),(R Z5051 u117 117),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R u77 Z1490 77),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6642,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4518 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z941 u20 20) u27 27),Z5376,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1757,(R Z5992 u28 28),Z1757,Z1757⟩,⟨Z2665,Z6889,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z310 7),(R Z4819 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1125,Z5606,Z1125,Z1125⟩,⟨(R (R Z1923 u69 69) u117 117),Z6176,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2952 121),Z7198,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4935,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5730,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6444 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3382,(R Z7696 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z740 71),Z5242,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u91 Z1580 91),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2423,Z6713,Z2423,Z2423⟩,Z3696⟩⟩,⟨⟨⟨Z88,(R (R (R Z4617 u63 63) u107 107) u127 127),Z88,Z88⟩,⟨(R u84 Z1008 84),(R Z5393 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1797,Z6028,Z1797,Z1797⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6911,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z334,(R Z4852 u76 76),Z334,Z334⟩,⟨(R u71 Z1161 71),Z5650,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6226 u116 116),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7276 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z548,Z4989,Z548,Z548⟩,⟨(R u91 Z1375 91),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2212 u171 171),Z6500,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3430,(R Z7756 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z787,(R (R Z5276 u63 63) u127 127),Z787,Z787⟩,⟨Z1638,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1638,Z1638⟩,⟨Z2487,Z6753,Z2487,Z2487⟩,Z3854⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4734 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1051,(R Z5413 u117 117),Z1051,Z1051⟩,⟨Z1828,Z6074,Z1828,Z1828⟩,⟨(R Z2849 u63 63),Z7042,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4871 u76 76) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1205 u20 20),(R (R Z5676 u107 107) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2024 u104 104),Z6328,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3120 u128 128),(R Z7528 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u77 Z641 77),(R (R Z5020 u63 63) u127 127),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u91 Z1424 91),Z5768,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2257,(R Z6558 u28 28),Z2257,Z2257⟩,⟨Z3521,Z7827,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z823 1),Z5305,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),(R (R Z5856 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z6804 u116 116),Z2560,Z2560⟩,(R Z4030 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37426 ok37426)
